import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s37609 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 693636812966674454) (lf 57349)) (node (lf 35736342732825) (lf 1080989262411497483) (lf 35736342732825) (lf 35736342732825)) (node (lf 96114251527134608856825886) (lf 8043744285419708792884) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1558295504352788506) (lf 1117018059967332448) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1269899) (lf 3195211) (lf 882790196339834906) (lf 1269899)) (node (lf 3825606693) (lf 918844280247222296) (lf 3825606693) (lf 3825606693)) (node (lf 117661570236610) (lf 9150485882748046737466) (lf 117661570236610) (lf 117661570236610)) (node (lf 13134550210374361710628) (lf 6125039683181291503624) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 5570256915) (lf 3424627) (lf 828752498369429540) (lf 5570256915)) (node (lf 12819243183) (lf 837755296893321244) (lf 12819243183) (lf 12819243183)) (node (lf 936861435992506508) (lf 119853210615872) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574823) (lf 5682263784414951669772) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48930482233353) (lf 1116992772475125814) (lf 828759095439196208) (lf 48930482233353)) (node (lf 105015777091763) (lf 1053936877918748716) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307530389) (lf 8412679180088710447180) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039992) (lf 8781559983183671934988) (lf 2039992) (lf 2039992)))) (node (node (node (lf 1597573) (lf 3408169) (lf 7674584207470803320854) (lf 1597573)) (node (lf 11208532131) (lf 1026906483658555416) (lf 11208532131) (lf 11208532131)) (node (lf 35738356228129) (lf 8043618185729653817398) (lf 35738356228129) (lf 35738356228129)) (node (lf 69825364451415) (lf 8855491123045232099428) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 7527046280383705464964) (lf 3424597) (lf 747685506053357600) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 1026937269984591896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135754527527676485861384) (lf 1026922976333529146) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454243941) (lf 7969732104954111623176) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 83417800140907063963435012) (lf 100064886702104) (lf 8191291207615796346916) (lf 83417800140907063963435012)) (node (lf 91882494649641645491191824) (lf 900805693824106524) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1958095) (lf 1144039658134208576) (lf 1958095) (lf 1958095)) (node (lf 140203907735727) (lf 5903633720499123699724) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 102815008776339) (lf 6442975239) (lf 7969876246530466807864) (lf 102815008776339)) (node (lf 35737953558581) (lf 963864884700430380) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967054551) (lf 9150639015030982262860) (lf 14967054551) (lf 14967054551)) (node (lf 991329) (lf 6272586620770541846548) (lf 991329) (lf 991329)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 828744801788035094) (lf 4630683653)) (node (lf 125906229436579) (lf 1116987273641295896) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 8412616117599299239990) (lf 1613893) (lf 1613893)) (node (lf 1144036915530088606) (lf 7674476113383164837896) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1433739) (lf 3473755) (lf 936836690403262496) (lf 1433739)) (node (lf 26941055131685) (lf 126450683084824) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979639883) (lf 1026930672914726976) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 7674611221371986198536) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 30238247673875) (lf 900805696709787676) (lf 7231952430489609371686) (lf 30238247673875)) (node (lf 12148170899) (lf 1080949679992864796) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595529) (lf 7896161336625625464904) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584210993) (lf 6272613637970259607564) (lf 7584210993) (lf 7584210993))) (node (node (lf 1279039888305586188) (lf 1053954470104891403) (lf 972885278631592004) (lf 1279039888305586188)) (node (lf 4362543129) (lf 819754092523339828) (lf 4362543129) (lf 4362543129)) (node (lf 66526426882121) (lf 1144030862041153620) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 6125057704176870785044) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1677795333) (lf 3211583) (lf 6125039693076896153626) (lf 1677795333)) (node (lf 127005875298467) (lf 102258876825624) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907571875973) (lf 1116992771199860790) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 666607518621007880) (lf 7181475939) (lf 7181475939))) (node (node (lf 5436219409) (lf 3359079) (lf 7453250307880231714852) (lf 5436219409)) (node (lf 11879686285) (lf 7379472334386467536924) (lf 11879686285) (lf 11879686285)) (node (lf 44535388921925) (lf 981901273039798336) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 8781505937789120135176) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 963870386419851410) (lf 1026915279751708683) (lf 972868785957175334) (lf 963870386419851410)) (node (lf 101167217918100) (lf 9371756731943835041836) (lf 101167217918100) (lf 101167217918100)) (node (lf 14698586323) (lf 1080973869248675912) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 7010528436916257636364) (lf 1859763) (lf 1859763))) (node (node (lf 4228112411) (lf 1053962166686400523) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 1116991671687970868) (lf 105015911276699) (lf 105015911276699)) (node (lf 103972048137830297449857048) (lf 9150666042126304673878) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3195157) (lf 7010591491709087449108) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548869) (lf 3440925) (lf 6789122477532624715798) (lf 548869)) (node (lf 87045020344130017658339344) (lf 1117021359777448042) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105015911309471) (lf 1026919677798645812) (lf 105015911309471) (lf 105015911309471)) (node (lf 120410684874907) (lf 1117019159478976608) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 42334217805837) (lf 3440973) (lf 999883786651680794) (lf 42334217805837)) (node (lf 7046897701) (lf 1026930672914726936) (lf 7046897701) (lf 7046897701)) (node (lf 126458200178882) (lf 9371864826031473524794) (lf 126458200178882) (lf 126458200178882)) (node (lf 125909316706469) (lf 7231844327605877866504) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14161191059) (lf 3252619) (lf 7674701308757696561188) (lf 14161191059)) (node (lf 16040452267) (lf 9371783744745506291740) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 1080983764853276736) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 6272559594774731063308) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 84628054252200188107194376) (lf 102263910301754) (lf 855780693203468336) (lf 84628054252200188107194376)) (node (lf 105015777091735) (lf 7896107278036934131756) (lf 105015777091735) (lf 105015777091735)) (node (lf 118761551708308) (lf 981896875395989580) (lf 118761551708308) (lf 118761551708308)) (node (lf 8523604031) (lf 5903633724897170210836) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1335443) (lf 3195179) (lf 6789149499130388987926) (lf 1335443)) (node (lf 11476983971) (lf 1116978477548142616) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 900819985864589366) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424664121374) (lf 9372026978707803340900) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 139271) (lf 3359063) (lf 792721502327144480) (lf 139271)) (node (lf 102816082665643) (lf 1144030862041055256) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564335817) (lf 1116994970223116346) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642343) (lf 6272640657369000624136) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136283283) (lf 116557561364504) (lf 999889284209819684) (lf 117110136283283)) (node (lf 131953275027628) (lf 954848889352650780) (lf 131953275027628) (lf 131953275027628)) (node (lf 53331750395977) (lf 1080992560946430016) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 7674521151578461880332) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8043492070650799079562) (lf 128649974513675) (lf 7674728344649111994430) (lf 8043492070650799079562)) (node (lf 4362543159) (lf 8634058105779951190060) (lf 4362543159) (lf 4362543159)) (node (lf 122609976631447) (lf 963886874932985940) (lf 122609976631447) (lf 122609976631447)) (node (lf 794689) (lf 6051252713483388846100) (lf 794689) (lf 794689)))) (node (node (node (lf 13221568645) (lf 3522869) (lf 855766399552307222) (lf 13221568645)) (node (lf 810742502000967812) (lf 1026919677798285336) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042086981) (lf 9371864823832450269238) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 5903624711100845686792) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1695919) (lf 3211615) (lf 6789149506826970382372) (lf 1695919)) (node (lf 1351106279510458404) (lf 139646433230872) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385855918090) (lf 1117002666804314176) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 108807751488355205487820872) (lf 7453277314084833198088) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 84022336846697872777953286) (lf 85771235885084) (lf 8191183122324250886182) (lf 84022336846697872777953286)) (node (lf 12550824099) (lf 9150620974244193681436) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 9150539933640156676168) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16175194321) (lf 720652913172807692) (lf 16175194321) (lf 16175194321))) (node (node (lf 88521223348365) (lf 116554675683339) (lf 8781623070961850581072) (lf 88521223348365)) (node (lf 12416630964) (lf 837768491032854580) (lf 12416630964) (lf 12416630964)) (node (lf 66526963769429) (lf 8855491114249139077204) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 7674584206371291693076) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110510650499205) (lf 3375425) (lf 7674566195271317061658) (lf 110510650499205)) (node (lf 126456052433063) (lf 109955995140120) (lf 126456052433063) (lf 126456052433063)) (node (lf 8412670172896167502018) (lf 9150666024534118629430) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 6493929528659879837704) (lf 15369789635) (lf 15369789635))) (node (node (lf 14026940557) (lf 3359083) (lf 6789194542823244169252) (lf 14026940557)) (node (lf 3288719403) (lf 9150359765465805717532) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104516) (lf 1053958868151468096) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1925325) (lf 8191237149027105013768) (lf 1925325) (lf 1925325))) (node (node (lf 48929945346069) (lf 1116987274916986924) (lf 7453277332776530870314) (lf 48929945346069)) (node (lf 1499191) (lf 9371765739143089799212) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 8855464086054305038408) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 765688909446594572) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375858207) (lf 125351037239307) (lf 6375858207) (lf 6375858207)) (node (lf 104466155454618) (lf 8412616116499787612212) (lf 104466155454618) (lf 104466155454618)) (node (lf 136903762026697) (lf 1053962166686449754) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162391) (lf 7453367392674450538516) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286731) (lf 3178785) (lf 7969714098252183502870) (lf 286731)) (node (lf 88521290514576) (lf 819740897712504856) (lf 88521290514576) (lf 88521290514576)) (node (lf 140200551833775) (lf 1116991671688233012) (lf 140200551833775) (lf 140200551833775)) (node (lf 120410617757850) (lf 1144042956669141088) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 81000834017453136398098442) (lf 3178833) (lf 6789140497428692369440) (lf 81000834017453136398098442)) (node (lf 7046832137) (lf 1144024264971190296) (lf 7046832137) (lf 7046832137)) (node (lf 44535120437257) (lf 9150539925943575281722) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029942616103) (lf 6125057697579801018376) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013756563) (lf 3219847) (lf 7453367401470543560740) (lf 12013756563)) (node (lf 1450033) (lf 963856087936139292) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 126450683084864) (lf 14027448523) (lf 14027448523)) (node (lf 110621361574202983892762670) (lf 7231790286609372577804) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85232590831888008332066826) (lf 1080966172666970123) (lf 936845486496284720) (lf 85232590831888008332066826)) (node (lf 100617327796375) (lf 918828888426643500) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 1035940071327137868) (lf 1761367) (lf 1761367)) (node (lf 17114710206) (lf 6789077440436839301140) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1089541) (lf 3326251) (lf 7010555464011580047382) (lf 1089541)) (node (lf 15235113123) (lf 94562295316504) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 981884780365217846) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 5682227753418909384712) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 647199) (lf 3178841) (lf 7674674284960909033504) (lf 647199)) (node (lf 129205167055019) (lf 1053959967663112216) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455598217) (lf 9371972912422530613306) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032807) (lf 7453232278088559411208) (lf 8121032807) (lf 8121032807))) (node (node (lf 117110136283269) (lf 128649974185995) (lf 6789194543922755797030) (lf 117110136283269)) (node (lf 131953275011216) (lf 9150539909450900865052) (lf 131953275011216) (lf 131953275011216)) (node (lf 53331750363153) (lf 1144046255204073536) (lf 53331750363153) (lf 53331750363153)) (node (lf 8855513644349823500462) (lf 6272586616372495335436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286173) (lf 139646432968715) (lf 972881980096708670) (lf 1286173)) (node (lf 8120639543) (lf 1053936877919010860) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 981901273442500692) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 6789122476433113088020) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 7674755344256643710998) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 1144013269854748696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904068) (lf 9371900852629469298742) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332689952801) (lf 6493920521460625080328) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2214731789) (lf 3342687) (lf 7674593222366639472676) (lf 2214731789)) (node (lf 97318390292645) (lf 1117018059967332376) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314784459) (lf 981896874993221696) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545429098538) (lf 792708308187611144) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 84023517546408279781031942) (lf 1144000076588236828) (lf 7969849215037097885734) (lf 84023517546408279781031942)) (node (lf 1387139475112869908) (lf 810742495222071340) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1080978823225868432) (lf 9150548940839411433544) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507124760752) (lf 7010501415318493364236) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 86321998758028) (lf 1117009265149542484) (lf 86321998758028) (lf 86321998758028)) (node (lf 16644513972) (lf 918833285130879028) (lf 16644513972) (lf 16644513972)) (node (lf 66526426865689) (lf 981902372954128470) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326221) (lf 7010510426915794632724) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13422895236) (lf 3178821) (lf 7453223280784909303834) (lf 13422895236)) (node (lf 2617548809) (lf 119852807749656) (lf 2617548809) (lf 2617548809)) (node (lf 8412670172895966150788) (lf 963872580610555962) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 7674521149379438624776) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879587985) (lf 3539307) (lf 7969786163542802956324) (lf 11879587985)) (node (lf 3154468903) (lf 8633886960198017777692) (lf 3154468903) (lf 3154468903)) (node (lf 14027432139) (lf 981902372551442496) (lf 14027432139) (lf 14027432139)) (node (lf 1974445) (lf 7969930263337716285448) (lf 1974445) (lf 1974445))) (node (node (lf 31337759301641) (lf 954862086377865268) (lf 882798992432857130) (lf 31337759301641)) (node (lf 34638307680295) (lf 9371783753541599313964) (lf 34638307680295) (lf 34638307680295)) (node (lf 8043744303020015894674) (lf 8855491107652069310536) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800631) (lf 792710507210866700) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966595743) (lf 131948912312331) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 8855355988668131672116) (lf 1564735) (lf 1564735)) (node (lf 136354006221000) (lf 9150612001129799385178) (lf 136354006221000) (lf 136354006221000)) (node (lf 3293463) (lf 7969930269934786052116) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326241) (lf 6789140491931134230550) (lf 77978150488493595035746308)) (node (lf 10805821584) (lf 954848888546885656) (lf 10805821584) (lf 10805821584)) (node (lf 1144019321196298398) (lf 7379535399074901999670) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 69825498701915) (lf 8634112179761805312100) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 95118293049477) (lf 3293521) (lf 6494001599448057430048) (lf 95118293049477)) (node (lf 10920940896786848186376) (lf 1080976068271767576) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57730333810761) (lf 9150548933142830039098) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143526567) (lf 7010501413119470108680) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 29139004497941) (lf 85763786211335) (lf 7969903257133114802212) (lf 29139004497941)) (node (lf 62126769446959) (lf 1053928081825726492) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695947) (lf 139646433230912) (lf 1695947) (lf 1695947)) (node (lf 140203907735783) (lf 8191020978444014092300) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 120407194837147) (lf 116553870213127) (lf 7674701319752812838968) (lf 120407194837147)) (node (lf 828762948696850582) (lf 954857685445673004) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12618104419557713788950) (lf 1144026463994642508) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1040497) (lf 675621314945531924) (lf 1040497) (lf 1040497)))) (node (node (node (lf 4630585349) (lf 3506477) (lf 792716004769005590) (lf 4630585349)) (node (lf 6778363941) (lf 94564442800152) (lf 6778363941) (lf 6778363941)) (node (lf 1728707) (lf 1080963973643763766) (lf 1728707) (lf 1728707)) (node (lf 140202699579599) (lf 6272523563778688778248) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1302673) (lf 3342681) (lf 7674755349754201849888) (lf 1302673)) (node (lf 8633913991695816810634) (lf 119853210615832) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1663051) (lf 954873077803057216) (lf 1663051) (lf 1663051)) (node (lf 7584161893) (lf 747672311913824264) (lf 7584161893) (lf 7584161893))) (node (node (lf 954862087049461892) (lf 810733704162213916) (lf 7969786164642314584102) (lf 954862087049461892)) (node (lf 3959873587) (lf 9371909845535072895004) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298454544) (lf 8633995070778330677320) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 7969687071156861091852) (lf 1974385) (lf 1974385))) (node (node (lf 18143888187405) (lf 1053952271081603083) (lf 7969930296323065118788) (lf 18143888187405)) (node (lf 66524816023605) (lf 9150611975841031946284) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106603545) (lf 1035944469373648980) (lf 48934106603545) (lf 48934106603545)) (node (lf 3547567) (lf 7674566191972782178324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3473723) (lf 8191327228716233981974) (lf 73735)) (node (lf 3691372583) (lf 918834384642424856) (lf 3691372583) (lf 3691372583)) (node (lf 125908377182403) (lf 1026920777310273590) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510288929) (lf 7453151213295266594824) (lf 6510288929) (lf 6510288929))) (node (node (lf 3288473609) (lf 3424613) (lf 8781397866791225835556) (lf 3288473609)) (node (lf 11611234469) (lf 1117021358502264856) (lf 11611234469) (lf 11611234469)) (node (lf 8634058124478226456714) (lf 1080976068271767616) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15772246187) (lf 7231979435594699227144) (lf 15772246187) (lf 15772246187))) (node (node (lf 100066162565266) (lf 918828887084204043) (lf 7674728331454972461094) (lf 100066162565266)) (node (lf 101716973740197) (lf 8043591158634331406380) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107619411) (lf 9150566955237920948296) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 6494001588452941152268) (lf 811059) (lf 811059))) (node (node (lf 2214846487) (lf 1053959967663112203) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629418) (lf 98962489475124) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426767385) (lf 1080981565830070358) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260687) (lf 765693307493105684) (lf 3260687) (lf 3260687)))) (node (node (node (lf 221195) (lf 3342661) (lf 765696606027989018) (lf 221195)) (node (lf 7046832167) (lf 128649974513688) (lf 7046832167) (lf 7046832167)) (node (lf 15503843529) (lf 1080966172667019322) (lf 15503843529) (lf 15503843529)) (node (lf 1876069) (lf 7231817306008113594376) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3342703) (lf 7453313358275015016484) (lf 1204243)) (node (lf 7449468967) (lf 6863008536317934354460) (lf 7449468967) (lf 7449468967)) (node (lf 14027432133) (lf 1053959967663112256) (lf 14027432133) (lf 14027432133)) (node (lf 1080992568731861164) (lf 972852293282758664) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 48930482233365) (lf 1053941275965161483) (lf 972870984980430890) (lf 48930482233365)) (node (lf 93696104730989123407855654) (lf 963864884029161516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531272257522515988) (lf 9372062992111659581512) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2039929) (lf 7453367388276404027404) (lf 2039929) (lf 2039929))) (node (node (lf 12819095703) (lf 136348770959456) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956087) (lf 8412670159695316156468) (lf 69823350956087) (lf 69823350956087)) (node (lf 50033349713947) (lf 9372063002007264231514) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522841) (lf 1071938082557460500) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90117) (lf 3293467) (lf 6051252714582900473878) (lf 90117)) (node (lf 53328528777241) (lf 1144039658134208523) (lf 53328528777241) (lf 53328528777241)) (node (lf 96114251527134608588390430) (lf 963869282746941492) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245066955) (lf 1144039658134208608) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1400971) (lf 3244363) (lf 936833391868379162) (lf 1400971)) (node (lf 3288637449) (lf 954873077803057176) (lf 3288637449) (lf 3288637449)) (node (lf 126457663258818) (lf 9371846811632964010042) (lf 126457663258818) (lf 126457663258818)) (node (lf 1603336999258325028) (lf 6493974564656153624584) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10134659219) (lf 3473779) (lf 8781478931584518651940) (lf 10134659219)) (node (lf 16040468655) (lf 7527109337371195686940) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 1026940568519524416) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 5903624713299868942348) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 48932092846089) (lf 102263910039610) (lf 7231979457584931782704) (lf 48932092846089)) (node (lf 101717107957927) (lf 1080958476085624876) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 8855401037858544992332) (lf 117112149942421) (lf 117112149942421)) (node (lf 16711876792) (lf 8191291194421656813580) (lf 16711876792) (lf 16711876792)))) (node (node (node (lf 1204363) (lf 3457321) (lf 738672809240461334) (lf 1204363)) (node (lf 11476967587) (lf 1035913683047514136) (lf 11476967587) (lf 11476967587)) (node (lf 35738356162593) (lf 837769592691966006) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364418639) (lf 9150639028225121796196) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7527046286980976582794) (lf 3473749) (lf 7453250305681208459296) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 1053958868151468056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399365) (lf 1035930175722487866) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 8191093033839028895752) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83418980732527781374738436) (lf 102263909990424) (lf 936838889426518052) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 8412616103305648078876) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845519) (lf 1080990361923141696) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485287) (lf 6124994649384040972300) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 120407194820755) (lf 6442975243) (lf 882806689014251576) (lf 120407194820755)) (node (lf 3825655861) (lf 9150548925446248644652) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881943) (lf 9371999943915899535436) (lf 122610110881943) (lf 122610110881943)) (node (lf 991297) (lf 6789095454835348815892) (lf 991297) (lf 991297)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 7231979443291280621590) (lf 9463472261)) (node (lf 99517413499013) (lf 98960341893144) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 9371846809433940754486) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144036915530023070) (lf 630578721601978376) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1695883) (lf 3490139) (lf 999887085186564128) (lf 1695883)) (node (lf 26941055131661) (lf 128649974775832) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979607107) (lf 1035937872303685696) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121098345) (lf 765686710423339016) (lf 8121098345) (lf 8121098345))) (node (node (lf 30238650343447) (lf 954848892238331932) (lf 7453313359374526644262) (lf 30238650343447)) (node (lf 12550856883) (lf 1116978477548699676) (lf 12550856883) (lf 12550856883)) (node (lf 114912724066449) (lf 954873078608461896) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856716849) (lf 6789122472035066576908) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88521223397525) (lf 1080976068271767563) (lf 999906876395864132) (lf 88521223397525)) (node (lf 8120705081) (lf 7379517383576880857140) (lf 8120705081) (lf 8120705081)) (node (lf 48934106505241) (lf 8486529211176512684116) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260681) (lf 6272631656766815633428) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1677860873) (lf 3277119) (lf 6272613645666841002010) (lf 1677860873)) (node (lf 100067236438178) (lf 102261024309272) (lf 100067236438178) (lf 100067236438178)) (node (lf 125908377247941) (lf 1144014369366736950) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 5903633718300100444168) (lf 7181492323) (lf 7181492323))) (node (node (lf 9731940489) (lf 3408231) (lf 7674611236765148987428) (lf 9731940489)) (node (lf 11611185293) (lf 7822194192156302082076) (lf 11611185293) (lf 11611185293)) (node (lf 44535388921869) (lf 116554675683392) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071985919098699946) (lf 7453367386077380771848) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 18143619768341) (lf 1053936877918584843) (lf 999890383721447462) (lf 18143619768341)) (node (lf 828761849185206420) (lf 6863008545114027376684) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295916739) (lf 1117002666804510792) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 7231889365801174908940) (lf 1728691) (lf 1728691))) (node (node (lf 6375596059) (lf 1080983764853276683) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 1144013269854847028) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441764553) (lf 9372062999808240975958) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227925) (lf 7231979442191768993812) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155655) (lf 3473693) (lf 7010483406417541988374) (lf 155655)) (node (lf 87046200935750735069642768) (lf 1117024657037197323) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551866551) (lf 1035926877187604532) (lf 140200551866551) (lf 140200551866551)) (node (lf 122060489244874) (lf 1144040757645852768) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 80999653353768227677749252) (lf 3457357) (lf 6125057710773940551712) (lf 80999653353768227677749252)) (node (lf 7046733833) (lf 1053952271081603096) (lf 7046733833) (lf 7046733833)) (node (lf 1646665) (lf 8043735281518988918842) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 7674566185375712411656) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403111059) (lf 3408249) (lf 7969849213937586257956) (lf 10403111059)) (node (lf 12819226791) (lf 900805692213428252) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 1117012562409111616) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332567834702) (lf 6493920523659648335884) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1269787) (lf 1026922976333217803) (lf 7453367408067613327408) (lf 1269787)) (node (lf 101717107859607) (lf 900814489917128748) (lf 101717107859607) (lf 101717107859607)) (node (lf 972894631594852500) (lf 8412697194487219961932) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69826438225983) (lf 6051207677487115059220) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597587) (lf 3244331) (lf 7010510428015306260502) (lf 1597587)) (node (lf 12013854883) (lf 1144000075715018776) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 918834384642506806) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424395685918) (lf 9150639029324633423974) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 253969) (lf 3408215) (lf 7010591498306157215776) (lf 253969)) (node (lf 129204361732267) (lf 981902372551442456) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027399305) (lf 1144016568389992506) (lf 14027399305) (lf 14027399305)) (node (lf 62129454243913) (lf 6494001586253917896712) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516339626117) (lf 6442647559) (lf 1071946878650482724) (lf 99516339626117)) (node (lf 1080961229026328720) (lf 8412670146501176623132) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843418185) (lf 1117021358502264896) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452463) (lf 675616916899020812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8043618172539944263818) (lf 131948912050187) (lf 882809987549134910) (lf 8043618172539944263818)) (node (lf 35737953558553) (lf 9150566939844758159404) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430134423) (lf 8855401042256591503444) (lf 14430134423) (lf 14430134423)) (node (lf 3162371) (lf 6125039689778361270292) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 7453367393773962166294) (lf 10000375941)) (node (lf 1026919682631049378) (lf 1053941275965161496) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926090784102505085681668) (lf 954863183003811894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338137) (lf 6051198663690790535176) (lf 6510338137) (lf 6510338137))) (node (node (lf 927837191354318986) (lf 3244383) (lf 7010510435711887654948) (lf 927837191354318986)) (node (lf 1351106279510458380) (lf 1035953265466703896) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99740291233317385788735498) (lf 1144024264971190336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 7674638242969750470664) (lf 1925227) (lf 1925227))) (node (node (lf 84023517438318590189256710) (lf 1026906486276390940) (lf 828753597881057318) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 9150638988642703196188) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 9371900862525073948744) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194289) (lf 6125057699778824273932) (lf 16175194289) (lf 16175194289))) (node (node (lf 720662262378037388) (lf 116557561462868) (lf 999913473465630800) (lf 720662262378037388)) (node (lf 136351858475188) (lf 8043618184630142189620) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332287332377) (lf 9150639019429028773972) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 738671709728833556) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9664798852) (lf 3440961) (lf 7969714100451206758426) (lf 9664798852)) (node (lf 1035927981531652258) (lf 112155286831128) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7822338331541218279556) (lf 900822184887844922) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 6789077433839769534472) (lf 15369789603) (lf 15369789603))) (node (node (lf 10805715081) (lf 3441003) (lf 7010555471708161441828) (lf 10805715081)) (node (lf 3288719399) (lf 810733699129049116) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920104460) (lf 1080980466318344256) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1925293) (lf 882780300735184904) (lf 1925293) (lf 1925293))) (node (node (lf 18143619768329) (lf 1144008871808172043) (lf 7674638261661448142890) (lf 18143619768329)) (node (lf 34638441930791) (lf 837764092986343468) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 9150611991234194735176) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 7010555458514021908492) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829787) (lf 125353654517856) (lf 10805829787) (lf 10805829787)) (node (lf 104466155389082) (lf 8855337974269622157364) (lf 104466155389082) (lf 104466155389082)) (node (lf 1117012018962530504) (lf 1080983764853325914) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3211543) (lf 7674728321559367811092) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3211553) (lf 720658410730946582) (lf 286739)) (node (lf 88521290514576) (lf 85766202163224) (lf 88521290514576) (lf 88521290514576)) (node (lf 140200551833759) (lf 1144013269855109172) (lf 140200551833759) (lf 140200551833759)) (node (lf 999919527894007962) (lf 1117024657037197408) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 95118293082253) (lf 3211601) (lf 7674584212968361459744) (lf 95118293082253)) (node (lf 7046897673) (lf 954875276826345496) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745221) (lf 9371900854828492554298) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 6272631650169745866760) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161240211) (lf 3416479) (lf 7674728330355460833316) (lf 14161240211)) (node (lf 3288719405) (lf 85768349941788) (lf 3288719405) (lf 3288719405)) (node (lf 1712335) (lf 128649974775872) (lf 1712335) (lf 1712335)) (node (lf 132507192090855) (lf 7453151215494289850380) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85232590957989897477251082) (lf 1080966174479351866) (lf 8191327243009885143088) (lf 85232590957989897477251082)) (node (lf 105015642742935) (lf 8855355984270085161004) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775720983) (lf 1053954470105055308) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114579134) (lf 7010438369321756573716) (lf 17114579134) (lf 17114579134)))) (node (node (node (lf 872488965) (lf 3375405) (lf 7453277321781414592534) (lf 872488965)) (node (lf 8338730055520019054755) (lf 900814488306286616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 100062001102902) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 5903588682303826657288) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 647215) (lf 3211609) (lf 855771897110446112) (lf 647215)) (node (lf 129205167022243) (lf 1080981565829988376) (lf 129205167022243) (lf 129205167022243)) (node (lf 119310502109321) (lf 9150620990736868098106) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274569) (lf 7674593206973476683784) (lf 7047274569) (lf 7047274569))) (node (node (lf 810733704834072708) (lf 131950724382744) (lf 7010555472807673069606) (lf 810733704834072708)) (node (lf 1466419) (lf 9371900838335818137628) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 1144050653250650176) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372026984762365821102) (lf 6789095450437302304780) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 18143888236565) (lf 954873077803057159) (lf 999903577860980798) (lf 18143888236565)) (node (lf 66524279136281) (lf 1080958476085887020) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287348821) (lf 8634058127770183745620) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 7010483405318030360596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 909809595080851478) (lf 13221666949)) (node (lf 1026919682631049348) (lf 837769590141796376) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111478853827) (lf 963870382258569270) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510338081) (lf 6789068426640514777096) (lf 6510338081) (lf 6510338081))) (node (node (lf 3288473613) (lf 3514795) (lf 7969741127546529169444) (lf 3288473613)) (node (lf 97318390292621) (lf 1053968763756265496) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314768067) (lf 112156629106752) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545428901930) (lf 8781442887394336833544) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 118208171532435) (lf 810742494416699403) (lf 8191210143922015158310) (lf 118208171532435)) (node (lf 11363446580124630417428) (lf 7379508371979579588652) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1728595) (lf 9371909869724328706120) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 7453223273088327909388) (lf 974947) (lf 974947))) (node (node (lf 87971467526284) (lf 981902375839809622) (lf 87971467526284) (lf 87971467526284)) (node (lf 1531963) (lf 954862082686713908) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 9150566962934502342742) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 7674593213570546450452) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13422952585) (lf 3195205) (lf 6789149501329412243482) (lf 13422952585)) (node (lf 7046750245) (lf 6442975256) (lf 7046750245) (lf 7046750245)) (node (lf 8412670172896167501956) (lf 102261024358458) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442819) (lf 7969669054559328321544) (lf 15772442819) (lf 15772442819))) (node (node (lf 14027071633) (lf 3162479) (lf 792723701350400036) (lf 14027071633)) (node (lf 4228243499) (lf 8855247889082935050268) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082829) (lf 117654187327552) (lf 114912724082829) (lf 114912724082829)) (node (lf 1876173) (lf 8191291192222633558024) (lf 1876173) (lf 1876173))) (node (node (lf 48929945346057) (lf 98962489376779) (lf 7674755355251759988778) (lf 48929945346057)) (node (lf 34638307581975) (lf 900814488306450476) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 9150639012831959007304) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 7010591487311040937996) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579287) (lf 131950724382816) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 9150503893848021368884) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354006204616) (lf 8634112174264247173210) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326231) (lf 8191291198819703324692) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 7010501420816051503126) (lf 1138821)) (node (lf 10805805200) (lf 963856087935844376) (lf 10805805200) (lf 10805805200)) (node (lf 1144019321196232862) (lf 7527109351664846848054) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825498701911) (lf 8855473108646722584676) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 112711552966797) (lf 3342673) (lf 6789149504627947126816) (lf 112711552966797)) (node (lf 1400875) (lf 1117004865827602456) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 9371909862027747311674) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007335) (lf 7231862342004387381256) (lf 15504007335) (lf 15504007335))) (node (node (lf 46731190542357) (lf 85771235328024) (lf 8191264186018032074788) (lf 46731190542357)) (node (lf 4362477613) (lf 1080949679992602652) (lf 4362477613) (lf 4362477613)) (node (lf 14966972619) (lf 1053967664244621376) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058063) (lf 666609717644263436) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 102814874558611) (lf 116557561364544) (lf 7969849224932702535736) (lf 102814874558611)) (node (lf 855785096552431766) (lf 8634031084182186917932) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122610110882003) (lf 8634103159368411021388) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040481) (lf 5903651739295679725588) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1409392645) (lf 3522861) (lf 8781442895090918227990) (lf 1409392645)) (node (lf 6778429477) (lf 1026915279751708696) (lf 6778429477) (lf 6778429477)) (node (lf 1859779) (lf 1116992771199598646) (lf 1859779) (lf 1859779)) (node (lf 140202699579551) (lf 6493884492663606050824) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1433745) (lf 3359067) (lf 909815092638990368) (lf 1433745)) (node (lf 8633913990596238000266) (lf 1117012562409111576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033081294923) (lf 963880277192015936) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500738633) (lf 8781397851398063046664) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822230220957683957892) (lf 819740903416971292) (lf 8191147093527231856678) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 1026906483659112476) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461164236816) (lf 8855355999663247949896) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856913489) (lf 693631315408535564) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1279039888305635348) (lf 1080973869248479243) (lf 8191291225207982391364) (lf 1279039888305635348)) (node (lf 3825639449) (lf 9371999926323713490988) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348809) (lf 1053958868151566420) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 7969714097152671875092) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3506491) (lf 8781623039076013375510) (lf 188423)) (node (lf 6912598055) (lf 100062001020952) (lf 6912598055) (lf 6912598055)) (node (lf 117111747322053) (lf 1035927976699232310) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510223393) (lf 7674512142180183867400) (lf 6510223393) (lf 6510223393))) (node (node (lf 5435957257) (lf 3457381) (lf 6789167521225479897124) (lf 5435957257)) (node (lf 11611234445) (lf 1117024657037197336) (lf 11611234445) (lf 11611234445)) (node (lf 8634058123378647646346) (lf 1117004865827602496) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962059) (lf 7674701293364533772296) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117658348609682) (lf 918828891312324652) (lf 882796793409601574) (lf 117658348609682)) (node (lf 101716973740181) (lf 810742497369554988) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107586627) (lf 1026930672914923592) (lf 6107586627) (lf 6107586627)) (node (lf 679987) (lf 6789149493632830849036) (lf 679987) (lf 679987))) (node (node (lf 4228128799) (lf 1080981567642140758) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629402) (lf 1026919677798383668) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 103971162662587912732344344) (lf 1117010363385905238) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293455) (lf 7010555462912068419604) (lf 3293455) (lf 3293455)))) (node (node (node (lf 352267) (lf 3408201) (lf 7674638252865355120666) (lf 352267)) (node (lf 3825524745) (lf 131948912050200) (lf 3825524745) (lf 3825524745)) (node (lf 15503909065) (lf 1116994970222854202) (lf 15503909065) (lf 15503909065)) (node (lf 57731139018789) (lf 7674539163777948139528) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1543675923) (lf 3482023) (lf 7674674287159932289060) (lf 1543675923)) (node (lf 7449600047) (lf 819740898383806492) (lf 7449600047) (lf 7449600047)) (node (lf 114912724033677) (lf 1080981565829988416) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 999873891047030792) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 1080962874132037643) (lf 7010591507102250238000) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 981879282807078956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531270608053633044) (lf 954875277631717452) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121032793) (lf 8781532961585907662860) (lf 8121032793) (lf 8121032793))) (node (node (lf 14966579351) (lf 139646433230859) (lf 14966579351) (lf 14966579351)) (node (lf 34638576148527) (lf 8634031088580233429044) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224275530) (lf 1035953265466703968) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 5903651740395191353366) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3326235) (lf 6125039690877872898070) (lf 155653)) (node (lf 53330676293661) (lf 1080992560946429963) (lf 53330676293661) (lf 53330676293661)) (node (lf 96114251522628260181950494) (lf 9371909858729212428340) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245066907) (lf 1053968763756265568) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1663115) (lf 3342667) (lf 8191327230915257237530) (lf 1663115)) (node (lf 7046832165) (lf 963880277192015896) (lf 7046832165) (lf 7046832165)) (node (lf 126458200129730) (lf 918836585008037946) (lf 126458200129730) (lf 126458200129730)) (node (lf 1603338648727093284) (lf 6789122469836043321352) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 10403094675) (lf 3506547) (lf 7231979450987862016036) (lf 10403094675)) (node (lf 11745452199) (lf 837755299040804892) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 1035947767908483136) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 6051198665889813790732) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 84628054252200188107210772) (lf 963872584167505978) (lf 7674701315354766327856) (lf 84628054252200188107210772)) (node (lf 101717107957911) (lf 1116987273641459756) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 9150548943038434689100) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089087) (lf 8191327223218675843084) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3522857) (lf 6272640665065582018582) (lf 1335435)) (node (lf 12013838499) (lf 1053928081825431576) (lf 12013838499) (lf 12013838499)) (node (lf 4362592289) (lf 8412553067204515938358) (lf 4362592289) (lf 4362592289)) (node (lf 105785658228184424664186958) (lf 9371999957110039068772) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 7527046286980775231620) (lf 3490133) (lf 7010555469509138186272) (lf 7527046286980775231620)) (node (lf 90068884532267570048622602) (lf 1080980466318344216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14564270277) (lf 1053944574500405306) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 738665112659066888) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 99516339626131) (lf 4295163911) (lf 8781587017975575740452) (lf 99516339626131)) (node (lf 132503030833297) (lf 918820092333621276) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 1117019159478976576) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 7231799293808627335180) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120409073868947) (lf 9328918592) (lf 7969903268128231079992) (lf 120409073868947)) (node (lf 31339772813337) (lf 981879283209945132) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384919) (lf 9150666036628746534988) (lf 14564384919) (lf 14564384919)) (node (lf 925793) (lf 7010456383720266088468) (lf 925793) (lf 925793)))) (node (node (node (lf 10000343173) (lf 3473717) (lf 7969849206241004863510) (lf 10000343173)) (node (lf 125906229502117) (lf 900818886352863256) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505183301) (lf 918834385984782390) (lf 55530505183301) (lf 55530505183301)) (node (lf 1144036915261587614) (lf 5534689829625983565832) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 1433759) (lf 3539291) (lf 1071944679627227168) (lf 1433759)) (node (lf 24741897609229) (lf 131948912312344) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 1053952271081603136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584161865) (lf 6789194527430081380360) (lf 7584161865) (lf 7584161865))) (node (node (lf 47832447000599) (lf 963856091493089308) (lf 7674674288259443916838) (lf 47832447000599)) (node (lf 12282388643) (lf 1144000075715575836) (lf 12282388643) (lf 12282388643)) (node (lf 132505178546321) (lf 8634031099575349706824) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129454063665) (lf 7010483400919983849484) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88521223397517) (lf 1117004867103031372) (lf 936859780147445834) (lf 88521223397517)) (node (lf 8120639513) (lf 8043600170231632674868) (lf 8120639513) (lf 8120639513)) (node (lf 66526426882073) (lf 9150611997831264501844) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 6493992585651732906004) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899151881) (lf 3309887) (lf 6789122479731647971354) (lf 4899151881)) (node (lf 126455515504802) (lf 1116994970222805016) (lf 126455515504802) (lf 126455515504802)) (node (lf 117111747289221) (lf 9150611981338590085174) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 6051207670890045292552) (lf 15504023779) (lf 15504023779))) (node (node (lf 10805715085) (lf 3457383) (lf 8191120070829955956772) (lf 10805715085)) (node (lf 792728653582860428) (lf 774704904257503260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 42336231399437) (lf 1026937269984591936) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974507) (lf 7674728314962298044424) (lf 1974507) (lf 1974507))) (node (node (lf 13745439023113) (lf 1080958476085461003) (lf 1071947978162110502) (lf 13745439023113)) (node (lf 99517749035156) (lf 819749694476828716) (lf 99517749035156) (lf 99517749035156)) (node (lf 14295916691) (lf 1144024264971386952) (lf 14295916691) (lf 14295916691)) (node (lf 15168323762) (lf 7453250294686092181516) (lf 15168323762) (lf 15168323762))) (node (node (lf 4228112407) (lf 1117012563684425818) (lf 4228112407) (lf 4228112407)) (node (lf 102816351084699) (lf 7527172400960118521908) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762043093) (lf 1026940568519573594) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277077) (lf 7969849205141493235732) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3490077) (lf 7231844335302459260950) (lf 548871)) (node (lf 87046201075363972919820304) (lf 1144046255204073483) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200551866543) (lf 1053941275965521972) (lf 140200551866543) (lf 140200551866543)) (node (lf 122060489244826) (lf 1080992560946430048) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 81000833945388945089052676) (lf 3490125) (lf 6272631663363885400096) (lf 81000833945388945089052676)) (node (lf 3825606665) (lf 1080973869248479256) (lf 3825606665) (lf 3825606665)) (node (lf 48933703852101) (lf 954865382027067450) (lf 48933703852101) (lf 48933703852101)) (node (lf 125909249589412) (lf 7969714090555602108424) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 12013723795) (lf 3449251) (lf 8191210142822503530532) (lf 12013723795)) (node (lf 16040452263) (lf 918820090991345692) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 1144034160575987776) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 6789068428839538032652) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 50031738724379) (lf 1026922978950807610) (lf 7674728336952530599984) (lf 50031738724379)) (node (lf 105015642841255) (lf 8855337969871575646252) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112082825364) (lf 8855419052257054507084) (lf 117112082825364) (lf 117112082825364)) (node (lf 140203773386943) (lf 6272568606372032331796) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597603) (lf 3260715) (lf 7969741119849947774998) (lf 1597603)) (node (lf 15235080355) (lf 810742494416699416) (lf 15235080355) (lf 15235080355)) (node (lf 5570601027) (lf 954863182198341686) (lf 5570601027) (lf 5570601027)) (node (lf 105785658223678075989245982) (lf 9150666050922397696102) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 385041) (lf 3424599) (lf 7231952427191074488352) (lf 385041)) (node (lf 102815948431523) (lf 117654187327512) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564270217) (lf 8634103149472806371386) (lf 14564270217) (lf 14564270217)) (node (lf 7584161895) (lf 6789149491433807593480) (lf 7584161895) (lf 7584161895))) (node (node (lf 117108525670533) (lf 6442647563) (lf 6789167522324991524902) (lf 117108525670533)) (node (lf 1080961229026328720) (lf 8634031075386093895708) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192781) (lf 1144042956669141056) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017742) (lf 6051225687487578062860) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8043618171440365453450) (lf 131950724382784) (lf 936853183077679166) (lf 8043618171440365453450)) (node (lf 66524816023607) (lf 1026915279752134700) (lf 66524816023607) (lf 66524816023607)) (node (lf 14967038103) (lf 9150548947436481200212) (lf 14967038103) (lf 14967038103)) (node (lf 3195139) (lf 6272613642368306118676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 7674728322658879438870) (lf 11074117765)) (node (lf 1026915284114751620) (lf 1080962874132037656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 8855392018564662329398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 6124985639985762959368) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1187857) (lf 3277151) (lf 7231871364596804927524) (lf 1187857)) (node (lf 1351104630041640972) (lf 1053967664244621336) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410416455883) (lf 954875276826345536) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 7969786148149640167432) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517546404981246148614) (lf 1080949679992307723) (lf 8781478932684030279718) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 9371999917527620468764) (lf 1482805) (lf 1482805)) (node (lf 1080978823360118928) (lf 963880277863219272) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507191877809) (lf 6272631652368769122316) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 87971467575444) (lf 1053958868151468043) (lf 8781650096957661364312) (lf 87971467575444)) (node (lf 136351858475188) (lf 837768493180338228) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526426865737) (lf 9150666041026793046100) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 6494001592850987663380) (lf 3260685) (lf 3260685)))) (node (node (node (lf 109960827576452) (lf 3522881) (lf 6272631660065350516762) (lf 109960827576452)) (node (lf 3288653861) (lf 116553870213144) (lf 3288653861) (lf 3288653861)) (node (lf 8412634141899923931268) (lf 918836583665762362) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772475619) (lf 7010438362724686807048) (lf 15772475619) (lf 15772475619))) (node (node (lf 11879456905) (lf 3457387) (lf 7453277329477995986980) (lf 11879456905)) (node (lf 4228259887) (lf 810733701276532764) (lf 4228259887) (lf 4228259887)) (node (lf 1495237412451287052) (lf 1117009263874179136) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974501) (lf 7674755336560062316552) (lf 1974501) (lf 1974501))) (node (node (lf 31338296188951) (lf 98965375156276) (lf 792726999885283370) (lf 31338296188951)) (node (lf 34638441930775) (lf 837764095133827116) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569923) (lf 8855473093253559795784) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 7453277316283856453644) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805829783) (lf 126450683084811) (lf 10805829783) (lf 10805829783)) (node (lf 102816283967642) (lf 8043699249423435006004) (lf 102816283967642) (lf 102816283967642)) (node (lf 119311374647496) (lf 1117012562409160794) (lf 119311374647496) (lf 119311374647496)) (node (lf 3227927) (lf 7674755343157132083220) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3244321) (lf 6125057705276382412822) (lf 548883)) (node (lf 10805821596) (lf 900805692213133336) (lf 10805821596) (lf 10805821596)) (node (lf 860289795624386718) (lf 9150611980239078457396) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1826911) (lf 1144046255204073568) (lf 1826911) (lf 1826911))) (node (node (lf 112710479126669) (lf 3244369) (lf 7969732118148251156512) (lf 112710479126669)) (node (lf 10920940896786848202788) (lf 963882476215304216) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 48933166948361) (lf 8043744288718243676218) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400238713586335782) (lf 6493992579054663139336) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 882795693897973796) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 1026906483658850332) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 131948912312384) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735787) (lf 7674512144379207122956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85232590957989897410068490) (lf 1116994971498381370) (lf 999895881279586352) (lf 85232590957989897410068490)) (node (lf 855785096552530086) (lf 9150503889449974857772) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12618104422856315822162) (lf 1080976068271931468) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140203706269886) (lf 7674521155976508391444) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1409359877) (lf 3440941) (lf 7674638250666331865110) (lf 1409359877)) (node (lf 1351717) (lf 954857684640038936) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 1026920777310011446) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612367) (lf 6051162634893771505672) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 81605370723245044590002182) (lf 3227993) (lf 8191237162221244547104) (lf 81605370723245044590002182)) (node (lf 6862972516324592599178) (lf 1117010363385823256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311039013001) (lf 9150639005135377612858) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642341) (lf 7969741112153366380552) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 954848892909928580) (lf 136348770959384) (lf 7453277330577507614758) (lf 954848892909928580)) (node (lf 3691421747) (lf 963856088607408156) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 918844281589432392) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372026984762097385646) (lf 7010456379322219577356) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143888236557) (lf 109957605818375) (lf 7674755369545411149892) (lf 18143888236557)) (node (lf 4362543157) (lf 1116987273641721900) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603593) (lf 9150566961834990714964) (lf 48934106603593) (lf 48934106603593)) (node (lf 3449251) (lf 7231844334202947633172) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 8191291199919214952470) (lf 13221798021)) (node (lf 1368103) (lf 100059853537304) (lf 1368103) (lf 1368103)) (node (lf 125907571876035) (lf 9371909859828724056118) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510288977) (lf 7010429355525432049672) (lf 6510288977) (lf 6510288977))) (node (node (lf 5435957261) (lf 3375461) (lf 8191102056431446442020) (lf 5435957261)) (node (lf 11879686315) (lf 1080990361923141656) (lf 11879686315) (lf 11879686315)) (node (lf 8043708269824413548682) (lf 1026932871938015296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630361895557480490) (lf 7010591485112017682440) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 118209782145171) (lf 837764092583575563) (lf 855775195645329446) (lf 118209782145171)) (node (lf 1387137825643986964) (lf 7527082324569524437036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839167571) (lf 981894676372734024) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 7674584201973245181964) (lf 974899) (lf 974899))) (node (node (lf 1302559) (lf 117654187327495) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 963869282075672628) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287234073) (lf 1026938369496318038) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 747678908983590932) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138699) (lf 3227973) (lf 7231889373497756303386) (lf 1138699)) (node (lf 3825606695) (lf 125351036977176) (lf 3825606695) (lf 3825606695)) (node (lf 14430052547) (lf 1026922976333267002) (lf 14430052547) (lf 14430052547)) (node (lf 15772442787) (lf 675614717875765256) (lf 15772442787) (lf 15772442787))) (node (node (lf 14027202705) (lf 3285391) (lf 8781442902787499622436) (lf 14027202705)) (node (lf 7449468971) (lf 9150395794262824747036) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 1026938369496236096) (lf 112713566560397) (lf 112713566560397)) (node (lf 1876141) (lf 936823496263729160) (lf 1876141) (lf 1876141))) (node (node (lf 18143619751945) (lf 98965375418420) (lf 8191264189316566958122) (lf 18143619751945)) (node (lf 65425170161703) (lf 918828887084367916) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972254741) (lf 9150666034429723279432) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 7453340366678639755276) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095707) (lf 136347495694343) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956091) (lf 8043735278220454035508) (lf 69823350956091) (lf 69823350956091)) (node (lf 1794139) (lf 9150621008329054142554) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 936830093333495828) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 7231862349700968775702) (lf 1204357)) (node (lf 2885984291) (lf 981870486713761816) (lf 2885984291) (lf 2885984291)) (node (lf 1144019320927797406) (lf 7822257256844736544822) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701855) (lf 9150621013826612281444) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 6346382602072256233604) (lf 3375445) (lf 7010510433512864399392) (lf 6346382602072256233604)) (node (lf 58826892337187) (lf 963886874261880856) (lf 58826892337187) (lf 58826892337187)) (node (lf 57729796874249) (lf 981886979791339578) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 7453223270889304653832) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801155093) (lf 94567328481304) (lf 909817291662245924) (lf 46732801155093)) (node (lf 7583703085) (lf 1116978477548437532) (lf 7583703085) (lf 7583703085)) (node (lf 16040714443) (lf 1080989262411497536) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058031) (lf 8781316788803793485836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120407060603027) (lf 117653516058631) (lf 8191210153817619808312) (lf 120407060603027)) (node (lf 855784546461073558) (lf 8855392013067104190508) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384979) (lf 9150611993433217990732) (lf 14564384979) (lf 14564384979)) (node (lf 1040449) (lf 6051225691885624573972) (lf 1040449) (lf 1040449)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 7010591492808599076886) (lf 2483134469)) (node (lf 55528894341157) (lf 1053936877918584856) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 1144014369366474806) (lf 14161633475) (lf 14161633475)) (node (lf 1144036915530088654) (lf 7231754255613330292744) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1695889) (lf 3391835) (lf 7969930276531855818784) (lf 1695889)) (node (lf 8633913991695749628042) (lf 1144034160575987736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829174317131) (lf 981894675969933376) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121032805) (lf 6494019600652427411464) (lf 8121032805) (lf 8121032805))) (node (node (lf 954862087519248516) (lf 837755301926486044) (lf 792724800862027814) (lf 954862087519248516)) (node (lf 12550840499) (lf 1035913683048071196) (lf 12550840499) (lf 12550840499)) (node (lf 114912858317001) (lf 9150503904843137646664) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913457) (lf 6051252709085342334988) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1279039888305635340) (lf 1080973871060746312) (lf 936856481612562500) (lf 1279039888305635340)) (node (lf 8120639541) (lf 9150666019036560490540) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769431) (lf 1080980466318442580) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 8191075026037589147668) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3522875) (lf 999881587628425238) (lf 319495)) (node (lf 6912663591) (lf 1116992771199516696) (lf 6912663591) (lf 6912663591)) (node (lf 125908377215173) (lf 1053942375477149750) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 7969660047360073564168) (lf 1859683) (lf 1859683))) (node (node (lf 3288604689) (lf 3506533) (lf 7010528450110397169700) (lf 3288604689)) (node (lf 97318390243469) (lf 6641602571436743295004) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478159274122) (lf 1144026463994478656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962027) (lf 8191210127429340741640) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117659959222418) (lf 94564442800139) (lf 7969930279830390702118) (lf 117659959222418)) (node (lf 101716973625493) (lf 8855247897879028072492) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586579) (lf 1035937872303882312) (lf 6107586579) (lf 6107586579)) (node (lf 1666396739890462770) (lf 7453232280287582666764) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6375612447) (lf 119853210615819) (lf 6375612447) (lf 6375612447)) (node (lf 1414162721943142426) (lf 1053941275965259828) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 103972048106303450790821912) (lf 1144031961552781398) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326223) (lf 7674638249566820237332) (lf 3326223) (lf 3326223)))) (node (node (node (lf 614411) (lf 3490121) (lf 8191210137324945391642) (lf 614411)) (node (lf 7046897703) (lf 136347495432216) (lf 7046897703) (lf 7046897703)) (node (lf 15503843523) (lf 1144016568389730362) (lf 15503843523) (lf 15503843523)) (node (lf 1603338648727339076) (lf 693629116385280008) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1812111379) (lf 3359091) (lf 7969822192339821985828) (lf 1812111379)) (node (lf 11879702699) (lf 819740900531290140) (lf 11879702699) (lf 11879702699)) (node (lf 14027432077) (lf 1117010363385823296) (lf 14027432077) (lf 14027432077)) (node (lf 62129856929895) (lf 1071931485487693832) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 48929945329673) (lf 1026920779927552054) (lf 7674674293757002055728) (lf 48929945329673)) (node (lf 93696104703966975552176150) (lf 94564442964012) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1531272257522401300) (lf 9150539935839179931724) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 13872496543862660726840) (lf 8191264172823892541452) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14966841503) (lf 139647305891936) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705591) (lf 8855392017465150701620) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224275482) (lf 1053967664244621408) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 7010456384819777716246) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 6493974572352735019030) (lf 286725)) (node (lf 53330676293657) (lf 1117021358502264843) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911309487) (lf 8486484157588052852788) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245001371) (lf 1080990361923141728) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1155085) (lf 3375437) (lf 972862188887408666) (lf 1155085)) (node (lf 3825508361) (lf 109957605818392) (lf 3825508361) (lf 3825508361)) (node (lf 126458200178888) (lf 9150503897146556252218) (lf 126458200178888) (lf 126458200178888)) (node (lf 15369789605) (lf 7010483398720960593928) (lf 15369789605) (lf 15369789605))) (node (node (lf 12013707411) (lf 3539315) (lf 7453340379872779288612) (lf 12013707411)) (node (lf 12819226795) (lf 9150422815860589019164) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 1053962166686400576) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324303) (lf 6124985642184786214924) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 84628054252196339615170568) (lf 981886982677020730) (lf 7969849220534656024624) (lf 84628054252196339615170568)) (node (lf 105015777091751) (lf 1144008871808335916) (lf 105015777091751) (lf 105015777091751)) (node (lf 118761551708356) (lf 9371909871923351961676) (lf 118761551708356) (lf 118761551708356)) (node (lf 8523735103) (lf 5682272796012252938260) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1597579) (lf 3162411) (lf 6494001593950499291158) (lf 1597579)) (node (lf 15235063971) (lf 1080949679992307736) (lf 15235063971) (lf 15235063971)) (node (lf 11806208975238511067168) (lf 9150422830154240180278) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 105784551419033653416149022) (lf 9150666049822886068324) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 139275) (lf 3539285) (lf 7674638256163890004000) (lf 139275)) (node (lf 90068884532267569981440010) (lf 1117009263874179096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490495625) (lf 1080966172667281466) (lf 13490495625) (lf 13490495625)) (node (lf 7047274597) (lf 8781388844198808289288) (lf 7047274597) (lf 7047274597))) (node (node (lf 117108525670547) (lf 9328656408) (lf 972867686445547556) (lf 117108525670547)) (node (lf 97318457409680) (lf 8855355975473992138780) (lf 97318457409680) (lf 97318457409680)) (node (lf 62128917192783) (lf 1144040757645852736) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485231) (lf 7453160222693544607756) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6862900449933387776138) (lf 126450682822667) (lf 972878681561825336) (lf 6862900449933387776138)) (node (lf 66524279136309) (lf 8486484153190006341676) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967038163) (lf 9372026965513663807564) (lf 14967038163) (lf 14967038163)) (node (lf 925761) (lf 7969687075554907602964) (lf 925761) (lf 925761)))) (node (node (node (lf 11074084997) (lf 3506485) (lf 8191210135125922136086) (lf 11074084997)) (node (lf 125906229436549) (lf 98962489376792) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042054213) (lf 9150503894947532996662) (lf 55531042054213) (lf 55531042054213)) (node (lf 9371950412022486253726) (lf 5682263782215928414216) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1695903) (lf 3162463) (lf 6494001601647080685604) (lf 1695903)) (node (lf 26941055082509) (lf 136347495694360) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 1080973869248479296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032777) (lf 7010555456314998652936) (lf 8121032777) (lf 8121032777))) (node (node (lf 47832446984211) (lf 981870490002604060) (lf 7969822193439333613606) (lf 47832446984211)) (node (lf 12282388627) (lf 9150611967044938924060) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823360118984) (lf 8855392028460266979400) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7583965233) (lf 7969714092754625363980) (lf 7583965233) (lf 7583965233))) (node (node (lf 86322065875085) (lf 963886877818667092) (lf 972891875701358672) (lf 86322065875085)) (node (lf 136901614297269) (lf 819754094670823476) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287332425) (lf 9150621005030519259220) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 7010501419716539875348) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 7010483408616565243930) (lf 79791760533807327459983364)) (node (lf 126456052375714) (lf 1144016568389681176) (lf 126456052375714) (lf 126456052375714)) (node (lf 125908377182341) (lf 9371972910223507357750) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772459235) (lf 6124994647185017716744) (lf 15772459235) (lf 15772459235))) (node (node (lf 11879456909) (lf 3228009) (lf 765702103586127908) (lf 11879456909)) (node (lf 1433647) (lf 8412490002516081475612) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1035944469373550656) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925349) (lf 7969876220142187741192) (lf 1925349) (lf 1925349))) (node (node (lf 31337759301653) (lf 1116987273641295883) (lf 7010555475006696325162) (lf 31337759301653)) (node (lf 101167217803412) (lf 7379517379178834346028) (lf 101167217803412) (lf 101167217803412)) (node (lf 14698602707) (lf 8486529204579442917448) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 8191120057635816423436) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596055) (lf 1144034161448697946) (lf 6375596055) (lf 6375596055)) (node (lf 104466155454634) (lf 900818887963639860) (lf 104466155454634) (lf 104466155454634)) (node (lf 136903762043081) (lf 1035947767908532314) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326229) (lf 855765300040679444) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 7674566193072293806102) (lf 155659)) (node (lf 87046201075363972919787536) (lf 774704900767711256) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 140200551866527) (lf 1080962874132398132) (lf 140200551866527) (lf 140200551866527)) (node (lf 122060489179290) (lf 1117021358502264928) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 81000834017446539126980612) (lf 3539277) (lf 6493992592248802672672) (lf 81000834017446539126980612)) (node (lf 7046897713) (lf 1117002666804314136) (lf 7046897713) (lf 7046897713)) (node (lf 57729796874309) (lf 8855392020763685584954) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 720650714149552136) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3187075) (lf 855774096133701668) (lf 14161207443)) (node (lf 16040583343) (lf 954848888547180572) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 125351037239360) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332299202606) (lf 7010429357724455305228) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85231410240267290920763402) (lf 1053944576715079738) (lf 7969930285327948841008) (lf 85231410240267290920763402)) (node (lf 105015642841239) (lf 7822338316140471222316) (lf 105015642841239) (lf 105015642841239)) (node (lf 118761551593620) (lf 1026932871938179148) (lf 118761551593620) (lf 118761551593620)) (node (lf 17114710238) (lf 6493929535256949604372) (lf 17114710238) (lf 17114710238)))) (node (node (node (lf 873787397950750852) (lf 3309867) (lf 747680008495218710) (lf 873787397950750852)) (node (lf 12013887651) (lf 819749693805658136) (lf 12013887651) (lf 12013887651)) (node (lf 1614019) (lf 963870381587300406) (lf 1614019) (lf 1614019)) (node (lf 122610245099727) (lf 5460866824533992112136) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 385055) (lf 3490135) (lf 7453313356075991760928) (lf 385055)) (node (lf 129205167038635) (lf 1026938369496236056) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311039013061) (lf 9150611983537613340730) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500755017) (lf 7010510420318724866056) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117110136348821) (lf 9328918552) (lf 765703203097755686) (lf 117110136348821)) (node (lf 131953275027600) (lf 8855392004271011168284) (lf 131953275027600) (lf 131953275027600)) (node (lf 62128917192777) (lf 1117024657037197376) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017710) (lf 6125012663782550487052) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043618172539877081226) (lf 136348770959424) (lf 8191327250706466537534) (lf 8043618172539877081226)) (node (lf 3825655833) (lf 1035922479141093420) (lf 3825655833) (lf 3825655833)) (node (lf 999917878962176150) (lf 9371909876321398472788) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3227907) (lf 6493974571253223391252) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3473719) (lf 882787997316579350) (lf 13221601413)) (node (lf 1026919682161262724) (lf 1116991671687872536) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115941660810297348) (lf 9150539923744552026166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338129) (lf 6272559592575707807752) (lf 6510338129) (lf 6510338129))) (node (node (lf 1140957193) (lf 3318163) (lf 7453232293481722200100) (lf 1140957193)) (node (lf 1351106279510409228) (lf 1080989262411497496) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410282221763) (lf 963882476215304256) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098570) (lf 8191147077034557440008) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 84023517546408279848181766) (lf 1116978478823964700) (lf 7674701309857208188966) (lf 84023517546408279848181766)) (node (lf 1387139475112869924) (lf 9372062967922403770396) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1080978823360086160) (lf 8412679177889687191624) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16174948529) (lf 6789140486433576091660) (lf 16174948529) (lf 16174948529))) (node (node (lf 87971467575436) (lf 1080980466318344203) (lf 87971467575436) (lf 87971467575436)) (node (lf 16644513974) (lf 900818886352961588) (lf 16644513974) (lf 16644513974)) (node (lf 48933972287513) (lf 9372062998708729348180) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293453) (lf 6789149498030877360148) (lf 3293453) (lf 3293453)))) (node (node (node (lf 109960827576452) (lf 3547567) (lf 6789140494130157486106) (lf 109960827576452)) (node (lf 3825524773) (lf 117653516058648) (lf 3825524773) (lf 3825524773)) (node (lf 8412670170696942895236) (lf 954865381221597242) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 7453160220494521352200) (lf 15504007363) (lf 15504007363))) (node (node (lf 14026940553) (lf 3506539) (lf 7674638258362913259556) (lf 14026940553)) (node (lf 7449485359) (lf 8412526031313100505116) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 1144030862041055296) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974477) (lf 909801898499457032) (lf 1974477) (lf 1974477))) (node (node (lf 48930482233367) (lf 918833285130780683) (lf 7453313361573549899818) (lf 48930482233367)) (node (lf 31339772698647) (lf 9150422824656682041388) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569875) (lf 9150620998433449492552) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 7674638245168773726220) (lf 8523800663) (lf 8523800663))) (node (node (lf 12819112095) (lf 128649974775819) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 918833286473154612) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136354006221012) (lf 1144034160576036954) (lf 136354006221012) (lf 136354006221012)) (node (lf 3277079) (lf 909808495569223700) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548899) (lf 3277089) (lf 6493992586751244533782) (lf 548899)) (node (lf 88521290514576) (lf 918820090991050776) (lf 88521290514576) (lf 88521290514576)) (node (lf 1144019321196298414) (lf 9371999930721760002100) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690034775) (lf 1144050653250650208) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 112711552868493) (lf 3260753) (lf 738678306798600224) (lf 112711552868493)) (node (lf 10920940896786177097736) (lf 112156629106712) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 57729259970569) (lf 963872581281824826) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911075) (lf 6789140484234552836104) (lf 16040911075) (lf 16040911075))) (node (node (lf 1220629) (lf 85771235328007) (lf 7674755351953225105444) (lf 1220629)) (node (lf 4362477615) (lf 1035913683047809052) (lf 4362477615) (lf 4362477615)) (node (lf 16040730831) (lf 136347495694400) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090799) (lf 7969660049559096819724) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102815008792731) (lf 112155286831115) (lf 1071953475720249392) (lf 102815008792731)) (node (lf 855785096552530070) (lf 8043735273822407524396) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 103367511432038939215151126) (lf 1117004865827766348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040505) (lf 7969669061156398088212) (lf 1040505) (lf 1040505)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 8191147084731138834454) (lf 2483101701)) (node (lf 3557138469) (lf 963864884028997656) (lf 3557138469) (lf 3557138469)) (node (lf 1663171) (lf 1053942375476887606) (lf 1663171) (lf 1663171)) (node (lf 140202699612319) (lf 6124949611188743929864) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1187979) (lf 3277145) (lf 882793494874718240) (lf 1187979)) (node (lf 8633859947400709554314) (lf 1144031961552699416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 972891882211803272) (lf 918844280247222336) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129454227529) (lf 8191102041038283653128) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 954862087519248530) (lf 774704907143184412) (lf 7674638259462424887334) (lf 954862087519248530)) (node (lf 3959857203) (lf 9150548916650155622428) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298487312) (lf 8412634141893413404744) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9372022478413690945710) (lf 7453178237092054122508) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 15944730714125) (lf 109957605818379) (lf 909834883848290372) (lf 15944730714125)) (node (lf 35737953542169) (lf 1144008871808598060) (lf 35737953542169) (lf 35737953542169)) (node (lf 66526426882133) (lf 1026937269984690260) (lf 66526426882133) (lf 66526426882133)) (node (lf 3514795) (lf 7453205263087864905748) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 3440955) (lf 936831192845123606) (lf 7231862348606289805445)) (node (lf 3691307043) (lf 900819985864507416) (lf 3691307043) (lf 3691307043)) (node (lf 117111747289283) (lf 981884780768084022) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 7231790284410349322248) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 2214731785) (lf 3391845) (lf 747687705076613156) (lf 2214731785)) (node (lf 95119232770189) (lf 1117019159478976536) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 1053954470104891456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 828737105206640648) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782210711) (lf 900814492802809900) (lf 7453367402570055188518) (lf 118209782210711)) (node (lf 1387139475112755220) (lf 7822230229749414133804) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6107603027) (lf 8855419050058031251528) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 738667311682322444) (lf 811091) (lf 811091))) (node (node (lf 2214846491) (lf 117657073090646) (lf 2214846491) (lf 2214846491)) (node (lf 32439015923739) (lf 981883680853590068) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769369) (lf 1053959967663194198) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244303) (lf 6494019607249497178132) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106507) (lf 3260741) (lf 7453250302382673575962) (lf 106507)) (node (lf 3288653833) (lf 126450682822680) (lf 3288653833) (lf 3288653833)) (node (lf 15503794371) (lf 1053944574500143162) (lf 15503794371) (lf 15503794371)) (node (lf 8634112179769926238370) (lf 5903651732698609958920) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7674638256168252833928) (lf 3309935) (lf 7010591500505180471332) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 9371756723147742019612) (lf 4228243495) (lf 4228243495)) (node (lf 13758980237) (lf 1035945568885194816) (lf 13758980237) (lf 13758980237)) (node (lf 1679533) (lf 8781587002582412951560) (lf 1679533) (lf 1679533))) (node (node (lf 31338296188949) (lf 1026919677798285323) (lf 909820590197129258) (lf 31338296188949)) (node (lf 93694038668630720082395158) (lf 954857684640202796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1531272257522516036) (lf 9372026963314640552008) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986667575) (lf 855760901994168332) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579355) (lf 136347495694347) (lf 14966579355) (lf 14966579355)) (node (lf 35738356211759) (lf 954862083492184116) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909840411) (lf 9150639022727563657306) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 999880488116797460) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 7453223278585886048278) (lf 1335429)) (node (lf 2886000675) (lf 85768349646872) (lf 2886000675) (lf 2886000675)) (node (lf 9371806279240076607646) (lf 7896044233139708969014) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 52232909938767) (lf 9371981942711529554020) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 7526974222789667537028) (lf 3391829) (lf 7674593220167616217120) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 116554675683352) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745161) (lf 9150566947541339553850) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857387704486) (lf 7674584199774221926408) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 46732801187861) (lf 98965375057944) (lf 8781559996377811468324) (lf 46732801187861)) (node (lf 7583834161) (lf 1144000075715313692) (lf 7583834161) (lf 7583834161)) (node (lf 1827023) (lf 1117018059967332416) (lf 1827023) (lf 1827023)) (node (lf 140203907735759) (lf 5682272791614206427148) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120409073885339) (lf 117657073008704) (lf 855785091249979448) (lf 120409073885339)) (node (lf 1515577) (lf 9150539918246993887276) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 9150621000632472748108) (lf 119311441748119) (lf 119311441748119)) (node (lf 991345) (lf 6125012668180596998164) (lf 991345) (lf 991345)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 7453313350578433622038) (lf 4630618117)) (node (lf 99517413499043) (lf 1080958476085461016) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235375299) (lf 900819987475267638) (lf 15235375299) (lf 15235375299)) (node (lf 1004422578034032798) (lf 7453115184498247565320) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1302667) (lf 3440987) (lf 8191291205416773091360) (lf 1302667)) (node (lf 1417261) (lf 125351037239320) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 109957605818432) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047258185) (lf 7453250292487068925960) (lf 7047258185) (lf 7047258185))) (node (node (lf 1237015) (lf 85771235622940) (lf 7010591501604692099110) (lf 1237015)) (node (lf 12148170915) (lf 1053928081825988636) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595533) (lf 9371864833728054919240) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211025) (lf 6125039685380314759180) (lf 7584211025) (lf 7584211025))) (node (node (lf 1279038238836817932) (lf 1026932871938015243) (lf 8191327254005001420868) (lf 1279038238836817932)) (node (lf 66524279119897) (lf 9372026947921477763116) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287348761) (lf 1117009263874277460) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 720657311219318804) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3162431) (lf 6051252716781923729434) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 1144014369366392856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 1080963973644025910) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 8191020976244990836744) (lf 6913040483) (lf 6913040483))) (node (node (lf 5436088337) (lf 3539301) (lf 7231889378995314442276) (lf 5436088337)) (node (lf 11879686309) (lf 774704902110019612) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 963886874261880896) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 855758702970912776) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117659959279767) (lf 94567328907308) (lf 936839988938145830) (lf 117659959279767)) (node (lf 101167217918116) (lf 9150395803058917769260) (lf 101167217918116) (lf 101167217918116)) (node (lf 14430150867) (lf 1053952271081799752) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 747674510937079820) (lf 1859795) (lf 1859795))) (node (node (lf 2080595991) (lf 119856096346202) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 1080962874132135988) (lf 105015911276715) (lf 105015911276715)) (node (lf 103972048137830297584074776) (lf 9150611998930776129622) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178773) (lf 792714905257377812) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155211) (lf 3162443) (lf 7674728324857902694426) (lf 1155211)) (node (lf 7046750217) (lf 139646432968728) (lf 7046750217) (lf 7046750217)) (node (lf 15503909059) (lf 900822186498523194) (lf 15503909059) (lf 15503909059)) (node (lf 1603338648727339044) (lf 6051252706886319079432) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1812127763) (lf 3391859) (lf 8191183121224739258404) (lf 1812127763)) (node (lf 11879702695) (lf 9371765730346996776988) (lf 11879702695) (lf 11879702695)) (node (lf 13758931085) (lf 1144031961552699456) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574827) (lf 5534689831825006821388) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 31338296188937) (lf 1080963975456096310) (lf 7969822198936891752496) (lf 31338296188937)) (node (lf 93696104730989123407757334) (lf 1026915279751872556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 963882476886474828) (lf 119311307530437) (lf 119311307530437)) (node (lf 2040024) (lf 909804097522712588) (lf 2040024) (lf 2040024))) (node (node (lf 1318945) (lf 1053967664244621323) (lf 1318945) (lf 1318945)) (node (lf 96111964126363120197550110) (lf 9371900851529957670964) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558297154224209946) (lf 1080989262411497568) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244315) (lf 8191048005539336503318) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p37609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22164338884a6871f1c3fdc90f0ff54d0607d816302914cfe3d3820ea67b07b4065533b805a11c299ccdef0f3a340299bc221049920a641482a6a3c7020c8f15335808e01ba036c01f00d94cce0758218a66307c410c532f81ca0862996c1ed04311f6629080ca816b1f6405a532b808647f2910c04724414ca607a9308a64f03d4992c51501954c8e00f806aa5474a8c0474af995f20fe458052f5894e01ba93fc159003a47f23f6c04324fd1f9647a87e48faf016405a80590fae24243f692f502914c863a18534a63f108c104531d91fe238a98dc0f5263122064888880a633020c17e80ca89b3021426c53178b4a056a98ac325019518b63c5862ca62702f410c5293816a4a4c0a544dd810a1372988c2ff01954c3e2488532a61b4ae4107530b817a032419353098a26032a983c0bd065d4c16042851101ea032a981c033011d4c064488534a5ff1ea468647dd8fba02d297ec78b08094bee02c816b02954be605c80c5064d4bde36684caa5eb0da413151f38ca247ca942c7c111291f4e3e980b492274a1405a48ff922623fc3ae52f3885e1202978c0590072125c03352ef8ca214e2942c7d910c723d44315281816a4a0410747ad803202d494287ac905f233c41752ed8192153a975c1fb0b46056a43ac90910e94ba60819274a5474a8c05a47d58faa02d2943c3d5016a4a1c0c751f3816a14e48f987d2a5cf039c193529184424a42972c05104420922935c10324d54b8e02c80cf0116019c970c7c10f950a861ea82a0a5bf1e846b252dd8ab2185c2fe52cb80f60a825ddcbbb0f3a2e0260bd2cb182d21564898854a5b74a5440a52d9808a47f296bc89b10ce1f4296ac82f119e1f3a969c0e705ba0c9a955c35d07a12fee03f80e705ba4aaa596c0f104311ece3d9889a95e301240384a4b965a292c5fd811b15e12cb69698119023a2cb2969caa3023e2892968c2ff04c5208e42288fb10454b3e05c9298a59b0bfc93652cb8f36303245ec91311794b263ce87a91c211f6e3ed80b4913f244c44f52c7866e0d42962c33707b54b0e0769298a5830cdc1a747e18fc224443df52bf8a2e032a950c0e3254149d60fc9274a57b03ac10852b1866e4ac2414c0b5250a20a2413c90f104d4aee25580729037242440d52b9902a1f0648487c0a56f01142568070a56b05ac10452b380b602d49498150a5630d3c92583da90a7245442952af81e60862956c1ef04311f2648887c8a557013404e52a9922220a2953c1d7036a4a9605a808d25471f4c48787c6a54301fc021809ca53f010c02281d08f6702d43d987dca53b1f5c05a529b81d649da94cc04500d54a5e94980b4907b20f405a529592121fb2949c7ed12121f5a41ec7d9242e05223d8c7b110791fa648787e8a4e302d493887bca5230c2c1c38262900323d4400528f894611b2946c1f508354a2e183841aa513077c0a447fd92221ff2932c0b924c94a1e3fe928592221f52941c81104154a069388810835702040d5527f81c601aa40ec10302b11fbe3f788f5103949f63f4890f0f7949ee409927992221f8293bc04700d5094e0418252926f06d449b520d810a483240fc7b1103d49d61c4815884a70c1c15c424b8496007c1295273896601c20d7c081021606ba938c90f0fa5107e05c80bb083d49be185926d8442098a935c1f902b149a6185926784420992932c0bb0835498e024806ea4c300840168248a3db01248f6525f810206ba20cc51f0c8d105e20c80c5082d4976063841aa4b71c643c8485188b6161a3dcc7b910a1492e9258852a4b317943c15257845608b43b252558bd21dfa0ddc18d037521064898840a4a70cec1b05251a42200ba927c04d049949362af85e5025e1622425c9151095492e48a883ea493155c2bc5247828a0dea480c9010eb922ee40488a1921a22823fbc8bb122a201a3dbc7b70fed1eee3dd88bb0bf5216e46188d310b5491644e9243922a22ea920c0f1064d1ed645685fb0f6a22fa91fc5fd247b1d7445f890d120148ee2ca9239913a22a648a88a8a46f0fa41f58349056d48d69188764a4672024421c90d108548c6014802b0ced48be1188309056d48b63bb85bf245705142cb47ab860e0ad22aec305056d15462ab855d08960064438890f0f55151e2a380bd0aa148a62aa8576a44f089411183eca44b0fa41f6808304460c1c15b521f8a3e487a911c5ad0b4e0452910c0ed00d547c621b91f0a43f1684900521d810a146421b84dca437147c0fd85ad0c7d217e487885ea43302f40638212a42f23d43f75215867a0d7a909c0c3005d484611282270ec9483e28c8480a41b146c26e520b8606482629180caa40f04242b852058ebe16ba901c515240307c431f51ff81d607b410951fd81d601aa8fdc0eb096601b2463c90f118d086e0818134842b086c05c8214a3f3031410b51f781da01ba8fac0f1065d47ce48788908e6b0c0c39a51f1810a146426a51eb810a10c48f546418a26128c21784828c7b1904063863ca3cf144c8f351ef8a2612ac24151ed81de12c403651eb89de144426a51e98a2612ac24051e78956153a8f2c247048200ba8f1c3090571478611482b4a3bf242c46bc91311ad477625f8600a3b7044c0d451d9a3b236f42db8dd8a3b316f42e48daaa3af158c2b2802ea3ab0ce41f983d8a3a7185c8e8c5590bf5473e12e83a90529) (ReplayFast.packedGroup 6 0x4d5e0209356a8c3020c18380caa8bf487437491f0a8bb15d42ed47e1892a15d43f08066a8b704441f0925f0c62105aa2cc0fb01fe3c023f0c7e10245515e27e80a10de21532a2ac11124bd4a4e02d9292a8a7015401754518cde1d92a27c2e9043a0b04151406d819202f40368264a89b1694a25c1f302160582a24c5a1288f147c24354358a3250d294bc1d9252e053aa22c3c70f05510e170833181ce0282194c33101760ca204dc09b03a5510632f867ea87f15542d9857891c3238446a543d8ace183209ec105034d04de09e801d026d116e22d858ea8770f1c1cb5439860e1072a1bc5610b0d50d621b8482a86719f4a18c8d911d511ce0f592ae88d311a40108472a85f03a4050542d866a50ae424834ea85315842c45427867a0fb2a12c89f11ae19f43ab8576a84715842c65421848a0d92a0fc4630b19507622e941b8abe162aa0cc55f0b11505e19d8362a82b23a44195413a4964b1aa08c6ff0da5503e0cf860ca81b04b42c6540b8cd619a401753158ac2182a191c3232629502639080ca93db04bc1b249a7934e27b2a03c11f037d501641d82cca8070abc1f35401911623024d3c7a9134d4ffe19b83dca7fb088c15b53f980fa01dc9fc53fb80fa01ec9fa53f98a5a13aa9fbc20503794fd633086d4a7e7155c30053f180fa14343e953ef80fe039406553ed803a09229f5c42f094a120298ed31d0d2541f6027809e880b0f54202504786ba01441274fff9ffe077c8234fff9ffe3ff40f3907c9fff07940f081e91ffd411e0f181e1208d4fa606d80cf01b23dba9f3c51f03d6169c302863e9dc33b8476382fb1da54f963f487c6a7c706e404553e185da108c3ed886507fd3b8617782ed1dc14f7e021809ea7bb159c30553db83e6042c0d353d98c0a476a9bec08b26fa082a9ebc111067a069a9eac1f302b14f4e0f2837302914f4608281eb0386069a9e7c24b049a0cfc1b053cd885e16b49b853cb81aa00fc273808ea79312d4039534d8e9a153a33ac67526994f1e0158107021212249e2c6970ec94f0e33b8764a783031410c4385870a4efe21d84390ec94a1e03d82f3250d20a603d82f307aa20a29dec51309054eee1398eeea5c70b8497153b991ce4ede45f85faa76b1c7c3c753b386760d7a9d8c4ad00dd4ebe28f8488a75b141c3e953ab804605629d4c1f901954e9e019849109ce4e9603393a3a5c202329d0c1fb02b14e7e392878ea73b1e34322539b83f20862941c7e925054e660fc8301071210529cbc41b271610729cac65f0d054e4e0f78b2ca7230bd494e538f819215229c6c1fd08294e2e1a183eca7130c040fe9326a70f07f490453858bc6157c428535583f24d529c1c68f09054e060ad802b09014dfe105808d26fb1f24409537b886611ba9bcc38f0ec948261879208a6ef1f8c3e55375a572082a9b9c5a126e3147c240536f8ff6064221ac7c10fc64a5421a8066a6db0cdc1ec536b89ce02329b4c51309014d9e32b820aa6cb13ec9b1c5130a914d86217846aa6bf00b4236535da42209329add2b102414b6e326859304164b6c0a553018fa64c029acc02904a14d5e2ba8122a68310bc244530f8b221a3c2445303a422094297dc7af107d4bde20a830f0f1d4bbe2898488a5c713f405052a7912214ca951c78d061e10723dcc7b90eb9245607484fb014110d609185b5029510ce21a84330ec924460f187d2921f212c41f490d81e61522484c16b2511241e03b92a28ab7034495345518ab61542150c07b0541241606d930e9203141c97748fb80fa4bda316c50f0c5923e603b92e291ef07649a048f583b24bea479c0772605019e02c8066831f01e40c7408f80ee023a151c07b0545064603c8190832b01e40ca408b80ee022a263c07d098d064e03c819284bf017412f415180b605420a5c05b0295053602d814c829f016c0a7414980b60522262c07d0989132603e84c8811b01dc046409180ee0242153c07b054d132e03e84ca854b01ec15248e7921a2402456c90d1159236648688d88033242400c48d39212239a45ac90911691f8e48487e28fa7243c3e9487f921e23ca437c90f10fd21b6437886c90bb21bc42e484990de212241dc86f107520964378824901f21bc40747f990de1fe2461c8d3118522be46988ae914b234c452488d91a6223243ec8d310f92036469880c91db23ec47648e591f62392445c8fb1115236e47d88da8f5f24543d748e9922a23a2470c91511c1219e43388f891a3219c46848b990ce22e244dc867113521e64338878919f233c47b48cd91ea233245bc8f5116d205e47a881690e72444439475d920e1d72481c9050eb923f6481875c8f5f23f43ae40198f5e0062944c0ff00b64a229a7c1d7269d48be041922e8abb020c2ae47ab81061eaa8f3c0ef23cd135604284d4814b01fc05240a180fe028226bc08509ad136e04284da857b020c15e42b581060ad215bc083056d0ae604182b8a3c3020c8f042bb81060aea04fc07f013d027603f809c814701fc05151db8102476a0d4c0810351069e04081a6835b02040d6520f886e483a8fbc04723ed47ee02491faa6ab0c3c95f53538302082a9a8c1ed10394d3e03c80fd0366063a9a6c673005d4d2e422883791f620da9a4c1ed02b149fe2f3877e922707b493f461f8c42187c4898404a68f190c32293458ace1842432c8cf10c9)) (q (ReplayFast.packedGroup 6 0x51ae089946aa413038c904558f8936195c29c53df81c64f7aac6c2230499562e2b0860cab1307dc09e55878eca10ccac2c671005d560e217936895df10ac27084c48abb08a42ae4ae795de2b7411d8ae695df08dc11c8aeeab030c9c378832e8e5f1cbc67185b71a2d1cbe2d985bd19d91cb639680c90e5d55fe169804f013955f62dc85bf0b8a36faabdc07300e202f40108480aaf3071404f55778aae15daab4c03b2ad155d62fa863ea94f181c0d452cb83b20374949482fa59620bca534f5d80ee01f47ae4f39837206cc79c557389de47acab8d42908d555be0dc80d1011955b6091956b8fc61ffa9a1c041268555a60dc937ea6ef00ec0689376aacf1d7c2c65565858e023aab1c62711a21fca3d9c7b30a6d475614f91d4aac3229c4248356aabf537c342555d8e461e42aadceed09ca3902aacc5910c89553eaa78eb88ab701e42ad537783724dda94bc37305ee4a5aa51c1df294539de11d92c09c6738c47248e2f036a391a718ce311c6606dc73b4e31837206cc7185377811a4ddc09155578dde1b9426b47ad8072019c22688730f7d050e32f867c8283050c0a087acaaab4bec1a74ecd84da09c4766542ba85651027c8c87308953e260b68e449cd7058c735417b82f605fc0b581751f2105ee0bd8fb102e23e220bdc16502f64022aa9c25f0fde0542aa8ce7102c6396aaa7c26d1da155360cf81ccaa9705ac0ba8f94aa9309e474a55479d0209e4741554584fe0a4484c554385a20c9aaa0c11d258e211c45294ceaa7f3f7c728827f1f9954f6a6392c6aa77434413f8e9eaa7309dc13890e8aa6f09c477a553580d654ce00f8262aa630d0c1f4552f83e64c5a9a1c0d503c606dc2fb936b26865482a89c0432a2549ce0249272aa5b0084013802d23ae162a441c50509c213142258875110554ae9098482aa5314842415527a15209dc8505313818e4c4aa92c4f52a4710c426a552181fa06dc0c8546b8c0a497a401d25704c5063e1ea82c31006063c002801328d5200e4018801105e1f3415080070115547e2fb8194a5fb07a417d92fca8d70ba4a35551d887e1d92a8dc60723e15466178825eaa2f043c2d58160aa2b07940a8551381c601ba435c579114221aaa88c51d0db610fc26b550f91da2302a86c8e9107d2fe60ad839c96571e843cf87a31a292a865fc8aa1144204745954aa18232047c5504bf994922bbc08d8bf8aa17099401280ca945f28bc0448a10a47f0ce40c6923e8fef1fdc0de55098e321e3aa83c55f0ec94bbe97784b6aa0b011403848518bd221421a9c4470afa228c45388db10921a0c3ac8352aa07111ca80c6610cf953fe2b394350c1553f622286bb0cf953ee0f79460a9f3073c0e6804b014153de44688dca8671984a1986cea9eb0d040948364a9e7198446a88e90d9d53c637e86630d9d115622a8461005d53be02780a4a9db44b48a186cd229953ae330867f285750ac46f436d86da432aa74c89d1152165aa73c11b299d41361f887909e5308e43424f258bce1e0a4fec0850102183a4f3c9e71e52138479249e789c6139482649df93fa277c30d89e693fb185c31089fca9cb009413154e38892538648194bf914a15da7d1cfb11f4606d478654b7a97e211a78fcf41296e0f5478f54df91b62112a6ec33506a1536e38788cf0fb553667d481b51e0944be754828b225d3c7e03f80811e3e52da7b5c2c505823daaa6bcf51058643aaa6ac2391f43198433f4f4181063e847a081b5036e3eb27a0cfa100fe020c78481b31e81534e25f86cea9a31ae433f53ab8cc20a7c36849718b9649224a1c5e50efd24a604280812755247e4a18971123e047c4944971823604644b84943923624e408e8942a48f1ddc92354cf8aaa16e42bc52398eee05142dc811b0b2e48e42bc54cd8cc20a7c25f86d4a997155c2e5811d0af253261a894c79092229aa62c07f0102073a9d5c5610c213c7e79783731f0e3fec0dc8f1ea0c302fc9d54f2f80fe02048308f9f03723cbaa61c8ed10b1530646d867ca0f308e4a205063853e063483c4fa180fe020c0408f3120c606e47d054b780fe020479acf351e8b52dc7d981b71e89215642a884c9e6b3cd483354bf914a15e2a5ec7a1129152ee3d089a4a68b02140409344a5c300cc03392e111e5243e1a8890f06f552e64d787a913f126263d489889e6b3e940dc8f34a96f06cc0da8f0e9e8f06dc7a354b5860a08a413254b3a5e252c693e8148a95f0bfc93354ad809e02823a9c7530eae1652a55c22f04621d92a54c76504620fb2a53c07b05d21f6aa52c0f50a99528e07f9292a94350f426e549f80fa142c3e9549d8522520c8a5549b81a603747195499871e0562a4bc5ab08721222a4ac173029d18ae324862aa927039c16980a0a92303c4a47c1ef01955236078948b83e2032aa44c521090d521e17e82d104460ad2a42c02b28a2475c09a5483a9063b4413d913ca9070a3c13a828d1d71520635d86b51ad91aa635486af0d4635a2a3fc567281d51f63308682a8f701549bd547989c613847885477914223aaa3acf1702e63bfa3aac5210f1d0dfe07980e51e290dde1bb875506fd51ce2d0843b0f1e1a5c24154718066138c046546f8bee1312a35c2c328d520c64338830a8db014409c546b81164b5496554698d3a09aaa33c8010f9a0232a32c1df01fe063aa31c3010829) (q (ReplayFast.packedGroup 6 0x278c32785fe837b01e403b807b129a02940de804d0ca2439216dc2cb12a601e403e807700f60efc49682db0ca63df47b28f371016230c4b2896b10b2262c4c883e31eea1e243c98a0c918701dc03d807d1eca256437a82d914023d4c9fd88ef111a13b433d8f7e90170b6c329880a910f24c415b480b80ee01f437886ed12a6202c1258f5290171bb437888868ca70b6c4a982cb077e256426f8955118625944b5880b10b2262c4c88653129a265c4b0921c8ca701e403b81bd037e047c08b89cf137614444f886530cb63e0a4ddc4d909ae1584218858c932f14644b9c4d909ae00b421e940f0575230e46182db00ee01ec4a982cb12aa1bb412588871e99230e4a9895909be230c288897292c7007c010895d856e032426b48c392a60b2c4aa88c312630c2417e87509187256426f82b7005a1d1e28c84d685b7254c16583bf0e8e258c46180e901ca039c49682db00fa01dc03d86ed126245d48b990a30ca225744e089e8926302ec2ae82b70446265a461c92d05b6256426f807900fa52b405180a1009624c44b2896b10b223044c589911186278c30093f30aa616344e7493192b21bb426f80a1009a01f403d8931110e43824dcc653041524c626f80a1009a010c00f855d056e0bf4443807d21da3a7413b90ce9187067c30742db92b201f403b807b0dea1bc417182db140243849fd88ef111a13b433d91768e8f254c16583bf125a256426f807900f624c405e80e909b2135c0168021086210f430688c3106a02944b081c70b1a26e44a9895909be029437682510e8d24c64ac84df00f201ec4aa94ad0146028400f8021009a24c426d84d70192144415b89610e8e26e64b2899112d60cdc42c83dc92c3067c306876307d91d1e4ac807900f61bb43a3888720da439487181c5211a19444f484491391221e11d823712c11d1e03c807d00ee01ec2769075110e223c0cf88531076262c3a34955925a230e4ac86f113e201f403b86f10dea28049fd88ef111a13ac32788c2925b256403e807700f628144aa86ed13fe08f416688331072490c44684ed0882112422289cd13721cfc4dd85870abe158449649bb8bd21e8450349a99262028405280bd0da613624c5c07900f64ffa498c0210096508c26d4835817602f415b802d09ad0efe165895312b201e403e807700f618544c58a0512aa1bb44ff823d059a20d441988391086490c44685ff09da27842208449088a27344dc85610b0e16342f48931022e0efc503498b92a60b2c30a89591186258c376898b1352092c03e807b00ee3d944ac84df21c226eca21917700860a2c75f49bb80f601f487080771eca256430a88c309be45a44df80e3137526fe03b807b00fa3d94050804313770a0c75f49a99316254c16589590c2a230c03e80770aba26a405d82b70446265c0738f7f1eba09cc7a9499780fa01dc4dd80e3132d26a64a9895905961854461855d1316258c37689a91386092c4df49c380f201dc03e8f3703ee147c98c49bf80ee01f44ddcf531eba09b47b649ab8a460c2406549a98aba256426f80a1003e010c02682b705fa265e03e899713523a7413b90ec935309b41388ec8932f433c89a82831d61262e4a9895909be146c4b9c43709ad25ae03b807b106e08dc16649678a3e16849f5496393e21ea44d548c380f201f403b86f50de228049fd88ef111a230c27685ff0882112422289e3139e26ec2b085870bd227c43d08a0a92ab28143788962925b01f44ec91d313c10b2e4a982cb0f4a1cfa3a3c07700f6262c4aa8741847a0b3239fc95900fa01dc03d89ef0dd61b9c4ae89e9047a0b3441a88331072210c921888d09da1104222844913921cfc2c3858d0e82045c4fb892d077f0efc1ab473f80f201f42a985610c022772369c19f2b150b2e4ac82cb00fa01ec39f93fb0da65044a7886d50df6269c32e874712e61e443c786f512ce23c63c0877f0d3e0c2c1c3851f0b424fac936868c8e8f25ac37a8a028e7f2564477888d27f20b2c39f88ef111a4fe447588d913d219844bb474193d226dc22485e913911cfe37a895c859701f403b807b0e7e1b4c47888ef107622343a382ca8e7f01dc03d873f0e820b2a39fc07d00ee20e4446873f09d525664ac86ed0de6270c3d3899692b325644df86ef140225ce3d289e892b301dc03d89731352256437786e9140a25944e0d3fb047a50144784959935201dc03d89c312b21b9411e89c1059a50549fd49a98de21bdc4e1497392e6534437586f7135227024b9c07b00ee08f4166883311d24fec3d38972a9a32564374896313534fec33088eb11b225da4b3c79f12cd25ee1a1839492f30474a674977847653424b9c9a90dd2265a4a9c95312e51d1e3a384ea92a7254c3d2897a92df178c2c349538dca25e4376897727f623bc446807d00ee1bbc4b784ed0de2254c03d88f1107656a433d82ccab531bc44a986ed12ee1b944bc93fb11d62364a6a50798d4e41e2ad3c2ff04d10a5e3538239052e5104ad2c8d71041568e014801d049d56861c18266ab3f0884133559d8ec60e62acdd27d00cd566619e83e8ab2f03a405155198a4607f43c68642a0d7087ca8c4f478c6250f279cc44928f91b0679c8f4720d51aae35b86ab0d823872acac0ed065d564e1f682d1244956466e384491b3d1ad635086b70d6a35ba354cd6b0d52359a20cc5a70831) (ReplayFast.packedGroup 6 0x23b479c95bf09d9203e407921ca5ff4bfc6f74d398892111c69c55df823a15e2aebc18b05360fb2aa2c449284950ae072809c94a3046c528480f8dde223c4074da3847a1a8c19a83a72855203e4079076937f03b44df4c1792c225cc5ddc51d0f1d2d363d187a116f9203e40786ef111f1e4c9da878f09ae544421e860d07c21d92444c29b27e9203e37786f10972575c4448b4d0dde305c4478bbb101e368a5ddc6ed1c4a1e6c6fe488f8de22eea444c6f10dde575c7648889111e577c11e84491e72237446f88a5109255148f0879b1ecd5326a64857cabbf1bb4872488fabbe223aaf0c5550f5d577e3cd879d2bbb1bbc669488f8dde223aaedc11f2aca51f2a9cd53911b92226444879b0f3a57663788b7c91131bc45c386f11111575e4ae8960abab2114ae9c8db20f1574668d87a91bf9573e1d98a42ab9b0cd41a755cba9be0d5aae4c5ed0efd571e07891f9064d56de63095b7176956b604a95acab8b1e6c61955c3a54619faae0d4c912f156fe16293f4ab7b080452355bb87460d3aadcc33507420d3aadbc335074208f41a754f789da53dc341480f8892022440755b391da56caadacbdb0f523022ad9c6fb0d9d56c61cf8780ab5f0134052551d81da0c9aa03c43d2a39223e66e87a91b3122263d48bb6901f047c2768889111e2284407857b280e154c0c5860c92c703d4193495d92ba258c16595ae969b2d343cd8b3e9b47364c3cd8da2ab5f067cad6c13903a156ae2a9857892bb00a4015895cab53013404f55a1aa3e563e3d087a3162555fea6f8354aadf1b3cab4c6fb0f1d559646e88df10922294aa2c3550eb615eaa9cc8a50af954be1a18764aa4f4f547b6c7a11ed9547e5a187a91639535e66d87a91b2d53462b781a50c19527611d9440a937102c3c95491889248a2a40c34328a11d1e21b8746a8ef34348e98cfe93631ea43cd89b0a8d708141008abea8d32364a3e4f5d9eba2c52a2dc0c70839515e1028a24a81b1194a065415820a04ca1eec85b07b9504679b8f7ca80b50143d387a31c271ea47095405a80a1e843cf8d14a80b34bc3d28d16a7f34fe49ffc7a10f461e5c68c53f9a7f21e743d48e16a7f334cc3cd8d16a7c716c43bf53d59a561ea470753a7a74e4f1e3d087a317b14e9e60887a917c14e6e077806ea6fb00ac9b5c02102714d4e010824e8a87150c06553018ad200ba971c75b069d4b6e2058794a547229446e52878b9217346af524b83e6042c0d45245a3a64914a1f523981e6153a917d4770af1482607a832ea3c3047c08e8a2a941b172c5065177a40e1d928bac02f069645ce2b58764a14719848519502a2d3155c9f992450aed44d608f811d1425447e2078792a20f038498050ed8446014401750e5a1ca1e743d48e02a1cb34843cd8d0ea19f4ffc92592c0a14750c436a5077a0ee42363ce87a91b8141de67190758f3633ba7b5d0750f4e1ea47b55075a0ea1e6c3cc8d14a0eb34c43d28d18a0e333fc3cd8cf29d933b24609879d17b141b683687a70f52303a836cbd90f4a2f7a7c1d2c91f06344a706d06d0f521e9c706506d9a261e946944c0d97ba1ea46064f838f3634b27c0c23b1f953dfe0f580ca9efb36fc3d18ce29eeb358c3d18cbe9edb1e8c6894f6b9c2a1e7468a4f67823a047c50f4f5d840629d27a6d5610af93cde3d487a119d93b263d4879b17c53afe1148305057935463d287a917bd04ee082813a95df171c2e485b31aa128362e385b31509282e2de8a9c940f07ac109418f85da063a502c05f2939280e068937c9403077496d49ff83c24a1a414c1e1105127de06d958e93e30344ab449ef81d601ca441c42b110527a6aa2952693c73daca6b49e181ae4d4a315c5070c5527760fe945a880b0bcc20249d98a424f1a4e7c76107d1273603f9208939303c49cd49c3807a55924e0c27b2a7126fe17f9534932f078ca8f499181d2515a4c5c6a3290125ae06a936a92cb0c04a4849598aaa48e24aac1f10c89254e01d93e2929b03549d342a185e60a82480c0df120123ee28688fa8c5b07a431648f9806623e2115c22b2b4124c62828aee925b07dca5348f781ce55fa479c03b2add23be0f6815a9187042ca97488d81b2526a42cc30d28d1202e0fe92a28f13042c9ea478781d24b8a39fc05b11ed1b6606788f28ca70cf41f344eb83ee51aa1dfc1f727b10b6e36e922e859b0c148f042cb906a258c05041bd92a601e403e807700f60b2c16d86e50dd61b9c4b28a01047a0b3441988531316264427581bd1eca3cdc36b83e31f02194c7ba41bd89d60b6c37282cb0dce28044a9895900ee01f403d86eb12ca08f4166883310a6262c4c892430d96137c03c83bf20ee43840de804d0c2a02942ff819f13c50efe27582db0dca0b2c3738a0112a601dc03e807b0dd6259411e82cd1066214c4c5899100f21b5c15983bf223e41c41f191070ca71e1c3c88a0c89d70b6c37282cb0dce28044a9895900ee01f403d86eb12ca08f41668839111a13ac41992430d9601e436c86531e621cfc30a86070bfe278a39fc07700f63d9c327873e8ca70b6c36c86e505961b9c500895300ee01f403d86eb12ca08f4166883310a6262c4c892430d9601e40de86150bfe278c303906d244e0efe0268250837b01f403b895900f625941668839111a13ac419885313162644406924309be01e439f81bd12c2)))) (q (q (ReplayFast.packedGroup 6 0x5a7602781d0ad37185c9165673897e47742ff87572add586e0cf880b2ce60d0cb0d952ead3359ccb019225003e00b4235868cad2f1574b3dc38707cd50e61f6943907d159c600f80292ce11186230868cab830474ae0562f8ec6586e2b79603003e59c222ad65b033e59cc40587652c5e503c1a5961f08aa4cbca36868c85b70d0c205960512c2526c3c8961b05b659ea9cbd61f039e53e403f80bb017a48dc9cb82cb268d5a5620e9236ad27159cb1756918a36135a4aec19f12ba183aab7c6152add5a3eb07968d8f421e8c6804971823a25c2b45c2232ca95a26332868c9117155c25f85c7088614a42bb84e91116228ab43c5570bf95a160e681d101ca0282b41cf371b7d5a062ab91dcacff007c016846aacfb102c1a1949b0f221c7c16d863f2cf716a43b25679997a110c66856778cca1d92b3ac63128fd573eb3a9668978317242e685d1150d0eb65e083ad2b9d2f061e18bc0aceb172c2e78d629a9737042e98d4aace71d843359602ace304e4b31566f9bda155c6df566d8af636fab34cac7151e171c553561f817e587a577c51b0c890e9e1d39648950b00a42b8962e8b8317045778a85154e55f46d645c18b8259b4b3445c19b5236fc2e08d42acdb16dc2e68d4cacd702040129602ac870ef41dcc3b92c8559a66b185b51bb5597e0ad839a9017597c405566592ea59625f2c52d0a5e2f92405d6650dda202c836566789b22eee28d8bbaaccb0cf4097858d2c960d942b1856523c9598e99783e92cc307bc0e6480b9016597e23384592bd21dfcb1585852c5e592cb2c43eb87d20fac041964e974729042df8ba2acbb020404183ea950b175c2de85d31509596e05b80bf04325312b2cd64f005e595e0cd9602aca758640cd96192c0a065c0ad5651817a18fab27c349069600bab25c08100fe0742405c80b0ac2067c30886f30e8d58f691b83eb01760b2c82ac219039d202e376880b2c4a5012405c80b0a3e59425fcc0c9017a0caa405d62d17f2202c376963d0b0e163409386f32bd2179492a815d20a90ee61dc83a1076e2972b21c3a3187558f6b168bf910161bb42b2855f0de60574af4925520ab151c3d487a51a1230e46638cfb14f633640a286170a524152558cab1097e2a52af4c6ed28094cbe0e6932f03a153c618f8c3a97f30d0c205961907ce065ca7882b70cd652aca4d95fd17f153c6205834307ce5814064830925b658f431f85a30b0d202eb1686ed2bd2158449486d3033e18d4318858d0c22586408b84b90de6135c016843f2c060cccb258351108a20fc70688ed1096590cb23940507e2202cb2788f10f4e53c4688564b8746296c1db8c32ac9331841d08d16abd358b437695e92c92161c2c6812725d65814b29964aacab0bf415b56538746591ab25d5e92c92161c2c681172c5a049c97596050de61bb470694052c8e179492a833506a220fc425964b2ca61e42b25c54707e207f4b27863f0a36592ab29c5232ca3480431f94c52c9b07dcb0f5649abd258b4376834d0ac615942af8bf90de658f426d81fd0c7e058428a8e0d280a591c92a9648abd358b4376964d0b0e1634b1a8117024e1bccb2383a31c1a5014b2387930f1e179492a833507e205742a38351107e212cb2795e92c95593e6ec924715895936b1686ed069a158c2b2855f29363834a0286f324aa136c0ae85472c8e5926b258d1507425922b25c7a714e634046698cbf19e612fc295814520a159262b2855f02ba36546f58dd9158a12fc0a283c9207d591e62f87a7186559161e48782ac7b157cb1e5643a46e0facb20c3090f2158fe3b4876b18a558161a1840b2c0a0e72b1ec76307d258ee0fb96398c7e148c3c85637819218fa5fcc5650ec6102cb0c83e703ee15745fc563586864b6c205963387ce0b6c3b25631824649ec105562f869219ac3b2562d8dda3daab15c57f0efd58a611b834eac4f062c8ee56258abe17942c343a7874e0ee461956238d3e58862908480ac3f03140fe9236ac3b4844124561b86860f9c1f4855d032e066c5fc56198686102c1f45617853625861a1840b07cd25764b086f312b9585642088aaac2722fc456922cac2322b445f488f80960272407c88f0dde203c26c93b51f05223e377888f101e3e0a4d4d4df2881203e90e880f0e8d21460a28f20901f203c4d4856110a21dfc2f2920eab6f56dc68b560f9bda58363d48d0aac1700ac0108132ac1319c43b256078c4218646ed56058aba0f9ab01c3ed07d20c1c15b5601868630f2afec3432a0d26a64d486ef09b24ed49fc54f7908623641aa95fd0d05477e8ef877c93531bb44d454d18f522d0a6d1c237176d26a6377880f0da6368ca8f880f0ac21b4ca6896010cc21bc46d193a70972581466d8d17170a022411e94f7088226a42c6821514fa04cc1019602ac0b203c2b086d329a2580433086f11b464e9c25c87a9176a365c11e808929ee11044d4858d042a2b1c09982012c0757e479e56019b465792affcd5d2a123592ae5d5cb28f9368e37893a70f4656fc9fc87a12a12526c5be8d111b4630caafec441022e1632afdc117285157e62b095f780aa57d6028858cabe736dc83c8b98abe31e8caf7c7a91b7d555619a9554abdb52fca8055eb888e540ca5fd4bf11b957a628e84d8abcf56c41a755e59c021ea468f55e38f4616dc67955bf8f421e8c68744ed9116) (q (ReplayFast.packedGroup 6 0x318c6ee92fb18255ca65d28b912e522e62b92d72519c55cae08b818b2ce15ca65d08a392e4f16e4444572599e65a542dc8a72ae4736242228d54ae43317c6f58c0f1bb24bee11e83350ab21ddc97d95b8ae3f19846198d0119e634545ec8cbf0ab21ddc11e83350d6e1ebc46a8fa0ae3b17a4b22571b8d4e1afcb7095feae3315cc6808cd322d24954b505701986633cc68a8a730d720c74b7d5639ac721e4ab6dc777066a4beab4acd011112334aa3fc0810a7a5b6a9a3c33d025e598a9a2d6bd067a3502317d47f0ace067ca54834b06860cf431796750c664d1c9a29695017659c4b8c97010e8d5c6610c8c16ac4b0cd43bb88e69e53157c2f296250b12014c217846c90fb1afc032887d1e515c5ea25815d00525c561a59602a47b48f48e9535980a24d62b89c3c70f015c460978360ae1f045c11a8364ad6f014499b5477ad6e222261ec33d19ba33fc6968a7f2e1a12fc2ac8617025e51dc1b088bf078e22b49168c3cadab5b5465e570d99ba34346968a7f19de172c444570b8bca5894a0c84412e13045cae5522facd659c41f694a9022e0a6c2a9922f15dd5c062af9625025a5c04a54570788821a0ab82c6190c362aaab38c1cd265e03140f7923695df198436842cb95de1d8c2b082caa95352a4b014aef833e503c308961f15dd0b2e0cf83ed244a59c416592152c3e0f1ca1c57039076237a267c4cf2c9d58be2b0962eae03115cb2756ffab72537c7d056fd847a53aaad2d5a505315bee0a29038852f097414b56f98b8e5bde2e58a68adeb34746638d092de7111c2ab96f18d7e57b2b77c0eb03a55b26b648ce0addb21043fa445b8bd204bc22d56eb8472051480b56e98f2256b62918792899b1334b35960307da0fa400f8029060e52ac20780cb0ac256b2266c635099a183ab38d6712c055b9e00f802902714b762ac861725ba5846b088596adcb150c3c796e38a3618fab6dd6db0f1e5b8628f863e8a871474a0384dc8a7b14f42a156dfa7e65b76a8786ceadb7140404a87d8adb300b42b856d7881a1e441848652ada715cc19e927f2d7954062bd92a32a015a7e19a83a529955a1eb4f9686ad9f1a94a2056cb847a5732a12ccd51982222c68d4d39996e29ac5ba8c2b0b8e111c545c11d074a5b2a43dc33d19ca5b4c68144a19a722a2c6628a7919ae5b3c2948065284a21ec25056d58a52111453896c50baa1a0c03286bf10fb237443e84a0ada704bcb68c19f2cc55b3e35f8cc49517171c2e58a8aabaf575cb3956a18cc20cf416d96cd025e49341b29663046a5a840c586532ce649bc46a8683088211142c6875f0ac61a9cb118cc2ad9b1afc65c51698cc20cf409783652cc608d40c5867f2ce62352444c4bf089255dc8b488a3031623b444483ecac5b04bc2c7836500aa10cc23655eb8b8e57aa9b5c19f2c5e58b4a0786112c0618d431b834b09ae4dac99756cb847a3d32792c3c91e495b266168a6d19be584e2ac9612ad8f346c67c84492d3e4b72b62c23916f55af6b0183ed00525af22aec33d033e5664b0183ed0462157416586350f1a1a7cb5f56c39856333cb09c6172c264b72b60ccd5199e198433f92dd24862352b5fd3bf09115af60168571295559ce92188e92ce55aee224957725461a12b5cc4492bd95a861f182230f220c2415b562d803e00a4b50445588aa58b2b51ccd30f3a366222ac4552bd15a6e1e7836092bb535c405c7a319a511564ae84551016338cb4cc7a70dda36f222ac4551a8125ce67987a71bb111564b9845512ba1bcc40586ed067a383454290552076110c25f877f2d3216c40c5916892e70b6c3c0897307915a0653987a71589305e0e681cf009604e24b9c80b08aa49fc4b98c16a0ab36543d38cd2982f0cf4b53966b277e5962542cd010f4e37aa4b9c02d1509115616d880b033e3d1c4b98455182d40ee65f87a71ac1305e2f6964488ab25cc405962f08a925ce3798c170c6e0b6c4ae86ed2c8e38340cf8f47067a56641f6815f06521e342ae88f120761e9c6ec8bb3158a381c0a2831b04ba409a4aec80b20aa41dc4b986f320aa2574b4095e8ad2704747a656818f521e6c7648f8325fe337425f888b199649fc8389245023a29fab3cc3c90f01586e5358c2b066a532aa74cc3117ae29c4b3c833529930474a645397979e222c5e8505592e657a46a0c78105b60f224b9d62d0f521e9440589730dda33aa4b9d5e910161bcc19e89731a82062c3d487a505b61bb46948cd914f6342461c888b2d02155c66388bf24fe22b4b4d8cfa9a831ea43d296030dda00b4a028d2919b23424675888b150a49fc6634973867a5a9c3d487a50de6202c0cf89730dda5a14b0c8f47022e305c61c8ceb19f629ec30a8777028a533c2d9855529d12a7654e8d410b7e2a0a2dac5b51a9a16e4543503b865234545be8c3314e633cc688831d028a1bf481d4973867a067c1f696030596587c9cb82192d2620d605e86448597183c4b982cb106a031c82a495d833e202c4ae961f2c3650e43b1834b0c22146cb5156b78b9616cc5374c17833e305c30756b58baa3522b59c0c70a9123c633288f0ad631bec30a878ead5f15a48f256ad821e0572b55c5690ec95aa692185fc8b6b16d42e78aac953b16ec2ea8a9cad4f04ac1238364ad4b456c9398eb8ad47135c01096a182725a12b4fc8bf114255dab17c19f2c5d) (ReplayFast.packedGroup 6 0x16c45428bdd16f6240c6bf8d4d12e637425bdd255268e065c0cf8ba516f62e425eec33d2c5e49549a38197033e315c6228b7bae3645a2542d347033e2a5c5438ab912e71afc8b449038eee19840a289030ab229c4542861523ba12fc3c795b31181240e6aa831b2e3620ce0329039244239d20a0c45b067a59ac03084a102824b245d88dbb1b26375c56182db27c611242aa8c5d0aee0eac3bb81450472228c44e901d11b6212cb0a868307e21d641bd414188b61e7419e80610942240c0a08ac91bba41dc2dc96568283128419e806112065ca40a0845b2cd60b6cb6b96672c2a5af4b8b83f1031620cc9f189730aae222454b8d7f188a2a163bb814514e21854a8482691b221a9c12e902e94e358442fe49739ba23624260c55508921302419cd7b153e36c46d48c4b097e59cc11c83a90636051446a883310d240fc1678427203e40cca3e84e706ba488419380f52a9639c2481c0610ab913362238d348283116c3d3833d00c21284706905502822b144b98dbd2e4e2a1222dc33d00c212846898cd308b618bc9268d0119c6130e9f1888888b71284539806119a6344c19e8cf308b64d1cb17818b033e30cc6808777028a15648ee9719117e3464456862127c6165a22dc4a100c2344c19e855d2e49018625086ef1ed6383416d964700c241b426187a7176608f4adc877f108a236ca3e845b1286179c6de84472075116e377806120da128426187a7176608f44f98f6b05b6591c706866112e65c8422d84cd1b79130e37784a11ed60b6c0308e0d16fa3454481967512865bfc54285570985240e377806120da12845be823d134a3dac16d96471c1a33cc22d8ce3099a5c74b8f44c394e63c94b968cbe88b70cd433085550eee1d7442495e680c31bbc2508f6b05b6591c03087a717662b14261924d08b625ccb8b903b028a0ca418d86bf2071130e25086ef00c2050454287a7158a38346de8557098649fc81d887d888e173cb7844cf91be20948e744c3894201843d386ef1b7a05045428557158a2ecc7b596d7067a38344b993450b72065cb7295c928fe1104260c2390aee095e951947c828312843d38ac517660cf47b582db2c8e067c317922512e65c5c194814504720c6c80b40618dde3dac16d84a116fa0184671924d2e2e0ca4b80406189421bbc2678a8514e634544d189a116fa0cf497d8f6b05b6591c70686610aae5cb418e8329197e08e435c83af2da619fc0c5819711aa237c0ac9243104a180414a82990986130412b825900c2018c0a09038899f12845398d1516fa0cf47b582db2c8e067c317922519e65c5c18e83292dd5128622a879b0f52128426786f910fa0b2c6868cdd1f062e1c25f890317c608f45388a8ba4b20e7cb854a718f361ea45c38be3047a3434838863d0c2e203c125911a920734349268c3c89d3500427448af8eee156491e488b8a2a18fa43ec2db2cf2128422a84cf24aa1ea419e962d0b62222c5c08cd714f23314294844510f9222e3d484cf0942115492a9347033e222c19e812f06ca08d40c5924d0ae622bcb509168915f5a1cb60488b9a0e1984b2644cf89421ea43d286ef1ed638344d682db0cc230e4445894320da33ec19a8777099a342430b8559120622bc9168a7a899b067c2b084cd0c225034267488ba68e493453d818b033e33ecb098d088f771eec46a44a1894257acab4922f0f521e6c4458d0d17c629fcb86969f2c01222e25095eb2ad21ea416d888b186e29e45ee969f1a0d222e16d84a12bd655a491787a915163c94b7c8a71272e34e44458a692d3e30a2538cc3114e22f5c1d294e8951755a491795eb09420b6c545965b2c2a1ea43c0839f16f651dc1f0934496f7586c5e84a8b8f5233446188cf116f629c45eb84490b662a2a250d5eb2ad248bc3d4879b08aa0cf4b8682db297e56ec93f84a0ab771ea4330927f2df259342ab88892b765a1e35f8cb6ac9b5b5466854bfad7a062ca5f8cd719f2341c2d996c6a97f4f8ca5f855711125b0c53554bf99a233c4b6284490aaa52fc79c55eba45e0b2c9b5922f0ab956ee3d495eb2d7232da2aec55d059555a691787a920ee33a46668b7705b630b4ab48bd3047a0cd4b268ce12b7612fc422883f11b6490ca3e91d3088a337c93f8cb8ac9b55a483b922f26d555a683b82db0f5248bc6668ce908aa0cf4ab48ce12cce12fcb26927f197211a4b668445236d5936b64818b2d7955a691790770abb18bc2ae522f8f521e943778f6b19d60b6c61c922f1a1255a4836969f14f555a63d287a90dde33ac9178e0d08aa29ec2e5956924fe5bd2ab4c7a50f521bbc6758a7b0b963dacb6b833d245e3424706845519f64d1430b818b032e5bd4b4396e5088251fa917c7a50dde1ea47b582db1872383433089ad033e18bc67d8a7b2ce216cc3bb8555022e533c44e88a90f5e48b419986152ad248ba487c3f1022e0514487562f878e5c42b0ad6392c9a1e4aa07c4551a1e30241d083350aaa1ddc0cf89eb2c5e59c455f940f022e16e40a2861506a258542cb42cb8c5e0b2a80ec2db18ba2b0c19e8455033e18bc91296632952375cb8b812b0ada0514238901cadbf12fcb6f57319e4a3ca2b97c0b5119a189ab7fcce317ee312c11e96ff0d6e49fc6a1572d8d6e111c2e795eca76f58949db56579bde36644448dc0982737bc6098bb6a5f700a4b2b4c138cc2))) (q (ReplayFast.packedGroup 6 0x1e8c9d386611a0208f42ab887b2c3258144b081972cf921ee61983a70ed65552434c7a316f920be3a984ed077259d4274882e90674b5c299482f867a0184a9394050f4619843778d0112ba5a542ab84490ef6540433e811711aa0d94921962724491d4e27480611ef913b61dc967509d201846df8ded2cde13b40308e0f0cc227e43a98c11280a1e443c986fb0e42185491b818b0bfa22fc460884311da56dcb0b86d08ea756640c594050f221bbc37d96df12b913b627480611c1e36fc5da840b09da304411e95b7108a236c79c94050dde365a276c4e900c2383c3308dbf077259d46f68bb5280a1bbc4ae84bf08921d4c0c593f3117e230446c84ec8ea70cf4b378e0f07da489414d83650daa045c47588a12cd913a63d080610caa01841dc96750ea613a43d2960f0f522f846958d2f047a155c417864b0dde336c25f87bb1e7120be3778cdb08923ce4951957689d31e84274477190de1f1a3aed67d2c0919563d48b8489d30cf4b3a80612a4e50143d4960f0dde155c66d8889097e1124325865509d217ea266c2e9105d0ee603084cd0772549ca028f7d274e19843ae83a70ee21e8cb1f8b7d19e630cc11e85552aa91dc66ed85550e5d1d76b0c819f0ab91cbe63096db2b6d0ee626680610ea6549ca0287a10f524e9c3308cfd170a1cbc2aa823d0ee2157461d83350eee1d7442483b9069d1dc62aa819f0dde586466d8c3b08920cd43bb94e08ea7018479b455d88165864a4d8791032e1c7c31f44cd80c20cf4266855d2a4e5014377895d1efa1d4c3d18ded1bb622242dc8ac68ea7344c679872f2d2918be46b889f1f425c3c2bc455d899a0cf403094051e6e1e843d486ef1a1633f46958cdb0e5e2222266c33d00c2067c912961909870f3c90a44a18ee21ddc6ee43a1ad5220fa1bdc5550cc2538216dc4bf115d0b2e19a83a52b8105069518f3880c3115403090e505b6050468787a71bfe1bbc165837b249a5cc21bdc0610282115468787a71bfe1bbc6c78dfd059618bc6f284bf24fe356c8729667175a36dc234844306f63024125823722210dee030814108aa343c3d38dff059649fc6ad86ef1b1e36dc22184691bfa18bc6f284bf21ca599c5d696d7157e0c6c032918b2a3a3b8a165c0610282115468787a71bfe1bbc6c790e505b631644f58dd5094230241658de52c2a0fc42ac833508aa343c1d0877713d637f455f814506f6213442088bd06a25cac8ee42cb80c2115487282db028231642508c09066a343c1d082cb1baa1ddc3d38dff0dde27ac0cf85610da6184431b963d157e243cb3844a180c2050422a90e51a1e1e9c6ff82cb24aa356c6ea86ef1b1e0b6c62c8bad1bfa5b5c9a38abf2e2e067c0a2831b00ca3794b3384bf2066547473742cb80c2050422a8dd51a1e439416d8c591b6e0b2c60483a1066a570455f42cb88aa0184872814113d60b2cb0a840d07e2343c3d38dff0dde363c6fe8de5097e599c6ea8db70aaa0b6c62c8bad067a5af455f971727c6062c1d58145063659cc8198869113a0c9c07684270af205d473742cb80c2050422a8dd51b6e439416d8c59281e01840a084551a1e1e9c6ff86ef0ab9050622a806121ca0b6c3d287a91a3a1bbc0a084a10c5e5cc416544a188aa018487282db0f5230d40a08bdb066a1e9468e86ef19aa346c67a84a124aa33042dd84c31a0612fc30b91d3115e22fc456875289871ea403084550f4a347425086ef033e15843a38610894311543d4806102822f6c87282db186a33942508d032d3e29d2250c45500c21ea40a087a51a3a1bbc9b590e48283018422a87a50f52347437781410c5e4934165d27f1a065094672414180c211543d48a7521ca0b6c61a8cf50b7e1ddc0a281410ae64d1c43d818b25b9050622a806121ca0b6c3d48c3514ea33d40a287770b7e0cf43d28d1d0dde33942aa855d1a065af430b818b14e1018622a84a100c20504165862f099a3e0c99c8ec924fe08ec54596a31ed63e0c83b84690aae112425f947d11aa490c2fd8615101e112425f824b22210b2e0a080610942115426186f9099a0b2c7c196a3267218f476484bf101e495412589030f3a368c4198d64920733cc68c823b0c42446a43ed4df28f920ce35f911c8987050403084a1099a0b2c7c190772d464ce42ab84bf10660d0c26148338cc23b2499c88330f3a33cc6198621276d20ce6098d18899b05046a0445b889213320a0c06109420cf422d879d028218bc92688331c222b2483b965724fe173c6b2483382824934317845b00c2128422a82db10662ec46dd8d93158637a493f82391abe173c35f96ba90670cf493f846910662e945c88b99147225cc5c54833acce21f44198c5690fb21f454f8a97150e12fc35f95032146575c46a487d920621f24b9c5cf1111240e25f82390636240c6a184491e72444446a9225031659ca481c44500ca44448c592211dc521f66bd8d350aae21f2419cab92e4635541d58239063651f435f80652b49050622d833d094205049a3812f2c5e512c1b289031762375c5618c5d028a0c6c92a8d5f0d7e20ca481c33d028204bc1b2823500c2115437c9347033e062c22d879d0942240c6cc8ddd1bde2edc31e84bf0ab2180445f88d928fa41e422292552bfd240e19e8141025e018422a86f906ca58bc9a3944b032e067c0c5845b0f3a1284b6b92552c5a) (q (ReplayFast.packedGroup 6 0x13528b4c399072a07e40ad513ba20645ccb57455d8172157288ec30b04c90ef61de83c51485444628f8482a2070cec3b250f98ade067487c96910c2143e6305860d09ae067490950a383321832843c1270336598a838d1e520124152837cdcf0ec94156092836098330fd460c49c1885e402243dc9c110f540fe11b92c0a0770e64819c10f0ec94076092802ea02f0f3c1af5009867e0d040174dcf868a402248ac04f122927066e789c0a0130d1c0174f838a2a15227bed1891dbe09dc8aa4ecf9d9e44ec1488eb69d9f09e413f8ece9eeb3bec8ca827722c53cde18682649e4b3c9454185d71a853c962e885c9150d39c68bc91b107aa421a61ecc3d265d374e30d8dd29cdf0d9c1b2833b079d37beae796692d6a36fa609d4f506ca0cfc0174bf198262fc26e7c28304da3ab25d2c12f06cd2a8e5d28aa29b4f3b5c8c082772295352e2b583470ec917366d385cd1a9536c63b18394983f0fd41fc8c1e9b4f35e46e785c71c2d17362e685c91ac9299e1f98a66953b5c1455c8621155928365068a9c957b2af46d1c617156d270689889c11d89243e48783b5077629f26c7cd8f1b270ea41e08a5c9b1f30ec1d78a7c9b1331bc1fe8c2c9aef35dc2948da69a83520c149828f04fa3aaa69cc10702121d92686c34707292fae5f5913104fe3b1261ec1f1039930c619b83351845304e1da83bd1a2d2fc660883c317b120a610f882897d709e41488eac97bb2fc42948bea875b0ef41d64aa3954633b25d2cba50b6e2e942e88a6e976f0bf41954ba599be17145364b7b9b9a2b6c2dc8de0954733f42dc8a7c95174a1c6a285d915451ed6aaf834e8e431ddc2ac84bf0c421ed43904a4f913614d24f5ccbb18520514534495f833e18424aec7430f65243e5f083c1149d22f605d80b9083922be86d91030d9a43e2456c42f090921f633086ce90f73a5c864827721d121a63528e2c8e431884390475d866a5bf2397c40b24b51c862ac922a89d311242744353823a0d4a12bc2572aed1b4eb8182ce8bff2204449455d817a191a0cbc40f032e0fa2274c4471a791156206842d8e421e42080c40d2c820f9a030cabf0b8a375200cc01908aa040403095bf1c010ee6a8791dc853b16f414e42db8446493a080c7a102010a762eb8aae820313a400cc0612a4e04042ff834b06920ccc3b183b905b600642d885890b0e045c0968441085a0a744af8a39005e17642298b8a885b0ee42ff8763003216c42c4812d0b0e0b6c080833d0692291cb3285d908a62f9a00cc06100324fe21d3c87d069d006616d87a30e5e00641dc8661020217fc1a1833d066601841d3940516fa3404377823d12ba0d3c2ae84bf108a487446d83cd29fa46942f18f7480330b6c1dc81010bfe0d0cb3a963f0e5e006443442db80c24fe4080806105b637b42ff833d18222ed411e83b906860d243b184552c9256dca0288450dde236c6cb921d079a51f425f90f9088257d412842db80c204042ff833d18222ed41a18c61077259d46ed87770031040608080612a4d0a7611e957f28f904063d083b9020217fc1a183330ec60184397964313d60d3c42288db28fa11042c385e30f52501466486ef088a535a080c3b90cc217fc1a1833300c21cbc3d4940519fa2e1461d86ef0eee535c00c82db2c1d00662ff87630666198411e94f711d60d0c19e834b0692018422a83d30da6067c308961f097205849fa829d2c861984a7b88eb27f606c41a78845107e236c3d7947d085a11042c68587025a17c41e6825120de4064080805b28ca1ffc00c8039095a3a5a397c5ff067a243a2ffc0612a4e0ee4457875d115a0184330872f0f464fe4a028b7d1a021bbc11e895d097e15742af88bd29520e9c2ff455d8f4634042ae8cf30ab221ea397c661077222bc3ae88ad00c22ed411e8ded27f250143778d97097e1cbc2af88bd295259242ffc18b0bfd1cbe6f686611bb615742ac872e950b1d9444fc66f2b091dee0cf83e88ebb0184a9383b9113e01843ae93a70ef616c433087a3115a04bc1b294290b1208d42a9867f11aa490c912818b00c2501468086ef23ba25723aec6610772227c03093a7115a01840978365244a065c0cf8365046a0d841cf87a30eba30cc3b586bd23be19fa4b9c4570b19227e456806118224fe403083b9025e0d8444f83ce915b1e8445648bf9136206245ed5070abe59ac4b09605113e58d411885a3025a161c2199658915b0ee44b9855f117a17d403088ad2952065c3aed3f9280a1d744b048ad877225cc2af88bd00c222b49d396432a4e4fe4a0287a90cc21bbc5c294a929ae08f40c584bf0bff29c445f88eb0bfd29c646c884306ae0d3c08b87592e0e16324b9c8bd0bea01844b9855da7f21574a02497380c222b445e89732a4d27ae11e865492e7243c0308661280a1ea43778cfd1876535c19a82da921f01849d34903828a402245ec3b900c2583c457c19f0ac252a2456c3b90f420184a938061025e0d94912819f032e062c11a866127f250143d4960f0dde336c25f88ad0cfe235492188e90bff55bc2ff48ad8d4e1afc6928cc92a1211ecb70489fac0a594c2af94190b4658d2444d5810ea120beaf088d4877301841dc93f88ea71124a9c8f3889db15a4a2843b987721154adf83b909d3115403095e4877313b4274886909d220bc3a984ed077259d40309527280a) (ReplayFast.packedGroup 6 0x3af2b96d27f091158962ac84bf2c4a23ac36756478c22591c305572b8c621e3ab94c7a118655c0e16797030d055c9e07d81e702955c9611094e8ae475c6c6ed57218c0e4802b8fd3110d3d5c76604823916b52eb611d823717595c6e3d48cfc8eb31d641a757198f4629bab8bc4f301d214442a557118f9223cab87cd470f3e3522b86c4fb20f95c2e0f28e8cae0f036ca3f57058c724ed2b80c7a91c112af63d48c3a953b2a7455e8ac8adff0abc159824cadf30f941df9632adeb08ec1d1833529d55bc62d0920eadd70c2c40156e58826056ab6fcd39005d5b4e37d904c89831304b40535f803e4d7a9b9c04b0149130626096db158d1306b6f866f2a121dfc9b986f114721bbc54b877f0b625b7c3368ac32da62afc92a927f153e130455656dfa4b6542430a87192da62afcb6d8ac70efe1e0434f85b10b420e1c28f86ef155a296c54b87772dbe120492a8a9f089248eab6fc30b005a098ab6dc7a314e55b5619f835eada71bb4b4048f18f2223c43c753c1a78200ba9fdc52327f55b36391878ead9318ec3c9524f83ee493ab63c7230d3d5b1612e833906f15b0e27f86f52959553eb60954f1d495b06b60827704e243cab60d0d7050644f2b5ece6f07a15aee328820cad6b016406c82e90169411e1109046ac6303ec0ec9630a76f010c9db56b385aa0ca23ddc5570cc2112433e84bf0f7548ee914855524755aa61fe833907b13cceb548f33036e4192b57c105021218324b7c55f12dd5aa60dc8f32ad430c2c1314b7589ca0b0c5ba55ad8e5a56b4398550d86120af2874c77504ba5432140c513090d09d614090e904ea4604136914aa1d343a41428273226143a6874827921910a06140828f051209f4863428184ea09bc140913c90f7350443d4275a1e6435c13a91009f3f3e7c783569fa6d25a56010806e9f4f3c5c7d381b51f753e7e7cf81b51f553cce7a181b31e6538b6b4a8e2c982b08dc11c8c14ad2b1ac435e86c31c3538b67168e270d5a3872716c6a70d7238b2a72d4e501955a1e13b8f5eacfb00dc0335673a4ae0992b38c02708d959be019808aacdb03fc0a5566ba422411ab34c0ff03215996a5582b4acc7146c3039522acb305ac7cc56578bea06a2b29c2ed25013ff60ed8ffcab07128cac1564d8066019ab24c10f02c1590e00e964287b70ce41ed564783ee069a9cbc1fb02bd3e260bb8f889f1f3e3c9cb8e509f0f3e1c0b58e469f1307fc0bd8f891ca5590e015846cac83058c0b68f0c86d740641b59014a79321e43e84b3d81de4f2258bc047049e1bd41244a23967a288c1038b16ac7f03ac996536781be4d9ab1ec229060a098ab1ac103259e0562b17d26d008e58b605d806aac4f4cbc0f681cca3bf042c8ef561f808a04e26e1cdfb1b86172470e561b8a3210dc244561785163932b0ad615040e081450d561594de080c5884a2b9456346453f8203163d28ae5158b4504022b22515c207040a28aab09c4312d211c462878710ac23040c0ae5607861a09a2b02c1f902bd4cee02a933b04a12e46282853496eb2dd43d48b90ac03167425b55ff825e494aafac75f0c1a184421f9690abd7146c26a55e1abc228e42e48a34abcf2e7c5da85cb148157862eb85d117314fde336869e8c47188c05a480786724fdc1f9880710a60f6aaebc0551ce54f7631893dc90b7216c2fe55cf8bee41ca154c2b105520062addc6ef0dee0ca2990c0e1264156de92b8266a6d700d407e81b301ae06449b58066ab67079c2c98e8cab4b03bc992c1fd2649566e25193ccab0b03f40eb8190a74b125427293a4aaff19340ee89e08fc300d43f0556f8aea112a7c7c17502d63e3aa1fd4c7287d1cfe06b873f006a566aab4c6df09ad557e3788018aaab035c10492b900cd543e0b281631d1d23864708694a00b0804802550d86720fcc1bc54fd828a40baa7bc7650b020d92a74c69d1e6d10160f08404a907058ca4149cd83fa27324e1c0d31385254e0688952a97f040c4775485805a521221ac1690869528e1a483e6a52f017494b483d80b620f29f0c1db27c1520e0ec8e8ca8ff124401c8066a8ef01e4a515465808e4942a25c66f0901509610088baa81f1e3c1878792a81b0114037540991ae1a12a00c72b0f2148ce91992c68e3f1c7ca0448bb8aae046c2bc88bb03754fee181948ca7e702ec05e8732a7db05541cc53c19b9e45ca4c3c3d50bee261a9dbc0e301414e5e0ba81631cd14dae3fe87be94a70fd452953478a221522843d64f210d4d162b0856524bd421e843802ea5f702ec9e052dd83d6497a964c1d3039e0414a3652a380a604e26e9c34724bd243eb038dd31bd90fae017819b07d50ef648783c3077941c61239070878b0f1453f5287ab3207bca1c495783a6073c09289569cd70a7c1644ba397462ed2729c17b1d0a39ac7295259aa1a1b428b3c3d121d1437622c8f618ac616324abc081005d247648e806512ad278e4f191671ec20b1c86e4e73810a39ca927c1fd07d12d8e1fc83f516c549366e7922ea47b14543225237816e0304193522f8ace1d92916c29f07b148ae05c96b2a3bf07cc0ad496b807e25aa8eec33d06c1473e0fa925e9f2f00a49f64e73886200ba72ece731f7639740b58f96a34b09746dc51958296462e00787d29d1b03ec0a54e739d1a39cc0ba90109d1b058c0b28e8ca2f31b34151443d887a))))) (q (q (q (ReplayFast.packedGroup 6 0x504c9624bc18dde53e22e9cdef1e4a2f042ec85d3153d397e50c8a1f0b9228a272cc35f24a6395602881349ca72b1c3d48a7c9ca31e84b6d4c67ab7e579232ac655176930967998fa296d7319c69083f319612da65b48c3507fa31d25b4c3f907ea30925b2c59d0ec92d8e5b18b6516d60ff45c34b6396c62da41f98b7094cf169c92b4a5f935a299c53f49ad935a297a723cc3307fa31ca722c0d725692d5e05c806a95c75784af34add93362aa251aca3516ae2b8c08e8adc96af046408d8b56946b28d4507811f1459085e2ac82169c7751e47f54e399c723fb42728f149c73139c2708f129c631e84514414f82d6053a6d3c52129d21a7401684889acb564470e4d418042120a49dc07b127534fe02a84709927033c9704c5589c22e443668c51912622042634b9189c22e4260cc78b1a7d2bde06d849b0a724a140334a53a5ae14d2528c4df26c527ce27987468e271c4c9fb49e993be44048a582711dad277e4ef827f04e63a5a4efd0c905163ab24edc9db21ae0a4c74849db850e0a2475c49d787da07d41f349d393a6275c71d82791c6d275e13f82911eb1274e7b896871c85271e6a08beb1b4d26b65298a54933f27a4aa38e8e933747845288af6931f2cf44a4498d84e609fc7534989930a261e845827f1cfd261614582731d01260e1fa83f9184525f60799330923b54fc48e8e6104ee3f524bac111034d247648e82791c992526aa789491cae26b24b6c0ef2819255e1fc8c1892a3314464983f319dd252e64d8c5507e633fa4a4d54f050a0a2c1398eaa82f705ec7298f891c92059c7314947928e332c3d48d64928f1e743cd8cbe928b03b4931494181da01ca49fc66329a506ee10281ba927b04bcb2549398aae046c2bc4937853e021403f8083010202247b28f31097e06344c746c18d823e9a03ac07512671e8ca5d488d88ba25ba1ebc33729950d4600d8025049d01d603a94b8842f12fcb6e85fa80eb030c01380230036009403a972d2a5501d61a880b700ea006c05f80c3004e120410c807f004a02040e580230efe17944ab813880eb030c01383510902250c00d8023026a0d4405b806f017e085c060807f004a020403a8e4107ae5c4c0ac8263082a223419386f5129624e435f8e31128122363bf80c100ea390405f8415004a098c1eb801b06a202dc03782170186009c240808500fe02042ce85a10f26184c49c8ecf1c6225244a3861912a10f5e03a8e410036008c09a8351016e01bc05f82170186009c24089332e26030405f8415004a098c0118159003604d43bf85a112720f5a0c7c59d0efd01d63c0801b004604d448f893306a202dc03780bf042e030c01384810182021403f807501020f241b4818f065e1dfc71c85a50b3a1684a84861308363ffc1eb893701ae223477f8f131e323c3ca2c816b0a1624ee179883c926f02140408fb31f7a3e6c4c38fb6911b030405f841b016e085c0408a2b111a3e947c68f8707ea248a446cf4512790f5e042807f010239647238e491c5e391472f8e550a1603440da805b01fe27fa0c7c3c90036008c09a891f12660d4405b806f017e085c0618027090201fc012808107ae093c3bf85a50b3a1684b3b838107063ffc48e8e471c9239444468e55031e38ba48ec27f05223f321ebc01b016e01bc03f808305ca0f5c48e902b13b524ce05f80b7042e020c7a08fad123624fc103894887af020c03f82e50102391c724898d126e38ba1a8c47b218e0d443bf84a9010a01fc06193eb0a0212b43c08927018200941e382630efe006c05f80b7043201fc01389570046056c2f485b10186021404089330c8a183c1eb8ece9267006c05f80b7043201fc012802712ae0f1c06082631272249c20a8023026a020492d893312961bd44be8e3113e624fa49cc27f1275249e06080b72b010f5e4ef8a9d13a626144a289d72c2a22ec4e34351a4aa431c23d95b1124e02fc05b82190036008c09c807f0102072c48f835113120cdc4ba8939040a3d041eb8f9a927b06d449e492792da267c493899b2a82260a1a8c0bf016e086403f80810036008c09c81cb123e4d2c9c58351108e1ea4452892f139625e44eb538b8f5225d29a5c96d133e249cae0899a93e71e9c3d489f2a18f390471c9678a0570b141618fc49f3f42ac0b5903c9f0f017c7c3816502ea3fea7c6c92712da02fc05b8023003602040998211127e04647c3cf871f353d167c683d51e893e360418f411f5a3e7c7c64f4580fe3d147d98f931f3f05ac48d4f9d840204647d74f3fa9b23e72797cf3d20be06dc7d44ebd8402109a74ac0bf016e084249dc023003604d449d4b75818602fc49485e50c7d24ee05f80b7042201fc0408b75018202fc20a9061127e24f449d891b07e640ac0b28fd09caf09fc148828b218d393e81f934b1cd538e6041808127152dd67978f9f036606dc79f498d80fe020c71c898d1c6a0b0471d498d85860b1474a497d810a01fc0418e4f1cb239447178b751cad252e03f8081039625f44a58f1f1319276e03f80831e123c141608f0a937b3c1433d8f10935b55247484993836a082a4bfc0c3017e19120c7c1b5031d24ce05f802302b21ae435f89ad12fe24cc4c989bd07e649fc736814513b539060418081284d223605f807f1d7a38ec44680e1255e390275ec0d301aa034476592af1d0538e671c8e93058e) (ReplayFast.packedGroup 6 0x1b2c17b8f0f25160f8c78083d305d63c2c031802305ce5ccc9708e2f12ca3c0c86b8f15016602bc07c802b0ca217dc4cb87ff100a1f0444288d109961324313800928f216449f596211e2e122cb43528b9e0e018c17382f71e1e0bc478482f91e3a00ac01482bd0dba1054945834722e61c8caa357339e0e0be42908f1ca1af0be478e80630a2e435ab98c6dd0ec91cd628e86db29411896717849b0c924fdc7858f1b29f21894b3e8f0504fe52bc78346258a32141ca7c87bd0f8a231c44d85390a661ce439d84df1e3a47c439a85f50f0a1892b92c06302b5314628485251e2638e4b6d86cd085631428f9c1dd23e54c16284850d1e2a4c14789524d83ca016ca7c816b2e4a5cb43de87c10fd2053c0a48591001e49346d38f1cae5b53e4aa9d55300cd5c960f2805b29f2000c002803702923c1494a94af0d3a3c74926c50905f64a727c4c48b0cae3e2478c85071eca3c6a7c4c4370916195c2d894f90a4a3c6c25b87451eca14ec28484df1e3a54448f88f890c063c14023924d2a8e4f149089009162d4936023924d24222164b6ec2791e0d5b6ea7c85251e2638e42828532ad7b148403183031e664b8295fc303257d5a1e06b95e78302019a8bcc2f522f1564607780729f473c6c7d18437085e3c44ac88f150a0238e42478a80ab233e8c07796949f47147c4898f03222212042c885a10b5a3c5c77f95911e0e1a7478e8f1b00ea57848ca8fa31e2946562849194abc3018c17382ef2bc13e8e78d807500c603bc99a93111f4546560ec805b29f2195c39d8499232a14e2af0d2e11e15564678d827304f23c148fb8f0aaaa7127478d554f82de3c5aa9ac7a71201018e0318e639e0e398c7c3cf871c5d53e606d80df0a854bf67838f8784fe3c6a7a2c27f1e0d1f5ea5582bc8a873c0c4898e2e851300dc78240638172031403185432a6a018c2a187d71dfe02e41c58f0d00d6011c1448f0480c71f5c77f80b9018a018c717806b003e011c1318f0507160a2478647d79e8a1f5c717854300c7018c78e972510cd3d1605c80c504c6007c110806b10ce38ba432c1f70f251f5e3eb80b904c204fc78d92bb1e160a1493b8f048faf02e40628f868a873c6c71781d5017203147a2828b05260a4478c8f051e1a3c2c936838b070e0e0c1b48eff1e1e1f5c78181eb24823c04a2c832f05a24a243728f090fd61fc41ea87fd10ca265c0ca92fd1e2617d42a18f1c9e8b07ec0f88eff0fae3c0a433cf0505163c6a031cf1b10ce3c0c0f68eff28ea05c40318f0c90cf05fc0c08f0d1e2e018e062827f1e0e018c77f838b0b4a53e2031c16b1e0605c4786813f28ea016c03181ef1e1e0bec0f88f190a1e07ac780807903aa1f744338f1b03de3c3c17d81f11e321e2c28780b9018a3d1438787390e7a0cbc7854f45818e03143478265045659cc1168b651e891f5e71787d71e3a0a2cb928f048faf38bc3eb918b85223c2a3ebce2f01ae1f5c78081f71e32143caa781d5018a02fc02c828b05263c14786822124da52bc1b483830d361d940898fbd1e224bc4a59918b0f791f5e71787d70442554a3ebc0ff2a9e38bc3eb85090a1a3c547899553086e075406380c500ea38bc936836929663c4402a8641094639cc6e7869b22e612023ebc0ff00f2075406287d6aa9f38bc17a82fb05de3c247878f0b2a9e554e1458f04aa9f4b342049486aa931a74aa3c521091154fe0fc8160aa670bb417d8f0b1e3a03d428b9310aa5707948f052bb81da0bfc132806b1dfe3c6c0238049137a5a2495d891301da01cc2568f151e063c5c32b816f157d4aee07692baa9f3098c014815ca9b303c499e54d38a0a10ac26354bb8e763c6a144c2891e35244e0758913253601cc256877f2d79244e4898e6329763c6c03a80eb1e1a0a241478f051e16011ca5792cd266a0e5c23b8dce9227398c78d891325360e2c78282891e1947be255969523dd398e7838f1b1d02398c78554bb9e36534ca5d8f0ca9a70c2c1c3953323f952eea5d828f1e1552ee075830b2b01441e9df84829ae716844aa4305860a3c2403d82ff1e160c3478e805b05ce032406280e10a121d0c3ee87d510ce1ff4386870f0d9a1e143c58f131e32191c2fa86071e025164545c3d50329004600780112aa51c1e3a191068b9b3c7406480bb0a12143c2868f151e323c4c23d85a11e2e1734372854e8b9b168423d921d283218c43bf85cd0e0e2a2c6b98e0f0b8e372aa29c1d903b63bfc1c98f0ea0670434819542782221d94014830b0d3209928f9c50723e5504e78a80ef27ef38bc9cec2911e354e2e0fe939ca6971a6c3b2532381da3c2c78d8279051e0a147838f0d25223c1298dc6911e35465644a8891252a4652970c0ed01954b161b4838707263bfcb209288a56b0f4c0d881a6a3d3076c17687d2a3c301ec179929c9daf141428385091e263c6478e80852c364fec76b8f0aa1af0bac1788f0b26363c22863d3bf23d13ffe21b91e89fdb0a1c1388f0d07163c1a7e6c2931e353ef621994529f5b3c341c58efe9f4f07ec0ad4fa58a123c727d1cf051f370a147854f8d81da3c2c7c4c2851e353e1e99182649ecb03843a285389eb3122c907483185ea0a8c418870c9e8b1d8c34796be9e83129c9314f3380ea3c6a798c60724393c9646788989daf1a747838e8184f23c6a73fcf1b1cc709cc9108f049bdf)) (q (ReplayFast.packedGroup 6 0x1c3a008c01d0512004478a814d273638ba0a6c40100223c54015828909061204011806302a203d499492bf0b990046015828909061a3c240810f1dfe02cca7c80111e32168478b83711c5e4e740a6947509363c2c3f89217043e207c3e18f0700ce001c12f437192263e8c0b78f02802353e4015828909061a3c240856b0b22043c77f80b301f2079c28392b300f200447808f0702224d2a144c2891c5e0dc4783821f08034e74785421f8052018c0a882ff043d0dc67c3828985121fcc44d848b0046244c25584a7095a3c0c78a8f111e2e195cb6d8f891e160544b5e8fa48513043c77f84011e1e106405881d902a23c0c78589131c5e0dc4144414d821e3bfc07c85910b4251d40a6437186160dc220cc4011e1e043c77f80f9004605241ba8e2f02d63c0c78d8965231510060878eff01f20794a8a81490b220dd4717947502d612a47818f151e363b5c0a8918a86eb244c256954f1e0505460878eff00b602cc07c802b06ea0c0c17f830105fa3c747838f0f1e12079403d8151253a53e478a840109523c6c348906b103e12ac3f88e2f28ea4f4a200c4810906164434795150fde41aa1bac10f1dfe02cc07c802300c6032c99492e1019a03c478a8e2f1e0605ac0ec8149107a485c00187c32aa50dc60878eff0052079c0ec81df1e323c0c78093e702224d2c132421fa60a435c78e4151a52a206c0a8930f20d5043e10f810f1e160bfc7838e7f1f0d043e10f80c9021e043401580291d023c1c9a5848902aa099a144c2771e0d087e011821f05120bc678383711e35087e10f8f0f05123c1c085810d06ea0bc47408f0b1cfe38bc13d8f0d07da4e621bad4f908310bc60858f0105e2078c1ba42f18a32042c78080790166140c1448f0700ba02d440080f900523c4c17882bd07a6265c1ba42f19e26140c03c80b300ba1f7444286cb0dce0bc42fb83758a3e3c62178c5030056007426584c90856137c788846d094e3e1a10fc21f0a42087c087810d278a0bc21b8c06304f209fc78592e11c5d0bc62a18801043e14f40858f0103c20fc41448f07021e043407c802b005218b439a83711e261c44178920d1e1217d454543718056087c29e810b1e0202cc0f082891e0e0174086810f0c5a150c431880107e203e401486db05e21cdc784878507aa27fc2028765032a10041ba83710cba17e44738809084a070236dc05d0d961d9436e86da8e6b087c29e810b1e020a24783802b021a043c316854310020fc407c80291e321cd4789899707aa3c24b9882f08e6b3c04388860d09b91c4602e86cb0dbe1b6e4148f088c5b18b478c850b1e26551c39a87648c5b16b4aa34543843e14f40858f0103c20a24783805d00f2043c08680b30046018c05a8503019618b478c85430a0a3c4c2d693c52c35150e10f810b1e02078403c80b305123c1c02e853d016a008c0318503019618b478c8f15264e150a316c5071e2a03d42a1d4131e1514f60118063019a53e406585171e29087e0118063043e0334a7c80cb0833144c78a421f9e3a042c78081e105123c1c02e80790166087c20c80b5119a150c2c8810b1e020784015802300c616b42d28f191e2e1e2c316862b0bea17dc78a8f13277a14f48f8454382163c0403c80b303c20a24783805d08321f6c467881f0a863c6498d878b07e20a24783810d021602cc01480630e221b2c1788f0920d60da40af454380564eba20cc10d0216143c2868f191e26488cb0d421f9e3a042c78081e107e20a24783805d00f2043c08680b301f200ac00e80290eca19b433282f11e120fbc10f83d508320a8415382bf0d9a3c4c2a180b51002065412685f51e0a483411c8f190f2a1e2c6584543821a042c015802300c6140c287850909ae3c6478a853d24464da220cc079016603e441692a910021f540ca850d0bea487478942f187d20af2144c10d021e1d94014869b04c902ce20c82f105123c4c2a18f1d05f602cc7874543805600a442c869d0db60d1c94440b385ce0bc4014826300460b9c03182ef1e164ca478a82891e2614644b2841905ea3c2437095e105e202cc05780ad01f200ac1b4834707260e1c8b987651dfe05ec240856f0292122c8f887f32976137c527428988320bc40148543068e4a2c787839305124b1478e82f51e121bac3d552c580561a74aa3856b284e0452945c34708320bc401582fb05e63c74784869d0dba4a268b9954685130f4c2a1836905e202bc07c8393070e3bfc1448e2f12263c0cb2081490fd61ff494485210a3e3c7478c82f5132e3c241f18f00a5130b9c01180632646032a144c2e70046018c1448f152652144c785941301950a26057854305e20e4c77f836901f20e1c78681710292485c3e191dd00520a24a748f1c8513106400e802905ea1b9c78482af2e5a0944144454385e20b9c014826288330bc4173802904c60bc49458f1d05ea3c2475f82fb1e1e0f8c780802b00460074b2783d301f2018c1b48393070e102c77f81151e1a15bc20c921d1e323c4c4cb87ff252a4a2496281710a854a2e17882e70052435e34e826485f31a643b242f185ce00ac00e802300c63c1c17b82eb05e23c3c7858f092e664b84717928b2c9e0f8c17c959304e23c1217ccf0705e23c2417b8f0f251600ac011801d2e660be478e80290dba435c78c91752715435e78382f11e120be478e86df1e26) (q (ReplayFast.packedGroup 6 0x46008806f017a02ec05b82f100de01b4717828d1e0a096c0368e2f0a0e142478c8f1d0d3a14f2146c22100de02ec0368e2f04ca100403780bb00c64c1420c4289844201b471783871e1a0a341448f0a802301b471780110c5a3c1c143c259070e3c3414682871e163c14110828884b301b4717926f10cd00de19e8364802301b471792fd006e3c2c008821f80da38bc9668866806f00440368e2f050609dc01b8f0504423c1a01bc06f017601b4717827704c63c1a008cf0f00de01b471780110c5a3c1c10f807b00fa3c247898229006e3c44aeb8f0504b2096e78a80f504b50966008807b1e1208a403e8f132bae3c140368e2f04b2096e1418f0a84b301bc0368e2f01e20dc47814037843e003c0018369006e3bfc0f2806f019a01b471785431e1603d40788f151e0612440b594b100cd087e1b480371dfe079403780cd00da38bc02c87d3253a204494a8259043e100212cc0371dfe079403780cd00da38bc02c801100c63c541bf80f51e063c2c484842327c23c0495a8e44843f01bc0368e2f006e3bfc1b480f1249a3c0a01bc06f00da38bc2fc821f01e23c0c01b81810ab900de731825906d200dc42f806f043e03c4781806d1c5e0dd41c9838b28a63c3c786842104b60f4c1ff82fb08331a7478e425b80da38bc037821f01e23c0c12c83931e1e132478494871fda3c1212cc25908323c1a12cc06f043e03c478185f90b5a3c640ee80f51e2a141c2d28f170cae01b4717849b006e033402c825b0b3e11ec61f89b704b1167e62d89a704b309643e9425b80de087c0788f0301ea3c542fc85a51e2e16b478c80370b2203340368e2f00b21a3c3128f1304b609aa20cc06f0bf202ec2d58802806f087c2fc862d1e0e00dc78b859f24ae4b44037821f01ea3c540788f030bf200dc78b85a31e3219443168f07102203340368e2f07260e2c20c94531e1e3c34210820e806f01bc0368e2f043e18b478387bd01e23c0c07a8f15019a02dc008849b030200dca3f8f051e224b3411083911f7918b60368f868abb169478b421f80da087a2a1c06d27ed01be0368e2f1e360a44785806f1e350c36366883085270bf4aa1406f80ea01b4717801100c60c3413f828b052601bc7838f051e1a4c44966822125220e0c7de8f11092e3c447878f1d0a3e146428984791e321e542808e3918310c3603a8063051f0c0c3ec406f80da38bc13f828b1e0e52bc782406d9e3601b478e96bd1e16150c1478f1b00da3c74b5e8f0b00de02ec93396dc851f3c6c0368f1d2d7a3c2c34e96dc80df01b478e96bd1e16148478d807500c6032c18696dc80db3c6c03a8011051e1a3c3488f07296a3c242ae8f1529f2142439d806f1e0a011c1109267005e02ec214842f086e01b47888f1309163152037cf8d1e360a3c347855d1e2a1a4478394b51e1201d44898f0300c601b424584a7095a3c4478b865718a214649888f9a80db01bc0368d408abb03bc8f7428f9e360a3c05e85130a323c54789855d1e1618b423c91f724c63c4428094792d1226f42478d368c5b0a3c78d85131e2a1cec4898f030a3e3c643288e07051e144c78a855d12263c0c28f8f190ca2146437886ed0dde1b945d78dfb1b22381411c86611c725c0a2aec28f062202f40648f1b04f20a147838f050aba11e499a428f9e3601d4008862d1e1609e4142828f1e0e3c147868047044200bc21c843b162e1b6e1ac87648c5b3c6c03a806301da4c4473f8f068bf30044b9245cd808e01c22aecf0b04ca08842a1c2851e0914f6031851f08020bfc1ba950a89931324265cfcd1e1913269ce8f0b05fe1064a2980d706d2018c1c583051dfe3c54264893b28b2020499444c981ea018c2818f33262110660b5817f1f590dd6ad394af1e0a03c478180f51e2a0dc618282871e190c161b4838b070e3bfc9268f0e806f00dcb438f03050603c4785428985fe098c1c983871e1a3c6c95d82931c5d09ae0ee949e84bf03d495f41518a365c820a6c6df2a19043e3c6855c81670444089934a8023004478380b31f0d00460598e2f00220da401492d1080102ce059868f00220da40878eff0052244c78181d902a23c3c1b98f07029a098c23d84ab060a3c520a8c14d0166008c031847926463c6c065830106165b74785414d803a01c2059c02b029a120c0598f150956054210fd3f71e1502ce059815182a238ba059c02b029a122410f8f190b423c5c241848b0b22043c77f80b301f2008c48984a706ea3c0c78d8f1103b2195c8ca814b1e3a1fccb5e889b1e163e24b6d421f8056053424184890ad6043c30a81511c5e12b42d7415180220da478d8f450052099a0a6c01106d2043c77f80b301f2007401480c9017a140c28f85190a2609ac78c8f131e2a3c1c0f3807d29f20dcc787814d2526054403792ad1c5e05ac78141519dfe0dd47c3414d8a263c54a7c810f1dfe016c281851f1e32079c05985191e2601f43e987bd002200ac2c881450b26121478b84a5095a3c44a3f8e2e8023043c77f805b016603e401580110a06147c28c85130a423c647898f151e3a079c03e94f90fba4acc44d85910b263c5c0a68485091612947888f1b0e762e420a6c0110a3e3c640878eff0a06079c2898f1529f203e405985191e2601f4959805b0fba226c3ed88cf0a423c7405e801d0d1e11e40378e2f1e36127439d85390c36) (ReplayFast.packedGroup 6 0x1dfc2d8915b0f014a2610185cb117549369268bd92b7a2bb293dd13b10aa4352926d24d0406081c57552518f522f6a926c7a9148549260fb81aaa48f1ea465452238f4e36f2906c7a519d547e63d38c5ea3ef1e9c65351ef8f4e303a8cac7a91aa9462e3d48de4a2db1e9458d5163885e18e42414c8392ae320a5ffc01b2ce12cce32e88fe95bb03548b1499b93362b74599811917fd216e3b0875f02aa04521edc18d0aae216c1ed4b1f8d862c6a20cc4190616567257ccaf915ff2bfc58f83fd15f5458e2718505120d456e1cf953d249144ee1f983da95ff0fd41f98afea2530edc564511f9f7e39241488faea0273efca879012a1f31e6c53950e992ea48d40d350e7866e1892582c20704022c127a3c5670c623d1c9ed85aea15718c47a3879303ea263259fcfe12156058c81e42f785ee0bcc8964b199632344c59f820115852dae5628a7b040a289a50aca151616081c5904355a98e0d525b4cb6916d51d5638a972a8c7318e43aa50d9821a54fa86bc7610ec652ac75f950d0d3d0e363b0869f071a1e422cac5590c4216526fcc90f1bf1264e0eb89929cff19b473f4f0d8dd23c325d7c1d7175d262e081898a930b00e44c2414f83b2053a86ac3a921d1395e72b96c0a16f01ecb5a504b8a124c827cdc0291f35281613b8a04921b12a4486503b89c2534a74dc0f51d350b6e16b82da9ae7147c6b9406f81ea01ba7f6c66d2d8d3f36067964c9f7b05a4ad94fad836656124b6c5e3283920a60e48828896b12d44b6482d838620b20d7c1f3035d3e96074970c9f47009ca42443581f610d27cfc347207508a611494a29f37007487c4a05862228127c6c637223d3e261a296089f0f10bc7b0490d8a2624327b8d5631d193da6072907c9e8b128c9b14f3381ca55e2265c60709953c760289250932703444c94f1b83be59b278cc2c32cdd0c2618486df27f928060b78a009e2f12a49b14ebb83d21e2ca6d46a3825a049c44f4269861609a22dbc65f0d4616dc75d4f15885e4a3a789d50913d2496a58ccf130406081c58c4f13a8ae29e2788c6310e8e4c52787c3ab07e63bfa786c6f700313c2e31894fe9e130fc49234f078eea5b12782c63527693aee75d92289e074d0425b4f0184c208ca77fc339248d3b5e15683ec9dab1124a488ebba982228a75bc5612bf24d722bec11f0af93a8e7cf8ed49d37145c9a64e81872a0562319c633214539fe39186e3059b1bac1664a0d872a5b941cc45b5941a16d46a18a9f0b8636a20c2c1450309398e0cf96029c8b496c38c8781070e1a7a717c39707320c2cb394e27a13640a40b58eac9ba72dcc3d48b8a9b5b0cec89d4d91a4ae3cda69bc03f08964f240464ccb847a235c42087590cfd32c6146869e98a316cca48427b84e20a2c8ad426f84f609ba1b9d0c921ee0dcc80c4c2f8b46477a20dc30f03fa1e340e7841b033e546260cc1d904152ff60bc9366978305e49ab4baf82ea4daa597c5a3272d2bce08c811d161d1ed619b87b495173b942718ee294bf279c8254a5794be295c1d48a6894bf0f041d78c28949f00cc01e803f1d35282e9df848093ff007c014813493d30c2c9c649db817647e24dec02d2cfe1bcc23749b78256049444f49ad80a64dea4d3c35d28d9265e08f8f4c931b4bdc3c9498bac224ba4b648158930f0fcc1fe8cca930b125449dd57f25725a1a489c17926ce49ec9ab47e181fa1f82484c50b28dd239e0e7804b039921a6028804d03a1219e224950090c7042498043d98da2530c1ec483d820a06a2418cf4909ca42da416c10503d606a2414c0e5103f012c04f418582320e940c296ed29b91fc69df84848db71b6c3c046bb8ade15b48f246afa0121d92355cc1f185d09f64878e1684f727a413e89da80c7018c355827b0d761abc70d427b8d561fc4713426f93d2276c13d826f1d491fc633c86ab10d118b611d862d06ad1fbe01f80d1036a519c0c847d98de22f023d5c029003a0932369c6d30cfd1cde31e873583fa496a21fc43f09b51c463889165225609c477e4711931a3aec14590d88dbb1b7438889870e6a1944a9d4735a1aa09fc7514711930a0a2c1398eb70ca23aca36ec6dd212e44a432891228dbb1b743888271214219448b147119d1e194477d46ddaa6e457a2fcc12b0bf11ad638a87908d5340241b246918d1a1d841b24681889219f2232c4650b19118633284608c5b537c3404625847653aa2fcc243006d167e08d811d15d915762ae811b023a2bca2aecb2f02322ff22a1d57d0a8617442eb8da88a97144427984d88583021428d948a843f087c7b88f5705823da22a1d57d1bb655f42e58dac8a7b07ac95e442188422b1c55385b31569132e0fb96e289930d0c6e944218842578c54f44218b92282a20cc763072d1006062826487ff1bc437b854a87271f8c091437f83360fb416b81ca86eb0a7cb544371803a0494b424305826257e401b42f1848604c41b2428d8ec20e52144c50703d21f4a143c30f291d096e4d68a5f07f20ff45304259808a4ec210fc21f22da0b14879421f858e0b0c873406f86061d34196406d81be4eb2031c6a913161ad46ba401180de02f405d80b705e20964781801100de02dc0368e2f00c6096c78782ed2a663c2c78a821f060a132a12dc06d050e38ba12cc01100de01b471780f11e160bac1768f071e1e096414182891e09)))) (q (q (ReplayFast.packedGroup 6 0x4c3c21ec4bf0892155c3bf85b12aee228c44e88ed248621f4b5885fa80c7018c6b887a51abd050e25f84490f765ac4a1940639a76018c65c8d4700c74c846b48449087a018c0a1818b0aae1dfc2d89577113a490c2fe86150f1e1e4c39291cf0056120a031c43d00c6050e391866d0f1e1e440fe84eb28aa1d92031cd3d2e1e10f403181af031611a43c28a4d0892413c31584491aae35b42bb81428c5706bc224862b209d19f63d38cbe8c573204224818b0f0a19f46ac857791ba229446a92430aae55dc2fe857b0b26079c7de87f311a218ac2a391bc887b2e343af843d0aee1c8c73f869e8aef34ec9878b8d169e154c6b484491ad635b43bf85b11ade15da6b5cd6b2635420601496d8887b10f458f939e9ad711246b54b8da3e22e326a3c7a71a8d35be45188db235d32063cf8d6e971b46dc6408d3b0dd64c843718d69261e11246b58b8d1ada1dfc2d895772ba6228a6b5c77f0b6255dc45188db0cfa4c8a640d1b71a7a1b8c2348c811ad51b8e33687230dc532060318a4d2e1e11248b88ae1210232041ea91ab0f1a1b8c3399110990332043d08c7ea36f46dc36b8790a6471e9c6614d3b9a761e9c65b53219aae4c6e3d38cbca61f351c3d38cb89ad335a43d38cc0a36f0c1c37596649a7b34f43cf8d3a9ad7355c6acc79f1ab12b868e191b70bee4202526cd6b0f3e35a2274cd4909d235aa519cb73146629341008ae0a5bb0d2c19e8132a5af112465c440d881a1c9c3c852d58c6216ba94dd2dd03a549f60f581c30421115e22b8586a4130f8c0d542a1807a0b1410e808b25aa0a8280ec12b203940ce130869e9517040c0ad4373a066056a1b6ca8b1c790dae1b9836d06d6406a4bbc97706c9473613b902ea393424487f865121f546fe3728018859f022416751af8d4e050a8c9c989212e42f67478271214142ee4cf81b913a5421607f90678bea06424bbc7630b191d6646b88410eb225da82dd27d1e3541660ee820a9d6b04bc2c6876306c11a861418eb48cfb197c350867ca0770acc1f6501180a65a727c2c76507ca599270ecf851c3a1afc6b74f858d661a9c6b5497ba96a25ea7bfc72311e13cfe59796050f25044e08996849e5f104cb644bad975a5c72795cf2b1e7d3cb60408f7e9e573cbc0dc81b31e593c9641d8e6a9ce3129c5784d75a8322efe23786f308d52ef637396fe96a7342468a861719f52d3e5a78cc70f3e33225a7c7a30f4e35d209fc13f0b99132630384c8963f180c28d843c899313241f3925e962f1e846ff4aa3977e0c6c698413f827e08845a9835d162d1c3e95e8f250a120bbc3a1870e90631e042f7413f8442011c09f92088c8f1b3481d413fa022088458b83592522011c09f965d1e560fa22a1c831217504fe09f962e87230c6c18f8bbc827f011c1c8813f20224a4411084a7162e01ac05e80b9016e1fb41e3922115463e141ac929b00b6122ca74847b095a1a6c23b8b1f16f600bc8378e710396191c2b2879508421b042a1890f169d414e28284e30a664b5c0474b1f81023caa551c7a315452c068eb876495472a8c02386e70dd64cda551cf85202208842538b1706b24a4494d80472c5e488403587ed016e02e40e990510442149475f934b0ef21d7c2b791db171217bc5518b010d8253a43a88b1ea0a3475c2c6503787fa31e27c2c047244201ac077847b1f0a1a743a84f85808e01ac07780b72022088458b962f078e1fb4910929b072212b4a74869b08ee3cac35781cb23ae10848e38ff1217a47240b18b6a97135aac9e04543a35e42148e69193237e3e1403c82fb171110862a18420a02308840238b1706c20cec13180c108ee4022800d11d10c33cdc3c8440583c210141ea88610ffa064a227c5750082113a7ccc1b112592dee3b2856f8ade15b4017439196f658bc1c89067008e01ac05d926704422c5c1b0847b23b12deeb17822116f65c4c58b4b7b84422c5c023806b0176499c05b822116f63cae23b80b3005d2dee023806b0176499c34e8b7a9e4f413c82b8f2b20023e6482e934320a52dee023806b016e02ec933962f16a60e0c1ae87ed2536072c94880ef017a02e49108221095a1d4434d847708f600bc35790e323ae18fc3ca8f2715462dec2a18a9d063e40da793d01120b64164822878b1455297e4f38a5f1e4e139c8284b53ac5e011c03580bb24ce02dc110869b08ee2c5c6e78b5306c1397e2a18e5e8c8f1e4432353059a3a1af469752bd8a121d0c29c5209ac5a09928ecc103259e056a833c38b2c5d3ff6078832c9ff7482406492bc96f747645bd4e719ce2077c0ec81e520cd39c673881d703c2402a738cffd1ff52c063608e7116014c0628e9568a5fb0694871c56f022926ae04189aa922301e44884f558b263c6a584c1f507c225d257fc0b9018e153a57ccaf915fe2c226a9d0e31eaa0b0c877480f8c32185c6a9436f901e4c521b6c36f06d92e26273870696cf016c02e902e96a70114b6f4a4d971228cc5b38b53030a2b82513c55d144e047c52647078a121c1a815d02b002147268e4873d231d4bde3c893fb0f254b16b3b8264a57f01ec174929ca57b03d42a7482390460a62369c31b04721b4a340c4492a721a0295dc7610d3d4ad611d8e7713531a9c4d452b384761ae43da52338822500273bc3b51ced06ee08c83b7246606ea947c3b729954a2e1dd8a72a2b7) (q (ReplayFast.packedGroup 6 0x4c862a087509b87565c6e1530581124c12987c7a11c094c1608d8010a6071e5c3d08c62a5bf227c34f523fa1c650bc0e9522582063e9a79fc6891e7d475e3b487670f4633da89dd547275e1e3a65cc40b12c252d465c50e99a7204d2871c04d00a2074a855c665085e588a69dcb2b0dda34ea828c3890f2510b69ee95112e551046208842c9a8f11646a3501f82124a8a802c1052449400e06280b906553e363b0875f1c5e040c0ad80c503f23e327d1c6f524c1351e33284671a8d3e7e5b9858c9f1b19ac132828c9583288c100820515813cfe2bf87649e53119ca054e7fa3ca19a46d64dd3a46234e26e1d4ef276e12da6b8c6370f25352e9188d4a8d631ac46e14d6f805a008412646c7ab16146c6b546338ace18ca300c6bd0d8e18026b5c5612c8e04143084d5f8f422eb241ac0b91069357602781d29aab104c20885409a9f15843b24d3d88be34f425b4d47a3ae41ba69ec0450b1534ee3bc86bd18cd15062a085450195331620880ca880f101c20480ca99870e541cc8407275132f60108fa299730cec1ce8cb1a3be56625b9c13116e5320e217962099031914635c1f70c21310e34f851f2895310680e81d294d315845344c298a26282a5f4c7a326092f3e08281ac87430e849634b73825200ba591c301060632c258bd1df07392c2e0ce90e295131cac39480ca94d357e49814a5785da0a22519c79f162d2856081839893d73e7c8b445698ad22a124c3c1050269255e1388e749207058cb1845fda87a159c2fe43dd8f2e0f722fec5f30f1216ba1eec06325bd0e361c68c29071a261c635438d99060fcc4ab8c42860b0ce414f83dc857752ac15d40638bfa19f4031838d08aa0c14205949b24b61ad431589430686102cb1c85612a5e48c40ad9673073918ae1a181f707d10eee925839c8757526c20594451ade30bcacc43058bfa018c18296450bca17f403183bb0cfa0e343788eb7060a34d47c6964502be2a242d883aa860b018c33e838d0bfa0eec69a86f11252158422a833d060a3adc40186ef0eca0d9410a94f51e5258446e9889f0c56240c65f89eb14d22c2c11c82032005240e52b8d46877717f403189431ad60e342fe867d1646092cb2285b11e7e34d454483ab94660eec10a83c9075608e48488a15040a240a591cd6b071a17f433e8063067a35b469a887d0dca4894a5480370b021dfa4f3c9e7203d2a266208a891646356c5f481851a9d295e3d48d5d1a9a30fc543825d028a40121ddcc2926422c2a1c6c5fd00c6250c33e85fd14ae2dcc6b597131e0a18ac37283bb0e320e345054b8bac8641425b9c5fd00c619f452b862b1ad65c4c4a186e517160eee5b98c6b179e330c73f8cc514d20cdc35383bb29d52e2ea8487378e6e5b825b9cb8b1901295e2fe96790c5635ac33e806319721584782932721563adc0af8cbd2b6e295c6618c2913d62dcc12e82392029295e33e8cb91e0a42ac65e86ef14ad2e2e3d48b8b1aba2e346af4cbd8e323c4c95d8a0a94af19f40318cb9264e1b94855815f1e0a158465e8215261e43a430895f514ae26ec3b2835b264532f6097932f031644ea65cc0630c5619f465c8d55266a35c469e930f197a34ec6144d558bfa250c0314d3d99724cd46b8930f0f5235746aa8d3d187d35c60978d71247e58ec61e4d6187e6358299ad509247e496a993c6370f2607d4ac553238f52240a69dcd3d1a754c8665d8bcf197e0614534513b8f5244ea98dc63f131934ee69d8cc29a7b063493d8d3d0ab232ea987cd471615359e3d08a86877306342ac83b88c031ac46b343dd897e15640c683dd0c011fde3fb860087730ee4a66529b8c621e4a0c2c2030b7e06121d0c18d07412f0ead68790948b23544748aee87570ed45e183ab1489240e5438d4d187e0804481524f853e4fd291fc1fd2c6e105271fc1ed02bd0db61b6955b09c2139c71f51cfa53607423bdd1cf2d92497a0cbc3430816065c3bd9638a36f0cbc172513b98fe2a1c61f8d4d07560fcc89d88551dfd35c63c98d71131946bea348856a32b1c8c8f1517181ce0cba792d1df2c4d39fe11d8bce9ae307d4b304cb793fe0d9243ec1a9107a1eac01b406380c621f2369c0e70145116e04486d280c719f4377845b00c619f46608cbf2dee34d45858d71196e35ac5b982390dca1d4c6624d71823629a26b5c6f10cf934d6372955e88b719f4377867d0bfa018c3d48d5b1a6a116cae48d6b0de21b945908dd31abe022411c8d709ad759d43728d6a9cef4efc33b4d6b9ad634d26b8c31b0cc25c0a6b7c33d081650ea6b6c33d081e493c3c943b792f20edcab046738ce65aaa6b5cd5f087a35526b4c6a72d71018e33e85fd00c65724318950929fd358e38a878e9ac30a7c1ec4d59871258126abc5070a65351e3d48b209a7b197c19c877504ba1a9c91f96b1263934ee3d48d5c9993063493d406380c61bbc33e4cb998d632063d48c7e86ab575473b43078aae04741aa95de857b0af4a8683070f212d3e5a78fa08cfb19f4526ccc70f52358233ec7a50cf9018e0318a4c971b41e411c831b169f3c9446f4a4d996e1ea469a406380c621f665c87a91a85018e2fe80630c561b9443e9195197921f621e8cc50f52357a392c0e7039d18ae66087a91ab517f62fe8cc90f4232fa2fec7a90f46358a031cd3b00c64c822bbc5552bd9018e6b48b4f00c6) (ReplayFast.packedGroup 6 0x252e4a589831c8d31a663489d7040e2d0a7d9d603056e20f233ac6751a9d275e53e8c6916390ade06282b713ad38e63c4943903f20fa220ed3fd07cf0f9c4eb841c94bf38e41b6816514bd3a8e7f3904902c642ca56dcad11b8a37c46578b47284a347a0bfc17f15b52a368098a8d1cc12cfe76f90b302ea3f9a0bbcf7b08dd05b63ce8d1082cf2cfc0b3817702da3e4a0b3cfb302ce402a0d1c1a30c193a1e3c48b2f2b1539b65b4844712a1306e60d83fd07f231b260dcc1b07ea30aa6fcd3bf24265afa4fec9fd0ade18326f1d1cf014202e492f4d898f06108260fc0c928b5252e6558d1907e6318a355c94b0d560ff460f8c70900f06344034c1d9bc637e46e2495192a236241fa83f9183937e622184471b39378e22284471af9378653f87a9159131a610182011a2d05fe63481451bc105c6751817102fe05b47364171a01605c47434dcd8f1249ac1f44a77958229da514cad914522ad455d8a6515a22a6c1dc8a4087b731845a183db1bd91bfe37e86fe921f11246e6427d921e09f46fc86171bc5413e2e285d71afd361e30b8d868faf0b9437587d6a05b46448af826d22453bde9ce823f04864e624e0cef71381409654b87a115352a0672e8a809ddf17dc7775013a02605d4b2c4ea1a04a3a8424f849309323b92773cee71ce93fa685d891c9c773bd47758efb1cfa4d0c7774e319c6213022b4d1730ad200ba71cce391c763fa2812cea1204a12542468ef4a04b3bac24d91bc9f1b19947c6468d8d1a1a44335866920393a867509025091e124477c50259de2125c8e34f239ab20452546d50f1ce92a063608a288a5b2a34540852d150d09ee13d91149dcf415c248904e95332a64562852b152d2a66294852f1531060e0c1914702e640a20c1c18302e240b2766d015204a0b147914cb19ab232c2750d1c12372127477346a18d423b34750827721e11a8689c86a121a5359e02990e888df014c2374a8f9ace2a3aa3ac05124221d9478e866904994a060689280a8e743247ad82c5225951be8ed9592a8d7470477c84910502471a7bdc02b004204d214ec11706b60a727bcce41067a2dea7b1cf631ef21b347bd546985a25a2aa33c2c51c6d3a4e74e8ea70d9a3a4aa2cd4f31f41515e06b820e9def014c02a83669d833bdc77686cd1d81514e28f92f2a89754142e6836688c7118c2a34cf7a3ba33dc1b0c7610cde19c45b98360a877511ca44878ea86758149e9d3970f254ec611c8b4ea70b111ca9c9502a5af140437c52d586be0d848b7c05104353c46181873099ef16043b2476990420a623b3c7670ed233da2e8ccd30892338a2e4c5d10b9118ceb3a863298434b046104bc98ace4b523abc7570af529568ea8bb2911b111496b476b8cca2dea354c23f0d511d761a482ad0bb30fb44eb883c85770aeca19876b0bae1e8c68982bb857629543b582bb0bae0f763d18c3285771e8c1ee82bb0b921daa1eec7a3057617443b543b38032323215dce510f460aec3b585d70bb2171444642bb8f461dac2ec83dd0b8a2cac2eb83b3287616c469d877916fa4fe4adf8cf32e0a157c9c28cd31e22340426c84bf17921d745ec93b116fa31cc15d829f079e45ba9d8d3851e22157c19e93b110fa52a25e4cb7d00324f4c5e496fd17b1511650f85bd143550ee3bc8cbf8de250122e8c5d10bae338a2e4ca6d0b9229ca5e4c33517912236679888d197d50ce3d18a78974b0144ac6476b8ed63db249ec93d17494d0611d95cc94ab1e8c52a476b8ed64d02a13c20316f9507633295069d6b080458d493d9d6a24f422c90708ed71dac595541380e6544ca8296ee86fb0ce41be4af3a26a2bcc53653e1825a049ca05476b8dda1daa9e7c25d2285469e937963d0ca5374e12e909a974b2e940978eb500aa4f3a3b5d5bf0f461bc43b58d3b07621df448588d71f421e8411c8b7c96a308ec11c8b50944f374c09a455d944e15745524bc986722f227aec5ef234d38764ed93ee9207037c4814b1b9636081c5a04b3b967651ac7ae8d0e886b033c21a4b238c7251ca315c2ff16451026204862a8c03180470e52bd81c24af28b1d163115916563b785949e33033c78c53a581be4f8280fc583203d40ce3389032a41307d49044ffd86023ff27cdc02b1f3543661c790d892e7158c4b943e387c65be262ac50518a9396619d8e588e0f0bbc3834435807e4e921bfc03508690d2e1a5837e937b007c4de47e182fa1f828f4c0dd23d101b60ee806ca7ef0bfcb3953f581ca5b0a9f0c1dd2d7541c6838939c96772c54510820716754f4e09794188d8f35ac26b80c7027a1b1a9cfc4331827014c238445388be114ca7a939f1826160cac353c9858a2d8a580c89f16014f0632995990f265be43c841138eca34e4089429dab561d92030c29d00c10cc616e833097d31e7c5f44461848e118270fc72b0d3d1bfe37f8e1e861b1d8c40192ba834314341864153869615ac0a981a1022918ce319863113194ec620796c8a75b0694b8a52fd86964bf2358c6bd0ef21ac29d4cb0903ea04f41b0539f88be114c8044c8999ba0fcc644539d86be0d9c0959008a73740741b25399a03a40241b04a59879e4772387c0e10e1d28be5178a589d77143c75d538b86021d429bdc7ab06c94dae38c869ea69b0d7c1b087ab1ca932de19f8cb6a6831e8cb94532788f218fa991c44919b9))) (q (ReplayFast.packedGroup 6 0x18c4b6685fc82e30f6c1338c1d02e217bc21083cf0576363cb4195e529ae19542248239234243f46b78d3e82e30d8422981708c671ddc91d4453825e3adc229426784ce1b9c15d45779b7e38047078ddb201615da2fec74727b90f6e0b88361079e24f452e8267280a1b9431983db105d099e0b883cf127a0d84b2d90710dda099c31884750bf9297660e82ba930338ac7114807a15e3592198c04d066118ee3c7847b0f2207f49934143990e32cc6488c9f195e050c65a436182e20f3ca0283612a12496c99a863b082a02ec10c87d924be515482a4361983a05c415d94050dde57a41e783611b1e37b49e988072e0a1364a9394d72c1e1ea425f8c61279e3822403d3d32d064f5421095e50cc229743d48dde87b7201c64c43618de224f2182c4211b69099e2f784211b1e384c1e783290caa0c748bf4171860a05c43188793079e4ea4a1e4171a80a099c0b8925b2a121b9415d83f10c2a2144a08836107b5099e0b88c1d05762cc410a8c4f04ce0d8615d8d8f079e418c69242679b1e0f3c63d8a65160e374c102811b04ce27fc7d84171a80a0c140b883610c6254247234171803602dc05f80c120c21b9474a806b05760f3c20a89af132a260449a83f302e10d861828df5079e0d824e0cd171c1e08e418d8b4e86c3157c1b09507067e270423f8f9e91c31dd412e86a711c241e26fad4050dde37d26e9cc7b1966309c58382051ba537d610a83cf280a418c37282bb243a363c6278d251be93e3ea5582bc9beb31ec6438b07193e32d41028f8e9a4b547c10a8d2520ca0634b064d7d9b2e35f42e58a9a9b8f304c69f8364969337d456b8dc716924a247044f5d863a2e12182ccbf060a5014a84925b0e3207f44f486e50dda105418093350dde1d4434f92bb0e8e431c3af89490f56591a7a1c2f90f2135a62aa85b32d7132666598c99196a32bc6548c91190e15542d98d68860b32fc1824ded84ce567cb6a45d784ba478a2e2d4450bae17126dac3cf1eb92cc65988cec9b270974a7e4c4f989e32a2692c20513ad313e68b8ded168606346da4851a48e31ea2e2c5c51669050e3538142860b0c1433ac6ef28090c16af48675183a0aeca0283051e0a349415d83410ec6591c4dd835b1b1e2142182d4052bd20c1233ad4050dde19d4af4969b079e50146278d93105f347c4178cec9b27364c4284c4f8dde16da33ac3cf2d36501433a8d8f0dde214632a82152c224dcca6b8e5310a253444c180891e8519d6b4d8c4f026204a433a82ba989f5014af486ef06092cc66278b30974334ec3be890b11ae08e483c8fa1261d01860308239146f2e842eb85bd146d2e8651c85c5174145b684b902302d63a926b2c2391aca4c12857d4312999359683c8d64905f20bc5c24d25a822195463390af105f30ec6928cfd18f60ce43ba865f105e41e2403c7a9100e2ed2857c7a91952201e4038e0ea09f03d42a44db598c2382493d8ca8969f2d3c92348079c122e3470043058dca0aec182880719931ea46eb4c4f9b6a313c6e38cc9192138ae3538e2a94bb29745684dd787722ed2474c0610f42375c7d088d511d2413c5318a39152e533455c504fa09e17145d08c97299a37426ebcdd70b8a2b0a1dccddb195237b47078b430772365a805cdbf0892365a7c7c4bf215d377e6308ddb1952345c3bb8dde9e8f1c64a02437b8eee0dea229c9292852508c22985f09e3f3d1c7f64b15913e53da49ccd0114e62c4c6718d0f2b8624e245dcb3b14ea340c58a8c75117633926fbc7a514f537c63d38eb516d5377e787855506721ee26e5cf7b13fe402a56dcad1237a2b6a5a5cd2b169632d46fb8dcb284a2b626e2cb1d14fa046c6764da58a3e3c0a6b5cb2316c91cc6a078730983b1b94a0244e989d217046b58c6689d330742744d9d8f4e1ea45a047158e2a3e3c35a490f921e36924e2c9c50f4e1ea46ff4d6ba60a2374a0888a524525c8a632d16d16252826297852b1649271668787a51a39201e6ce8caf168e31947008df11772022440346c78d8e501c6b54397872e3e9c3c949379412253c4ca8969138a24dc4f249238f4e1e9453949219bbe2b4456d85b91b89246e490891b1e3e248aa1cc9ff1f654f4e68f8a7d1876349466d8ced18f6342c68b84490cbe1dd419c85570b96538291ac56b246949ae9358a7ca73b2cbc4c65399833e0fb4afa82ad16f52a9e37386f50031297652e8a6506722a9a9a1d4d708925042982c68328fa197c7154aa794ba2a6c56b8ab5154e1dd432f855529c549d6aa5955090a308545c28b1d1876336c67e89d701122142182cb85163a30ec66d8cfd18f6342c1828d2aa4d72e1458e8cdb260a33b28f1c7a71a494706b808d249e772e1458e8cdb1a1631ec0c680891e7546f66e285cb1c0142ee9d090ba84a7478c1298790a37317cc2e98e5ca2ef02ec8b9c415178544e665483f318c1384e7098d2ea1e3117ca1150d38ad616a485dd2750f25428e6ac93d2a0c706ac432c1f510c9401e31b90a29f1f4e343c74e839f1e3ebc7418165200d14b654c852c9f1705ac7c54fc3a0563f0a809c7a30f421de4ac7952718e62df48318d008b931e8c2e445b78ef21e843d1941118ce33cc2e885b71a21402e33b917695cb081c5724675925219d2349c65f0d253d1e39196cd13d21e42723cf470bc63c2a572c20115c9260e10382011685) (q (ReplayFast.packedGroup 6 0x5c4797818d072e39bc09a8247035a02dc91b821100d6117c49a899513a2253c4f2928913f1117e03f8fe9297906360b894051cde08d40308135067616c4af48d6f0dca17f42b3859b0f1e1bec22f85c515b62d2c42888672c1e0a7c0c68b848b8b1e8c45d87a12a4e198449c4577831a2eaa22fcd3b15b60efe42886a716910ee690d8792831b2dbc5cf818d14810e5e3188bc920a2494a0d6c33b1cfe0ee46d64135826a05c4030833b2a0e06b41cb43b990b605540d5841307390e5e19d83652842157ca0d84330dd617f209ac06102e20ceca838e6f044e04d41268055283606b62f18b22826b01842af81710676541c2c4896d164501860b88061067632e4205961923be0e7434e92db077e4d2a030c1ad02e25014030805106ba0e5c09a90e902123e34378935c872f0d740288411067604a43779169072e1b94933822108261b1ca848cbd10d101860b89405082206b419d806113fe117c13283b924b5117e0d68061280a15dca8495890de206b40b8936b2a12104422f890f0dde19b4afa445f8bde0c9c94c845e8aef0184a0295e90dca06b40b8833b0dc2372a0c6d42515d10186a0286ef035a04c40948171280a0cec37286c700c2542492d8cbd082606341308868831b05c4a028061067606b437286c7026204a49b5889f0de2199a030c17106765014208806104ca00b40c683b9870e0d7a0c6d3af0f2501860b8833b035a501437286c7179e1bc42bb88630dda0184633818d0771018603086c08aef05c40d6940506761b9409491690de20e7c3638bcf0dda17646338dd7031b08543d48851170a2c744eb8d0b0472063482f44e98cce502a26dc66d0dc61d92261c201040a1302210c08300fe02dc06091b6857b1d749774027804a009c33b41ad82e20af44b0867503590fb60628413178506b61f6875f02e206b4929940524b60e1c9b541ad997e136c1f68171067657a40d685c50ada501437285b7084208d469f893709d11086af481ad08420fb426d94050dca16dc10a85530aee18044c08dc324d6130c5688a4114ca2e3456b44c3930657bc7dd90950236130a2bbc4210b6e15dc3d48d1f1a5637142eb45c5835a57a41f68553280a1b942db842112422d2c3438c9916921a9cb5c9410835b57a40b884db07da1d7c19d85610aca501420886e50b8a08d4ad7926713d60e7c0d686c11452319c6eb85bf2e351b0669d88e8835b06b410a86c10bb2547a2e2c3ed280a1b942b08565035a57a410a84db0b1e53bc4af88630b8a28a46338dd7047216fc7958b368b8b018479585c492bf136c0b8858f29de505c1cf95e907da501437285610aca06b410a86c112be34eca8f495fa24e17642614937a5de011c3ae4863946e2e8a26dc3ed126e136a371d6cd163e1b8a26dce6f07da05c419d85ef0aca136c121823f1bf1136e1f685ef0aca15fc2b085631cde05c419d95e9183a19d40d685f10b6256bc26d94050822499c8b48863073e104c6ac895f00ea34ec2a08a2918ce1a1c2568a5e92bf17646338cc91e7510663af833b13d6106413249378bde17c42b08f470c751d9e2098cc48d0f2e546cf8da119b62e3464345d9969a1e8cadf876717410fb633a83ec88bf108435043eda80a1bc40b883ed280a496c20995090d0e117c73785d90842085419d96092b5e1eac1268fa7034e011c72e86c11c61176619d94512c12494ca14858b00aa17621f6c45f0d0e39bc9088937197e0fb249bc45f0b110c16038860106090fb66b7824d1a7e011c97783ec88bf117c2f7490f8172594222fc45f0b1917669e2878f0f2217642098869a42618fa431c39d25d61e4a22fce6f242217c4343845f197e0932417c2f91e6d1d7603580bd2d7d1b8678296be8d5344743c8468782e20cec3b2868706c9199e4998936857b05c415e96190816199c1df87928ccf05c419d82bd0816494c658839d1e8632e215ec17106760d941118c1d057917663c890631e4505c60b8817f067a39041e785d9277e3bda2ecc1710d5205fe65f817e87db4ef4750806282ff05c419e8e4102fe0fb41e7921523ba01442ec8105130e1584a3a417f82fe05c41e7833d1c8248548ee80510446218cac6876528ea199c802456f89ce13847a944c395d208e45a3417f82e20cf4720817f0986405c0cf83ed244e21a45bd856f12be1b8478693991cc5130e65f95e9098605c419e83cf2699130e0bf95e91d6e130a1c8c3911a5e0e447ae417f997e05c40bf86a9a37e50122e0d4112a4e5404633417fa80a1bbc0bf430580c617042f5946a82ff1aa43788171067a20bc35484c306ba05fc37582bb0eba291437a939f1b1e0c142f784212bca468435c890e948b0cf472082f102522c02433ca451f411aa60bf8171067a20bc2ec86a9174a130e26181708d5305c435484c2905f29640b846a982e2469c19e866504821d947f69603056e476a2ebccdb10ce33b2157ccdb1a5612fc685417f82e20cf41e7921523ba17640bf82d902e20f3c90a833d23ba176402886ed2b1905fe0b883cf23ba584419e85d91bda48543548245055e0b4471682bb1b1e4604820914b02fe175ca7846a982e20f3c90a91dd067a17641118fb300a22ef20b8c67502e117f690893c288a721a4b4243db833a0dc21bdc33908920dea1b0c23f04860d645bd4171997e05c2133c6a9005d05c61b083db02e2) (ReplayFast.packedGroup 6 0x136e3d38bd887631ea4562422d82820ec2080c34309b6040411644e98f5233ea26dc3430816500a1e5c05104a10e661cc810322d10eee0169352875b01341b2430590de4a9a0bfc3ad0575050e18295bf0f2e05fc3bc814307790ec6224857a82ff0bc43bc812902fe34ec182877907620d0c9ff840b07961e8c3d0949b0f22148c26d8409274e5014ac7925b077618fcafe92350352273a1ddc5611a9e18c437895f516fa062c0448ccb047a242c53883bb101216c4afd81be89b705fc20587790d6a50121e5c3b102fe4ffc2058d3b060a1de43d187a129361854595925b0d6a5044a9385b70f7618c468043b18f464f1c1d68d3b0f423db48738c72875b1de460e417f8ef20f2c1d683b102fe4c0a22fc5f523e10f2e35e877908be0d3411d83cb2201117e3bc93ff08af009c9d343b7823a0eda21fc65f11c10e8e1d1934087570eac013442d8ac6115a0d5c87d0355106617d8eba8803037c8f943eb885631521edc1d70fdd06b600d81ac878b08ec5ae43c385de25721dfc90f135505560aa8e2e8777475c3be43b986862c5c1f4439781aa414a1afc90f0e3d0c163bc95e885e31e8440542bd881625ec4b042b38e0a2c62156c0c924b90aa63af93e10b1908ce6868fa7073503de57880f6844f1d84334866b273505c6a5a967a82871de401383c3078904d60f38f7082534fe4013c1710676009c09481351c82102c4b081430bf20ab49df83ea8287102caae8018826b19d465f812902e2009c09a83db2cb6050ca02841124b6104c1138233025626dc99b936a8467596c78280cb0e325424229860526ba438c92080f30ea1089e92d833b06be0d941c389b726d5050e19d96a72cee199403086bb1e0246548194135831a04a4013817102865014a848135136e089a09ac143026a009c1108e6e826b05c4094802706760074092856b026a39ba0a1c1710252501492d950908265b82094c171004e0cec0a18c1d02523904b0c89610336088c00c85f9277e00ba094c675280a1bc4154802702e20cec0948143280a1044933835d024a45a41cc812b0b564d72094c17102865014208926705520d74013812b024a09140948232855305c460e94052bd20aa40158d4b275e4ed424442a9abd205c40138143183a501419d86f1044235bc78285fd0ace5afa119c35d0482091419d8e7f28ea28342008a8b0831088622991cf009a378a0a1c171004e0cec1b281432c32258465c81c3038e088400c86f102e20cec0138365028658640e181c712c232e411082a9045b102c5e142219c820acc3398c40828732fc013817106760d9408b89ed183a501420886ef05e21bb49cf822d0ebe59cc0a18f05085a5afa0a1c43f04422b8c6be81432a4e583c4038c66844308844c094112c1e319ca6b93430ea612fc139915684430884a0885572c1d08b601394050dde05c419d836513da1bb49cf8765045a48bc2b682bc845b0bc460e8253297205c419d8765004e0d94095835f045a2e2411983870b4e1e4a178c171280a009c377833b06ca045c4f695e905e2197469d85c90f4256fca0887a30d02334a178c17106761d942a98027280a1bbc60e95e906ca045c4f68d3b0f4256fc3d185d10b810af60b88027067627b42f7836502560af418241ad817e06b2116c171004e0cec4f68365024a1d949df8570835b02dc06080c32a1606b2110cc67268617020bbc6e909b504d6b3b935c80c3502c5bd402782e20cec0308027081658644b0940524b61e4ca5a86310775009ea0286f102e201840138135044205dcb5b802702e204d4a02925b070e4eca110c171004e04d4a02925b070e494a0bbc33b0cca50748748d67048e5a2209ec7910f26166c17c4135997e04d40308171004e5014797950924b60854318822708f606ac3af86650b9a4d743d5804d00a2015409e85d30be639641c491b91ca22a0209ecb23283504d665f8221027a009c0308135280a11ec0b8841100c6174c2f9950502ee3a844b186a0844f169c881422182e2009c030833b2a0e19c411082f129ea2c043788420844305c403080270676541c33884ed1cde04c45b980b7246e06b60358948831b24cca5c413d80c205c419d8027283a199409a8d672d1104d60b8833b06c9009e0138135044249a4430413582e204d40138061280a104413289ff282e0e1c5338792826b009c03081710676541c2af822d105e1aa2013c06102e20cec09a9405004e0d741cc815525aa541c2af82270dca04f41228e76827b0d740289475025302dc91b806b138d009e09a802713fe3dec60e8171280a018419d95e9144e19dc00d804500a6440c22f970509063554b004027a80a1bc40b88061042a3074a02855f1f1e5c14723833b2a0e04d4797813d082204a49d98027031a4b840d692e9072e394c6348989217a45b20c6cc1d02e2018419d95070252009ca028135276608542af8f8f1c8e3cbc09e81ad25d20e5c7298c69031a18042f18d55240a1e343a843979a76404a0d6c17106760e740308e470771063685490a104da425a094c17100c230747238135026204a419d95070de613a209accbf026a05c4030833b280a39bc11a818d072e06b46b786e50bfa154c2e28adb077e15dc57189c128221ea42e58a7c8aef2d2c7d088dd282222942bc8dc50f5227042bb45c59a7617242e2445f9b62434c1ce41ad80c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc40464ad78ebe1d8408a4ad18b0a4a8a3aec14509161d744568485050200ac0ae8ee695832d944a745d98bb23f0a540c07b2721106e4e6841a94fb1cec29a4a7190261ff440a929501fe3c6c0c8859114cf17d431e4a6594ca305411d8b5e94cb30545dc4a5d8f02009a520ccbb0f52353251bc29f24b24b1a514c31b13d928361a1817107712706b8989c094130c744f6c2371c9d27060988780932b44e468b43efac9e0fba4bdc76524220444aeb459f9efa167c148827f2265167e76382791d5d0bae0b5970682cf27b40b3859f12f654144ca82eb095a27024cac59f02ce25ec94c80bd016e541452e84ad236228dc0b7904902060e14a4b946492f7167c4f68a5d02ce07fc5048ea3071645544bd82ea8b3f27b452e8167050a09e42cf8995027e25ec5204995a1960e2c506459f93da09e414281670b3e541495584ad13290bae13682ea938327048aa4995932a432a50ac4331e3927b65328a29258648840b38a5d13da0e2c5208a1504e62822514ca6514ba059c5149187071605e48998fdb2532040c8ec80b70b560e148c48f1d04e643aa532c4ad1282541403980711fb602e400e8163262e40c252ec1670b3e0f3a514d18702de40c2175c279221d059e35481ff05d64adc0b384ad00e601c405c801d262d0bae3f6919b02f205bc7f0903d2a0a476494c80bb017a03b40779199091611ec2d69497233e59cc175459f8b3e1e02175d17b1ee644fc8ce874500ee0baa2cfca290b3d28de8d8847b02f205bc7f391d9209128a63bf897b895a17322cfc7ed0b3e1dfc59e927312f628dc51489412a0a01c400e8a5d22123d448759105141a01dc3a2848f07164bac865910d05d70174175840094bb19ec142918294b31e44522c7511ed528de3bf84ad146e167c3bf92732d122cf44a0950500e601c405c801d148a4c5c5068a59091e0a148c24a459ab6081c660497b8efe25ec5228a0d0b3e49cc52c867b146e5a2451f8b3a94b3410c0b18fe2948b4adc3bf4995a21626540b7838b203529068a881791fa1167e0ff910f0b3e46241369155138212b4abd95050b4a3a8a4e0d1b1138205bc1c590488b3f1fb47bb81ff258603b47518fe700e601ac0bc81b9003a46c459e897b25d6179c2f491ad078e46cc8ef86510396167c5944a3f895a504a51bca29145b01cc03880bd1a8128a6256877e944f074c0e781052c3d288e5a88bdb046e2dfa50ad10b02f23f1a506cfc702c6406a4cac995221528268d881791fcd27e65118ac1040634424bdc97b0bce01cc03880b9003a05624f6c9ed02c605bc7f249ed9f2605e482249c1a36206040bc816f1dbe3f9cb1a904891c32c6c1018eb51a291056852827921390d9e2d2815c86831e94108c7a914f5030659789c10f25015e013803706ce0d943b08341067e42ec4f680c10efe084434f8e1f0e32216420a896700ae45c44a44415806e0d9c013877f06ca21643b0833f04221a7c38c841490b312b409880730b42273c3c944158f26248c4a4421190b224ca060c33f0682402490980b7017e030403a964b042201aca72841511c127b623b847f026127ae1e3941693d31a8c2c649e5ab8229d24ebc23d272917fe48285ff126127460268990939f02ec05c8414938307e49ce499582de05e40c0901b1f8e58d474c49058a0a1384482498987c251524c1c86f1261260601c80672e0e035c84f497b82ba057c00e8b5692db10cc6e3495d92ba25b4518497783de07c43c94921818a24824b6c31f063628fa4afc95f063e0c745bb495f973a0c6c67543f99592296c1fc8a7292bb0c7418d8a7a929f4efc89d49479bba1e746794939947e1e9451c4937ac2a2ab2491d4630602248605c832e9237248c5b548519592202e3ce8a7285bf0b7c1944809888e3baa337c66f221e46241418ede8cdf2484763828b21d504c6405880912361d7c332866f0262015423686f726b904c6098880b1012246cab3885092370d6448d926d0192282a404c851101204c440583650ec61d844bb842f27d6588c0648802926b098c4a449338f2227a43c74921850a0a4474c491b8eca10e4b11490bac7a0f9c1858652826354141ae8131004a03041318927129104c61ae835b101620242f694f502622c52474c0c9260d2386546891a901721444058f87090922ee4568ea090fb518c3c8486987ce0c043294867965a03148fa486380c6251a430d1531dba09fc8d9485ba8763daa428c5ed101120be05d938e90170d6c3f848098efe0f3a403c3010f211fbe05d80b922e509a613496070f211eeea8285cd15e21a423cbce83151a24744cf829104f2058c733477d9f723a2c0b2900e8ebb121c24280bd2d291cc62e284848e5f582c0998dcf14291ba6b8980268dc71cc43c746e1964228245a041559b9e055401746c788164fe2360c04d28550aa679482a88d7b080459a46bb84ca4204b3946b58e023892354d5b102521a7215ec72f05791a8642986fb209a4db234ed5b107791a1e3c28f6a8cef44a468c46738f3a3772334c79b19fd199e11d8c0c878b08e41e24601847608e45ac45ef8bde0f041da8a468bdf4a2c5ec45d9802240ac1638fd68baf1e942ae45d19516074a2e4c239047628b22e2d60b1f0d17061a393ec8b6f0dcc918815a8af7582c4b94577825a40442c6456d9a1a597a276c12d21e10ec649183b114f5) (ReplayFast.packedGroup 6 0xda44ee907287c3164404b8723017a02e405d93ef1eb63f343de87e9107a40a478d907307c22624318928c907b025c36cc38f021a4e82001c0bd017602dc001909b01d652345b94003a27e1b64756800324e6451a001c6d91d5a03b4898842305da076c0018f5b01de451432b883d02de16b4814483d80ee249494046d983b6000c7ad80770b22025c39180ef228a033402c80330b42451c32b81810b465a1c3de87c30fd21f4c40b82f707ee264c4f0949520e606c481483e527b5000e39180ef228a033407180e701ca3ab4898909b0846076c2d091470b46000c18245a38cae06049869686860b060402c81db23d22caa04bc305012e051e2d18f5a812f02dc05e80970176051c84d948d22620c145a745ab8a0a450a0a3c3051d5a00cc0a39147012e1c8c07791450cae5a1c0c087bf0f861f143e488171136264c83985ab228220f426f84e30db120f639180ef228a033405c88f3011a14cc7e78505172916ae1828ead028e451c01987232d0e1f1444d87bf0f9203bc8a28657012e02e4273896b120a23cc5cf453b96ae3f3a182c147228e025c39180ef228a033405c80e301d63d6c84d865711864504273853b036206e40da8fcf20e62d5c41e91430bea141418289308a77038c7ad80ef228a230c8a084e7028e451c075909b0cae03b48988723019a25ac3e8889b0b5614ea461c0ed2262025c39180ef228a02f421784a7222212042d3914b278a1d14461492b907a41ca461c75114991c0e83986d9acc6450a301c5ab228903d684d80f51d59051e0a38f5b01c6168e07389c6828f02f404b914b12ce45042d0872301de451406684e70db244c407880ed21363ab42d183db229a051cb5f43db8a1229f20a3d14101de451427380872296025c05c93c50c06140441a890f0f021e342fa86051a760e548398d852c92311c1ed81472051168e84d889511261f043e485a31691180e301890e8db3025c05e85a10622282c25689c6812f03bc8a29149012e194484d80eb01e22dca304c73b229516ae3a2914a861316448ef4097a292230c4959143086e16ac7ad80e301ce44c417782e9229a44b49808097061221ea2d5d14901de451428387230c121f2c3e887c1113616ac89880f101da426c7568fcd0b4605d47e74609a292230c4959143086e02dc3048ead01da03ac898909b05de0ba48a6912d26021b7c26f921d138623cc8648fcf2d5e43b2304c92b228602bc39180cd0db244c4078909b0c123f3c0ba81b926ea3f3236cc43705de0ba48a6912d2602137c18986d88c1324ac8a180af01de45142838723019a02f484d85a30f7a1f0c3e288c7102e226c299853909be139c8f891410bea189c31485910e06586c9f5914d278a451c304957f136b06d483945a3a13600cc02f87230172168c7e6492b81de45142838723017201a444a88930f8222043e4892b2262039c07880ed1eb6426c75684e311e600cc7e68fcf0b475a1c71385a3228d24ae077914505da0bbc174913f229a44b44958f5b09c6270c864822313aa450402a8a051d5a03ac4da8b4921352756498896b0bea17dc0d8920920e526d605e80b7085e129c01784830d2e34e2495c31101c6271a034c72301de4514066853309c63d6c07380692261230e07791452292141c391800d1eb6038c07380e5226201a47568059213603bc8a285070e46033444887dd1222060471390731186451a3eec059112a22443e0806d0006019a2d5c72301de01a48a2400d81de45148a485070e46033405e8077001a40a402d81e70fa61f7444888d10a66137c27384e32282450c8f885f50c4e11d62c8859327d6451a006c0bd017602dc006909b01d653645b94155913601a67b2914a801b01dc07791452292141c39180bb00d216440aa886f00da0164000800d1d5a03b489884752286138c1cb84c7057e0b1c16186cb21924ff4896447580b23ab490784ad22961e0c69d89f482ab1c8c0779145019a02f43de88910a66139c271914122864fac9079147094e3ab401995e680d345240ee807701de45142838723019a01a43e9972f112217d429984df09c62e22034c723016e016475680ed136a12b40349147125627540bc827508f611d42d58fcf24220554b1a472381de45143919147093312648a54ba180b640a25cfcfcf172b2d5c8a14723891603bc8a280bd016e452c24e848f1d5a450407680e301d6012421793eb12ce44c47ad909b090616442d2859d22921d1432881dd2052016c5ca82ed05de0ba489f914d225a1a5c9e283df20de1c8a5cac0ef228a141c03b80cd0f665cbc26f84e30bea2e268f891428e470bb4174913f225a107c39190d696ff06e4941948296f72bc48a04b73969e44c25b7c49722952dae24f914a96bb566c8a04b57836206d48398105294d168e2d28a8a81eb389c0ba85a3244a3f3a077c0f5226203bc5a7cead0522452a5a5ca0522612d264798fce968f426c7568e2702ea20747e74b37953e081450c4b318f1e4e343c84b2b9122204406c8657041e0c7c4fb4b21833e0cf476b8f78963725dc10c463783e22cb20d1c6370345276e90c89db1e5a4cf408a4b179f9639841388fd494ef23845b549f993f229da58acdcf07291d5e4528756960f0cf41f34869867a21a2580c98f15d30d743cb4ac395861ea453c4ae38c0e57aa4dcc0d113712b6e21584e51212)) (q (ReplayFast.packedGroup 6 0x25ec8a0406981de451400191490a0e025c06680ff1eb601dc034909b01d603c4756913100b200cc0498649228e02bc0879029041a59a4839813b02de022c89f8a570f8d0836019805900ee20043e680b50626022a0b7c0f1226203ac75680970e462c2409d81c311f205947e7410f821a169447740af8006452407791450c92451c04b81e303ce07a48399029227e0e3ca26409381fe3d6c0018093015e0032049c0cd01de451439180032292141c07f8f5b00d2426c0758ead01e244c404982092282025c3138591041a40a408688ee812700cc46488cd0f92225c045831d0a7101a607f8f5b01de451400191490a0e025c39180cd017207fc32881dd021e44fc04990290412450410686271196234494a88192906082c7e78e2702de01a48a3420d8006452405e84748413139c419896a821f000c8a481dd01de451432881ff01fe3d6c04b80cd0172043c10593a5084644c40768ead1c4e55fc086815b029f16948a3410f800645240ee80ef228a19442838723019a204440c88c7113618a448085330f0a1e2c39c84e3229a4fcc8a186df05ee003207fc0ef228a000c8a48507012e033405c80e301ce039475691312136016432881dd000e024c89f842305da4e9440888c71222189c184907281270434a4c400781de4514001914901ca426c32880e3019a40a47138c19102a1f0420f4003812e1c8c077914500060e6c84d86d9000e45040878ead058e260401c87bd0f7e1fec3e4814f20e6024c4b5955501fe3d6a049c003121e08247ad839b2136053c83981b31f9e012c04b8107000e450408782c70e4603bc75689810f7a21bc0499145016e17d44989143086e4024099414f800e450439180ef0736043c1638ead13021ef44378093012e451405c8111035224b40a74209800e450439180ef0736043c1638ead13021ef443780932136025c8a280b9036a14ec8399143022206a42fa8930821f024c1cd909b012e02e40718f5b021e06d40dc90731f9e25d40a3c04525b9043e003914101de45140718f5b09ce03b48988093012e000c1cd909b0db21c8c4b587c70fa21fec44d904b229a051c86c8b09021e40a48429072828f03bc8a280e31eb6001c8a0896b0f9a205c07691310126025c001839b21361b643b080cd017244fc2118b1104120dcc1199029028a2bea049c39b0126051c07181ce828f024c83981b1000e450404b80030736426c36c872301de451475682c7130200e44a687bd2aaa3d6c3fd80ff81ce44c4211890f227e17d486c819101fe40a2049c1b1000e450404b80030736426c36c87610ec61c8c0779145019a02ec0a38ead058e01644c0894d0f823d6c0738093012a44c47c2951b225a450c28292be828f06c40039141012e000c1cd909b0db21d8439180ef228a033405c80ed01c644c47ad803f09ce25ac09d87cd0f9e1f4440b87b11136412c8a6841b227e108c176820d0642149c1b98ba1120d001e0038967228d01a62599504800f01a475680e31eb603b4898809700060e6c84d86d90e4603bc8a280cd0172195c0a381b1036a14ec8399143027625d4282839707a60f940008007099a44b20a3c0691d5a051c21783e0828f03bc8a281470736426c04b80030db24d9c40987c90cae01a475680e31eb603b489880cd1406023411284e30862450a36cc1db03b244fc86c902887c3038c7ad80970ec602dc01e803b21923f3c0839464828f0e6c84d8003012e1d8405c816f06e640a2034c39b213603bc8a280b900be0b1c1f0902903b2259c8a38657083e1f0c3e28817113627840349143028e14ee0dc853a80d303bc8a2850500d10f8e5d7907287c3000c04b810d1f4d0b1e1cd8003012e1d8405c83731c4d089604b80bb016e0afc16382c3219244b411280552c9e0ad21cdc0bb017a03ac75680b7291a2d2a0a7c5f507c504ee04b87610ec602ec15f82c30e1d000e04b80ef228a16440019141073604ec75697070f7a1f0c3e287e910de205c44d85a10b5a451c814814f1e3644fc839970b03ca04447e783e1213620b42fa860707c724c48a143e18cae278448281b1125a450a09dc39b000645042c880970e4603bc8a280cd017203b407180eb22623d6c84d807709ce16842d691472052195c02d81d916fe1c1c7e7914d008a0f843e587cd252a22d440b8f1b0bb63064839857303624f5c09d43e181de45144b593cb036206d415f82c320e644b41f1958887370e6c075909b0b4216b48a3816f20510e6e75685a10b5a060a001c59101de451400180b10a0a450c4b385ad2296451c81483e107361fcc75681830db11fce89f842f012e1c8c0779145016e03b40758049094e44c484d964f2222108c3a2838d24b6331a36cc0bd017602dc36c909b291a271a387cf8522591b6675680ef228a195c20f87bd0f861fa440b88f51e36278407c8f9920e5107e75687231f9a051a1f0c0ef228a16b48148967228e452c2c88723083e3ab40c183e1029e426c3f98657117234ec2ef4003800616848a340038006025c2d8841f1d5a1b640c0818302fa426c1c793511f9d107e04b872301de451405b80ed01d60124898909b0cae10bc253964f1b9e444420f868f0f0a1e34387914c8db3000c04b8ead107a1b64814483d81de45141f0909b0cae03340ec814f0fe64a5444d8815267e27da0a7c3e12136164404b814f1e36) (q (ReplayFast.packedGroup 6 0x18c90796f1152216442d291490c3a052c81441558002124412c8eac829b16148a0800309ce3d6ca898ead09222a3a09dc13b0006178c2f49719156904ee02391450006164408785e9204a16148a0800109ce3d6c414804b103e426c0d881c720e604ec0358eac8277075c06f80032e0e1f0c40b865b0415043e2c29141008e45142b98003000209649078ead2286124401c80e3ae0e13842158f910f7d011e000804726c6043c09d914312de038ca1b91472282011c00181550f0605a40a68f5b09ca2a5c2de8a9a829b011c000804b285e1bc40a6416995622aaa0abc4ab1d59055600086e5029b144c2a640e3821e450409d8047096a16042f185e91d5a452c14590c901c60554373814c82ab450c0018d3b15362b6427284bf1eb62aec98a863513a105368a586e51fda38b2071c14d01c64c5209dc047000214442a4813b0952451a0a6c0030c7a2a748a4413b808e043c2d8943723e1043e02380011e89038e635923c808f011c27c8513085a00048a08587286e1d7c3b1855f0f0630a486384891d5a452c34f8075021e486c9aa91491b62038a087c03909161e0c2af914709be15ccace810f21365a1c3df84f110e6450c215844a821f000490182872292038e3c9817f04f9011e26f85730b0a011c25485130dde48e2023d141096a3ab484d8b6f01ae12a401c800300ce1ef43df87e910e6112c21480150a2612042c885a511ea40a2001c0e31d5a011c001909b030607b40008218808f011c8a28001021e04ec0a3c5130a9d04ee001909b008e4514377890c821f011c254914481c7011c8a28b3d0006426c07192d91f9d038e8a38003213605a4b1f9028808f000c84d8215008e000c84d800103923f3c0718ead02ca03be996902880f7010c03d40e38fda011e023914101de40a407180bf018e043c756818302ca3f3c0298585085e12949f5846f0906167433286af1a722b42087c047228203fe0008f4081c7038c0018b2d213503be001909b01de038c0f6815f139215b2077c003213607b40239141000203bc0ac881d003a3f3c2d2914702fa4bd475640ef81c6000c84d9393229601d4023914101de3f3c2e08003213607b4740842f021e2c548a3804902fa3ab207ac3030a3a4cf2077c0472282038c001909b229601d4217805327262c52075c49d2295038e000804722823d044e340af81aa294c04640478002011c245849100e63ab2023cf5b0006426c02380af01c602fc59640e38006426c04884e701aa038c15f93cb0fa2226c29a873910cd038e001909b272644fc0488ead00b2139c06a80770002038c0d8896b0f8e1f44437889b0a6a1ce4195900305ce0bf418187d3051244b48a681e503c24524323902920e6450c08584c90f11038e00195c7213502be5b980479eb601ec023804521923f3c8a5867b007a139c01f80af10ea12b42288575228d02be001909b0f9625ac04bc1b1036e14f4839409391de40a2048c5090a0e45349fd914880f70004035400d89ce34da001c0031d5a00347e78179228e01a6256803d800201ca006c003000f3ab40009298800707fc02f81750302389c7e791470206000c2d2839906cd000e02f81ff0302451c07a914902ea3f3c713810301ae1d8c3b080031eb600cc003838f06860d1419d913f15a2450408185a502b6477c05f9073036a2b6c8a184372c363c7434f90c9029a0a84896400780be07fc0c0914702ea3f3c713810306cd000e02f81ff0302451c07a81751f9e389c08180d700b2000c1b381f320e607e489f80c5009601fc8a481dd02060da41a183450676373c0ab8133036227f4003912d05ee0f540068c950bee10dc8a1400d87aa01e430f83d500f2064c20288010c45001e15a82d300f5000e3b08e270b4a0dca000c0b70172025c034909b00023d6c0718ead000e06c40018175168e3f3c19d804b0e5d000e0008f5b01c63ab4073913100064524034909b01de451439180cd007a44b4006807b85ae21ea01ec05903ba1944283807b05d242dc2008817063e083a006c0011eb6038c756805901ce44c4001914900d2426c0ee80ef228a194428380970ec21d8c06680bb045e0ad47c283df20e644fc03c84232ca5001e0008f5b01ce44c4001914900d2426c07791450ca2141c391800702aa2062003c0011eb6001c073913101c6000c8a480692136077407791450ca2025c06680b9274a082c211913f071e2d1a000c003229201a484d80ef228a19442838723019a01dc04985331126224444b87c9102e00349d2808d000200f4019806d21923ab49109131062a0242006c0af1f9e01a484d800d017206c40da892a812703bc8a284e701264502057c0ef228a000c8a48069213619442838723019a00ec0dc82092282024c419808c812700340779145017a137c2719523228501a607580f1138d003600180970ec617d43068069036203bc8a280032292141c04b80b902222c240d3913f07ca0d0c0f4912d001a3d6c07180e701ca3ab4898909b216e19442118817168e515a006c09700d206c4584913f022202e40d383e505ee000c8a480ef228a024c89880f1213619440064093812e01a40d881110172069c1f2912d161244fc17b8003229207a418882c301263ab4075909b0372051c7e7409381de451400191490a0e025c3b08763019a017c02c803315ba241c43d914309ce) (ReplayFast.packedGroup 6 0x7640028fcf0372000c00094830fd64a543e4881511e6137c272914109623e0c4dc914884fb00147e781b301fa000c8a3827d26ae3ab41439140858f00147e784df09e623cc7ad42b5800a3f3c07e81d70ffe06442fa945e851f000c181830f2262096489f428788620124258957284fb00147e781d717fa451413e80d72afe1f845ae914884fb075c0028fcf01fa40a413e8ead01ae0dfc3f087ff228206442fa91ea84fb00148148fcf01fa000c8f6914126ae1f7c3f48f1b0b223ffa12cc0dd263d08ce2fb9520845f13fc234422580ea000429c8f650e7644c4147914c843700147e7800303f607c40fb9029213641cc0d98c18842718ac4e3420d895a4e02104d707250a241209dc4b7027506d6249914a807300e4b4341938c1245320b4d2631d59053e27a91430a0a122c2538ead2296036c02388910fa60b9c0c98bea81df47b4756404789be13d42d585328067033c0018fcd00661f0c8a4881720b100fe8968f19226100268a28ead0936053a003d1ed2281001600181690916001400391410012011c0d880ef09be13cc7ad803f02ae05567e680cf274503be002800901de426c96c8511000215343a789c681df001400480ef008e001c8a081691eb606c42458003095212ac8a38ead1f9a26143e19149102e546c8398659132503be00280090a220822023c009000a000402384f3103d011e00081551eb6011c02f8005138e1d3c082907302d2122c0018fcd0f7e1f240678007228200fc00280090a2200042a684df1926023415f81b52006084c84d404780be011c72a826e8013002407791468013001428980091eb6082602589908013452c000804700124a6400381691d5a45048a1842b0916000c21a80cf09ca06c43d6867b22de4322081c2e701950026077914700120114028826e81df00142548168801300242c885b1008e3622004c00502d212ac814914302d2122c02380031d5a002403c87bd0fd23c6c4c3907280f33ab40018fcd138e09bc5fd8f5a8013001c8a0803902d2122c00181b1086a3d6c0e481c7213641cc82d9686800f00142518168800b00048a28079228e03bc8a480050cae4cc484d400581de45240039141228a05a40238003000a040c81480090a0a450c25380850122271a081c05302064d44a5f8139125e0cec9d985a9142900260779149000a001c8a0800300121644217851f275e13044aa4009800a03bc8a481f1000e45048a2816900060004253851f22963ab403a80db01960b9ca3b927d20e50016003914102d2129c8a2909b01de4524003914100a601e48a3816909163ab40028009041a3d6a004c0df0006000403f888f103e137c27a914300fa1414299889511261f0444096872cfa002486484c717f60b5ca769131270e0c1489f40059d5a451484d80ef2292001c8a08079228e05a42458003036200cc7ad81c720e6075c9b38815252a00148148f1b14e21644260842f275d00ce06f800300663f343df87c30f92205c04694711326137c381400583623ab4077914900f2451c8a281690916000c0e3907303ae4d9c40a88130f821ff4b438005032217d490d40ef80f2451c8a281690916000c00086490a0e08240d892991d5a036c077909b2afe205440c87c111363f34b3e85331eb6432426f8331138d03be00080ef041206c48a2850700f2451c32481690916000c0f3859304363ab411287e9045e052c84d80051275086e0039141094e05a2104d1450a0e01e48a38649000e45040298169008e082484d821b205208bc11284a71d5908962c9848b000608948a5422f8b26079c00187e9118e3d5431390730bea20b2112c0db0a0e192444888b10a721b0c2ef420d808e000c4c389b5143d08260ee914501be141c03c91470c92001c8a081690916000c00092991d5a01640c189010a661ce426f907d1eb601dc0198fcd0b461ef403682e706320cbc898418383ba037c0018895112e1f743e088171f9a59f4a2b8f5b062e43245fd913083034f9478d4007800e01e4220816900be12da03cd1450002060c0aa82092282426c06f81690916000cb8387c5113601e41068181229219446ab420d8002137c273881f1eb5060602385a1106101e6001820922825c1c3e2889b0f86205c3de87fb0fd2017c84d80df02d2122c0238117000206c44a68f5b038e41cc03c81d7041619448a485a1244a40a43ec8f1b2cd206045528b9124890826252816883274b4c1374183a28a05a40c184a52281060e0c192d91d59060e10a8003036207240c141698f0205a20c1c94d1eb5060606f800300023ab402c80392e0e55543de87c3102e082c29387d305ce0c6489882e1065905f6001816e82f31f040b7d2f1229505a60b480470be505a68a380470f06174a0a6c5910b26120428f91488277000cb8387c511361f0c45b85db120a16440b7410f8cae192484d91490a3e4802023d14b021e451c0239145000600043c1813b0cae192484d9331229104ee69d8ac6821f011c8a28573000216142c09141021e178c09d84df029a055694c8eac829b055400180db00725c1c3df87c510e6226c2258451085210ac8a1914b010a0f6c33d914d2192276478e410f808e45140b4810f0bca05320b7d20f228505a602391450b0a45040aa857300060004543940d1d5a00e4b8387bd0f7e1fa4439844b08a2005421586792286)))) (q (q (ReplayFast.packedGroup 6 0x21c8a29147007e3d6c0d884b903264f7c27a9141091a00147e7804109be4a8432485070316000c05480a701be038484d913123fe0b4c5fd9029225a43242c9821d026a15443fb41939d5a036c0574087800200fc7ad84f30a22021c04f959700421bac26b4087800200fc7ad8087229213cc28884b9038a426c21b84d702223ab406b80ae82231bac9db408789e6181c571854b00421bac050403fa28e00147e78003010e00fc84d81b903d200248a4811120e6181c8f591410aea064c81480fb26ee137c8f841938c0e0b5a088c03f213600147e781b90012451c07e81d7056a1f8c5e0827d2282204c8f587fd20cd00fe25c8223032645240f880011d5a451c0428005007e41cc303897d001206c48ed81a90222276a01fc437019e00147e781b70fc200fc0b491408447088c01ec4ab0079088e07f91410a32451c0028fcf0002451400484e7036206dc83981eb23fe3cb4814822322923cc43038643081a4922111c0d50a0e164c18241e98972064c0028fcf0076451c001800101a207740dc864d26fe002426f84ab268d064e75680cf015d036600084f3032612ac8a58ead01b244c419889de832713cc9a3413b8e265c5a07ac6150a320004254920f06261fac3e480f508e6426c163854881eb10dc28c84a9286a483c00094a11e2e0b1c84d8713247102be8a39143000a3f3c7568035000602bc8a2849b0c92141c57b818101ea45042ba813a8303450c28e819281eb451c05791450c923ab424d8507000600147e7803500ce1f1444d853309be548c2fa8ead228e451424d80051f9e000c01a80670f7a1fa47de902901d61f1444d86490a0e08948a540eb800a3f3c0f681f307c6426a057d147000a3f3c75680350006000428880af0a92122c03387bd0f861fa443f88b71f7a40a47a2851100021524245854d228e00147e7800322821bb42ba874723e250a4075909b0c9a2a7a075d14b0d961ce4042800300024cf41738717229a143c386868f2c36164435885dc815f00147e780350006000426f84f309de3d6c8a0849502aa06c40dc81b72136281c8394033892a00562ba8a82801b00240778009000a3f3c01d800302aa23e426f800d2262015400a8f150d121a7c32040158a2e1d34a52400d857e0154161912d0d165632004c0af138e02bc0028fcf002a03ec814800d00660c5415f80eb091600242178bf9090103ae0578315057e3ab400680eb00aa00147e7801501fa41cc04080fb2052002c07c8033228a035401d8003000205547e684df09c61f048a184311ce62b8c1119149225a141c0c0909b01ea3ff48a6913f03d22a02075c00d01fe00cc43d80eb062b3ab40028fcf002a03ec814800d0066000c47c848b001210bc4748480802b00147e7803b0006003400a8169015e3ab47e687bf24f204841a681230ae623e415f815509be00cc3a380eb0dce4cea075c2bf010e000443d8bb728e502be07f800c809310c4ab891f0802b00540068003000a3f3c01d9145228e450c271804901fe3ab2024c49b02a900568a280051f9e00ec00180eb24e600360199145010e000c8a0894d1d5a0034245848d228e0c649078501153100368a291410006253475680051f9e01248a3800d0ae612b418c85ec801b25ac3e587e301aa00ec0068015024501264b587cb0fc603542ba9357002a0032019d14501aa00147e7803b00060c548a38033228212342ba896b001a1f2c00a839280670c548a38739228a00147e7803b0066450c2718505093202ba019c42f062a451c39c9145000a3f3c01d800302d200cc8a486490a0e02bc57b84df1d5a47c402484a72ae100ce0b48315228e4514000832b2136195c0198316865705a42178001007e0c5e7a08eac807f02140028fcf0076000c7e6815509be47c457185f5007e41ca18ad145062a0c5c18cc0d5000a3f3c01d8003095a16842d2914920520c4c07d87eb0f9249e44b5808d0246450426f857300924d8218bc3150e72451406a80051f9e00ec04384ad241e450c2718505011a1f1c3e8886f113614dc18b91fb12ce426c3289148862f12b49079143228a000c8a08501126217d418b91490c2e2a5218bc73728910c568a280051f9e00ec00180eb9d5a25348a080eb02aa138c8a182fd85fa129490740eba28a03ac7564313800a3f3c00185910b4a5c9c8144309800213d4a5686eb0e8d0bf62528591000a3f3c00181692de216948a4902903ce3a3490b87c31f9a49cc7564181800a3f3c0dc8651006505a6245800103020bf40b44181891600048a4830924c60602184c48b086214649078001061247c42fa83130a924512189c591000a3f3c00180010a4a141c1899029026a14c43288529060a426c7ad81c520f90c4e24580050b4a0024a0c804908d50c26245920f0b22146400084df09de13d48a28f5b01aa141c182902924c60022182c077000a3f3c001800101f6079c9498e8d05ce1fac79687c911e6426a0c0cead05fa122c9078591000a3f3c01a800320e60c1426f84ef09ea45140048f5b01aa40a40db818101190c16907943d23e10bf624580012de2451c24d914509de3e0a01fc0051f9e06dc07e87bd0f7e1fec3e4803f03210b860028fcf20e606dc75680cf000600048a0894d0fc2451478b9146807f00147e781b70002078c0f09149227e146ca7d8965007d0b5e0e9924a850f) (q (ReplayFast.packedGroup 6 0x1efc3e0886f10e6112c2728f5b00fe4e1c8a68a8111f6075c0ec85f520e640a40d7810b080e4e82053c0051f9e01248a3800d228215d48a4800f2286000c00080a7229a27349c38f5b010213949bb80ab81fa41ca053c0051f9e00348a08041229207f400080470a2a5184896804903fe003c8a182f5014e4e24040807f20e6072c6128f5b122e13942ad40a7a26244b400791430d9a00147e79147228215d48a584930e7a12ac526858f0dca3512006c04701de01248a38b6b01ae00147e78035229207f400080470a2a518402491472d0e1efc3e480a71eb606e4045800d28e5029e3df92790f7a209c3e080d7000a3f3c01a805903fa000428a9461225a0fc40079143000601fc48a8fa5270e4c949c482bf03624534a7682e7226245e454082a5289e004c0eb935a808f01248a39149001e450c0028fcf000600048a2800901be195c7ad807f270e45340538ead006a082424d968715ee45043de87c50e86013c413889b2262011c050949306620afc89690c9043a45e2053c049228e45148a480091eb602a406f8657000201fc9c3914d03fa003c8a1851f014e032ca3082e7060244b489892bd0e8622641f588cf22821c3421784a7270502a62459512814f003c00089cd03fa5184a76404980924522004c0051f9e06e40044097aa263ab2049d5131eb50246439888109c224c422685f50cf2018c31e408780ea00043a2873b2262482c8a64049801e450c002800312ce4504215803f228a037c2708049091612b4756914b2e0e01ee3d687c511361ae45c840498f02012203bcc810c7901262d085f0807f168428f84a909023e1c3c085ea801f00147e7800f007e426c0248f5b0372002425480772de2452203bc03f213601247ad80051f9e06e403b8008809313dc024407980062462024c00f00921684024803f2136003c0028fcf1eb247c4907951b0bea12b48398baf1d59012601f909b00f2451406f80492282000c8a481dd0ca201ec105820f03624f7c7568491030654d203dc0492282003c001881510221f0403d97071d5a12b49074079801e27cc254813b286900fe007803f1eb601e4279890c80f301248a08085000600048a2808700f23ab402c80db2e0e1ef43fd80930a3210dcb0d914b012e40a404880cb05823cb40ea81ef229241cca59913f0a0e244417d82f707f6453436f81950bea1372048c001000602148a2808700f21464b0d8097205201248a08ead2e0e1f0406d8059138e0314000809106024c6489f952b2259028e06291451d5a036c02c8001013e44fc0f289c701224c648f0912c813f25944e3409783da057c109933c812700147e780f901f6024a043c0492282000c03d87bd2e0e01e4756407b801e1fa42d08313229101e601f807b1eb500fe00780051f9e00fc59e8097001100fe01f80492282003c0018ead019e16848a48313242e1f0c0b7403f9eb2001400780491f9e00fc83981b700122cf475691410082000c0aa84df05c100fe0a89149007e01de07a800e807f003c01f902902a245240f3805b00ee00048a2800901aa06c42838519241e3cb424584ad05ce49c403c4049801e0c2417e8f5a807f042c477400f800a00fc7ad80a70086003c8a084f5094e0122007c09f036210dc28c80a7001e41cc043914903c600147e780fd007e3d6c8a3800326ae1f7c3fd81910bea135427991451226028a04fc03f1eb6029c02180872292003c8399147000a3f3c0018001013e13cc27a858f228a450424686490aea02a42ed85e10b22164c3bc90291cbe47fc0d9909a815300147e780fd000622cc93c93570366028a053c087229200fc7ad84b9015e064c05440a3a656426a043c03f1eb613dc28d80051f9e003c83980fd007e3d6c8a380030002021c8a080a7014602849db81b100423ab49ab87e109aa1f7c05585f526dd029e0028fcf010e4504020851b001e41cc01f8f5b228e000c00082bf014e0084021804d09aa5a4475690c90bea1b2c24a8baf21360b0417382ab225a0874151882b0f825c1c03380a981b24512053c08722822c7c28d80051f9e003c83980fd007e3d6c8a380030002027c0d893570fbe1fec053909b0dd613647cd95f50bea06440ef81e1205244fc9bc9348814f00147e79147001e41cc07e800326ae1f8c15a4087807e3d6c00094ad0dd6584a00bc0fd036655b49a7400f807e3d6c000800f2292005c0d8892d003a13dc04f4017810e45148a3803f1eb6003c8a4851b0c0e54948a0848d000a3f3c2ba804103ee000404280cb0006029c81480fb26ae1f7c3f3882710f247c479884df0896005c0549249038a426c32b890281531b2c17383d305620a9c89640a7801e4524303851b010a000408581af27420d0c661400f810e451401f8f5b228e12e40028fcf000619240c980a70152071484d81dd086e037c105881510324a5444d8fbd205207cc007914109ea05a448081810222135a007c0df0c92000c0ee820b1032226c40a87e31022021425c80051f9e00042468bc11202002c0078181020601b2054c0a7007e3d6c25c8087228a064c8a38649000a3f3c9ef84f52282163c2ba8b28814f00fc7ad84b9010e45140c98043228e19242838085000a3f3c001800103624f7c26f84f5228201042ba848d014e14cc44a929510ea22d47de844b0bc240a4214817f0a324f6c6e78cc2814f) (ReplayFast.packedGroup 6 0x3f3c07d805b09be004c00791430016450421580070a16077430a807d00064a4c3ea8591110213149b484870c2e18844b995091b810126009800b2282003c8a180070a16077403e8003009201e47ad80a701263ab402c81792539024e03c8092814f035c04b40798026002c8a0800f2286001c28581dd00fa00147e780d10372139403c80ae8093020400580050092029c2c68d352689012600591411d5a2dbc02440a78016450400791430006029c29f95131eb6139454940a780021bbc2a44039801645040028fcf228e15d401c858f036a001c8a3864d1a8500e6007914300fa002c8a080070a160774009803902ad02764408a510989010eab58fac80270004021859100263ab4255969e80270b9c0038013014e122c0028fcf000212a4289914722963ef403a9029013a032a053c00b00be02a40218591000a000428993690a9225cc2f6409d801e450c0f995cf01d5010e056800b2282010c814809d1d5a029c05485a516de2902054cead2282001c00191470c9a125454340a7800a3f3c00591410082001c001848b00ce1f0c45b84a9228e1934a2e409d8956010c814809d2262029c89682f51d364532053c0432052027489882e701063a6c8a682fb227e07e4994409d80020bb417482ef227e44b48a6808326a9010e0079143000a3f3ca4180131d5a0a1c7ad84ab2a25004e90b87c3015a002c0be91408017001c0028fcf0006002c021848b013a40a407d801329061fac93c80a7015a28048a391ed1d5a00d409185730f0217ca053c007013a40a400980051f9e03ec021848b001e450c28581dd00fa000c94992cb01ae44c44a28eac813b010c8f68ead229601be24f9147008f1694ac14043808e41cc040804303e603bc024c00f2286001c0028fcf0006000402c803501ae019c3de826b05ce4c22021c0051f9e000c81491ed1d5a00d406b80670f7a1fa40214047800e003c8a180051f9e17dc5d780ee8087520c009c5912b05003601a968725722782005c0051f9e06c40dc8fa51eb5001e0079143000a3f3c8a48049228e001c28291450016003475680352d0e1ef43f480132282128c9e6842f20520534a414013a29201240079143000e14148a2850d229a002c8a380051f9e003475680352d0e1f0c40b87bf10e61ef441380b10a0600042ba842b0896137c27284bd09763d6c5d7807f20e607dc4d580cb04be44b414791310362513cad490c8801b4524024800f2286001c28291450016451c0028fcf095647b48a08575001a16b49b487832a5a452c69d8d48801b00147e791470aea003c8a18003205203eca8980d91eb5002e8a38b6b1d5a47b40da9140800f01248a3800b16d63ab4003800901523d6a003c049228e002c5b58ead000e01248a381b50017004c8a6800d227e076c02491472292003c8a1807d000a3f3c000800b1d5a00d406b968702221efc3e182ed05ee1f2440b9131135601bc10d81f71eb6195c83982d3228a06cc3f089152281002e009914d001a44fc02491472292003c8a180051f9e0004053800b00860bb417b9131135648840fb90c920e603f40d9804723da452c8a0867b08562f0422788790fcd011e0028fcf2292004c8a68001001a44fc053800b00860bdc4d581f720e606cc07e81db0092451c8a280091226040c7ad400b8092451c8a4800f228600147e7805b001640a4023914500123d6c07a91410aea1384070404780b640a42d69147000a3f3cacd84ab26d24504a9685751365010e8a48013229a148c006913f03b601248a3800f228601f40028fcf000600043ea87db0fa61f243d8881100de3d6c03f8043008e06c40d9809d20e60afc0fb80cb060644c4211820f0642195c39c91e72289011e0ed800f228601f43ea87c90fa620440378f5b253a21d4001825926ce44c48a28e9b0962452c023914080df076c0028fcf000606e4004895304b20afc03791308027003489f81db0092451c007914300fa00147e782fb002645040858f5b00760344004813501de044602c8110826b00147e7810b1eb606e406880132282003489f82fb03b601248a39149001e450c03e848b026a3ab402c929d06fe4f3481441358916004c5bd410b802645040249147021604d40548eac826b000424d914509f63d12085c00d227e0bec0ed8049228e003c8a1807d000a3f3c0858ead00b200d406b8111a4e25a1a085c0130207450407ac4a72a25004e006913f05f6076c0249147001e450c03e80051f9e000c220857500723ab4009805b001640a406c8f5b0152038427091450b1e12ac4d940e1801e450c21580051f9e0104001844b10e221dc43787e5098a048c2fa81b10366492c83940d989ca4dda009c00f228601f40249147001a44fc0ed82fb00723ab40028fcf002602a47ad80d109ca02beb8887d48027003c8a1807d0092451c006913f03b60bec01c8ead0026029e06f80d101ba45147ad913100861e1a023c00f228610ac0028fcf0aea0104227844b0cf6137c19890c88027003c8a1807d03b60bec01c8ead085600147e785750082000c94e87d527e21f8c43a92a91022112c26f84e51eb6010c9ef93b703620afc12c93572262004ca499179225900e602c849501ae49c401c400d8092451c8a4800f228600147e7800103fa011c28a9461225a00348a080410aea10ac0538ead00b2125406b80390f7a))) (q (ReplayFast.packedGroup 6 0x102c5fb8a291919011e6718d7b17322a7c6dd89cb028a010c64683b308aa2ca410a8541040202243a886d31e41010e787885523a900f601e86ed1b6d00f63478a9f24fe36a43c08ce3007a5c4c62590a304d21a9c8d294fc807b2fdc01e92b5191900f6347878124fe59e42058a0c807300e43cf803c807f28ec11b8a48807b00e451983d1077a00f41e2824b220100f65f4803986520e441258a65077a459a019c3bd1a2e383c5da8ca91452304200ad0e326b9004e74b816b2121003e6af8a64801b009c1e4400ba0de200a004c9491b22001e00380091dfa0a0c895400985220a147534007a32e3b4c14590f4800b1054859400381760c0cb8f4001800e426c00684df0002450400484a3228a003c8a184e31eb63da4217804f0006002c756848b000a3f3c01a80db00ce1efc93c81b11e6641cc07e81230ae64fd4238400d8006002c7568009091600147e7803500024504251914501b6019c3e2889b001e450c282914b001a451c003909b0a6614d4324914903e2021a000c00d228e002424580051f9e002c7568035001e450c001857501c64514289914b0516432400087bf1f9a27447ad4001800a3f3c00691470aea000c0058ead001e450c2158009006a122c8a5828b2192001c84d800110e649e422584df09ca3d6cad481b1038a02ac9ab400d8012122c0058ead001e450c00184a9094a45148a5914101b65c1c270842b00f500260058ead001a45045b7801322920024006914100163ab4003909b0006005418992170f865c1c7e691451eb613f44864015801200348a080051f9e000c8a3941b0029004e004800d2282002c75680051f9e000c2d085a7228e162c0194009800a004c240843900724514021803d229200fc0044043801a45040058b6f1d5900f601c914500261204010800b1d5a000c000803d1f9a01247ad403d9482003c8a1850b007a00348a0842b000a3f3c0058ead006a000c3de87bf10de21cc22684c50cf218840318a90807b00e48a2800114a100e60079143001a450421580051f9e002c75680350006036c2489707041213843d687bd0f7e19e4437809100c624c44079148802700348a0800b1d5a003c8a180030a26147c8a2914909225c1c1048a410f7a185c4c1400d885e00342c884810016271c00080c92b0100360058ead000e426c0079143000a3f3c000914b001a45142899583002640a49b28f5b019e00e424f9147007e24348a484df0a16079c18983050fd641cc3fe8232807300147e780fb229601d40058ead00063f343de87e902965c2c0f3913f22924e244e340138c82452c03a800b1d5a001c84d81ed279a011c0378783002600e412f89c6807344fc8a4914d0d3e1e543c5866d051a0aec6bc40138a26452c03a800b000e027c84d400da29600147e7800b1d5a00d4003909b001e450c001850501b612740338a410f8a226c006902903da4f342d28225229219248a3400d8006002c756914b093a00147e7803501b6019c3de87e90f82149403a8007213600047468f1b03ce41cc8a4851f01463cb2005c0ff00d2451c01e9145001e450c0028fcf00064504020842b091a13842ba844b110621dc2fa88b7229634ec2f085dd0b22043a004d147000a16242da4007801600247ad80132282000400384df009e0284006842f0dea11b2003c00b00123d6c006800700b2025a003c0070016451432880df001e450c28581dd00fa000c01c806d0f66204499f4039801600247ad80132282013c0068007228a194406f800f2286142c0ee8005000600e48148043229a0bbc17a9131225a01e447b8739036214dc45f820a808710bcb1085a51ae900e60058007228a194406f81dd000600e4898805b0e7201e48a68043252a205499f4043800a3f3c0099141001a010a03cc2e7001600247ad800105ea44b4169832c80b700147e780fb00264504006800b00123d6c00391450ca2037c00791430a1607740018537112a226444b9295119e205ca4181491f7a082c107859106d2451c0d883f727d622b447b913f0a42307c347914d29da1e143854039800a3f3c0099141001a001c00591450ca2037c00791430a16077403e83c3229a00e429b8895252a010ea418591190500e600586028027003400580091eb6001c8a28651001e450c0018209012d0036003800b228a194406f800f2286142c0028fcf0006122c0069141008210ac27082090a663ab444a84ad10ea55bc8a3400d8916002c0048f5b000e451432881dd001e450c03e80051f9e000425284a7228e3ab402c800d029e06c483e400b807212a401c80130016450400381dd001e450c0028fcf0006010c04e805b1eb6034427288f300f21f2c3e38617252a09aca41805920523ab4289831303e6083202dc0390026003c8a180070a16077403e8001012616941899029242e016c05380b4813b00e400791430016450421580051f9e001c28580ad1eb6003c8a1850b0002024c189809d0fd502b621584e511e602a63b884c481274da40108513009313f41ff942e8087010c0079143001645042158007000a3f3c83985f71f5a2014442890909ca110c7ad8baf012d010e0028fcf001645040208007001e450c001804920e603f40d985f70086048a03cc4e513e101260008147001645040079143000a3f3c0018049018e07cc915902901f603647ad80a7000a) (q (ReplayFast.packedGroup 6 0x1b945ec91ef181a03f406c80ff16b64f1c6088bd9063619e49d886bf17ce1bbc92a806f17dd03f607e8c0b1d924f1c608925b081659e207ec0fd01ff1bb460440fd81fa2fbc07f80d900322bb4606866316b62f64353845a81ff303407f8b5a81fb3b246068b5b01fa3c3408140fd981a2d6c07e810381b203fe5c68bd881fb03f45e3843f16b503f6205949b0f221024069c40b068658cc9ec9618808308f43308337053e4b0486783a7108a20fc020883711da214c3a08e6b0da21b549b680d3036e139417d850d03c24a9207dc29f0d524b1c51b86a1107d03d69d596d3245903be5468389167d03a681c8ed102ca3f7a070c8232581036e18e8237104658a206ccc7301be03645e680db01c21e8c654927f192e1bb453180d104763282070c0db24aa038206ccc7301b61aa40778c2301d232843d18ca901be49fc3778c97190a1ddc07a8ca30efe1b9492a85b1194a298c023949101b219840a284490aaa228c44e88db109622a4341859704e618541bb9509129503d606f86ef190a036c93f8c970d1e197c35380f5008e3b542dc8a6281df5c4c07040db81be1bb406d40e384760c7c14c87591041036e63f8ca101c62f3406d8c730d52298c35f806501de1bdc5b640ef84760c6c665876881b731fc6508c85088a038c5e68c730d521afc11d868511be2094531806505320c7c18d80db194d03ae08e868081c731fc65086bf14c6038c07d80ef008e173c06f86ef190a551407586e5194903ee3548c7318fe0f1c07d95ff14c6085458280651d0a173407e40fb878e31fc65086bf0d52011c22380fb234503f6a8289ea81f70f1c19d89ad28f60d8a07ac0df14c6328c3768ca112861a9c92a8c9718461d7463f40ef92862702075c8e3109a011c61180d919461dd412e86930df631cc6118ca304ba1b2c15d8ca907521e746558791087a0fc464e83772e56298c0a28c9681b31b2c15d8ca90cc2011c3bf85b101b23b5463f927f192d03a637691f681c731cc070c7a31951037e8fb8c7281b71bc45b640d98f0219e42458a63008e173c06c877f008e111c53180db00ca1afc75292732229036e02384470b621aa453180db179a30c4a6440db808e111c2d88a6300ca1afc11c8b6d01b6015c3758117270a329206dc94b082e46ac9398ede81b331fc6508047088e1aa453182350b9a0d4c5e6835900ca1afca3d8eea81a30edc02340b58f4e157201dc03b008238f2057c1c51c3902b65798aea802717a405a960f0bd24fe406880130bd2009c9d380ad0dda08ec63340ad8bd2009c1e885e9015e31a410a86a9004e4e9c2b090912bf203643d48b4302323ec42c2960b026602b408286352aae184206cc5e9015e31a410a86a9212257e401393a70ac224a42f18d1719fa2c7408c818506ae3ec461d88470b0a04cc208880d215a068c2a081c12162139c37794d6802717a4013856101a21bb469a86f109da401c06c86a900261044534966507a2436c372952700661ea463d829f1709004e2f48561015e3a1c01383cd0d52092c80c80130176273c40190f706d62af44ca4013843201ac00940d981a21bc437685e9004e2992068c5e9280902d62f494050dde17a405a80cf8dca549a05ac0af0bc617a42d880b51b2e376c25f855901a2033c630812918224fe406c86fb0e32085c3678e090c2a23b43b9949b11fa0cdc65440d98f221e3c1f8840b0c2a32a48e88337118a2174378922d1769033e3908e17004e033c60840d18bd219843768e00819f0cd41d287770ab212fcb1293b911fe1bec30a884d1e121e5205ac5e30bd21ea467e879b0f5217a405a8be1004e34ca05ac7a9016a1b2c2fa85e9055e2c748e986f10dda34d44608b851a3e31ec476924e816b185c2ac879b0f5217d405785e30bd204640c286a91a6630ec4d783a118f6102ca4d840906be1e42058ce511ca502be72885e91ca502b62b0860d284657e4a0a40ab84e638da053cf571ebe09c4721404b8096013401b40a380524eb2050cfc104fe392a04fcf4b04fe38d201fc5c9007d02765329100812f0f441ca409381120b3c0df880d107101260e788e701d20122048c0bd00e5021e9db8a2680fb034406990a880f7012c08281c7026501e652187a9148d01be93f877f0b6256d403c8bd9008e300ca4888a300de236c6068f390de22eb203cc6e5181a1ea45e98bd518a2228c46d86f116a23ce2037c7a90f4e1b9460740698f52011a033c05508da17a469f405b852621a2027c6f11ed5011e671804717321bc4911404799c6011c62583a9009e323419c95f12d3236dc3d38dbd211a00f437287810efe36ec8ea866110ae358442186fb2d961e44598893317ee273c18092ad00e61d4454f80c11601013ea0887a71b7a1bb43d38dbd1b6e013c35f8d43007a41da027cdb704721e9c6de831b008e312c15f805b1b72019c46f94d5009d019e11c87a71b7a0c6c0238c4b07520afc43688251076212414a82c92b72095414d8bf70e26194c00c8a9f07e23af4594405b899e57ca023d223008e013e3728dba808f504402386a914525c4c5fb4047a4461b2c15f83b3191a504418d907716522a7c1008215139600f41d5840b0f261e446a18bf7026e102438f806502323e740768e48807b49fc37287811b5236ec1cf803d1b721c64378925b2a121bbc5cc8d5903fa338c0238c4b2e26) (ReplayFast.packedGroup 6 0x68e01383c7252209a4a00926c80cf005402280d9004e060452e80032d020d741e380c112ee219c99982190176273c936859f07e6317c62c831f0d7203a2028c35d03a5000e52e800300a2019c3f6816903a6009c52e83c7000609a4028806702d2011409e8193002a37c209ec0152b2a248c181879080cf009c1e38269008a00544a4886711d2248c8c987911e221c9c8b881d31be101460138a5d078e000c1348181008a0144098950503462522028ca5d06b6009c03380038302009c52e83c7008a216452e8027078e015c26081810306011c02280d90b620054028806324fe000c4998699053a227442587a718be3c3c6ec40038302009c52e804500a2018c93f83c700ae0d6c06080150356252423c8927024a04ac4db88671242000c542898d263645c430281ce80a3009c1e3805706b606040c1848b0262068c4a4813d2dd6159c02841a3804e0f1c00a89210b422632022c027008a1e020cac6ad0d7237ea022c027067a011403383ab067a012c0984191863e0c6c5d9404587560cf4087802703020eac0ca84c12dae35b419e80150322068c3af80452666085498993ef255e3c3400c85f912da2c84b3381a92a2e297c3d38d9483531d7c2fc8b21035d01160d1875f0756011400c85f9164206a40d7c02703020eac0ca833d00a106a62fc8e4100ae0d2c11f8439005d01463af843916ca481a022c1a30ebe064401381810756065426096d7067a005402283292b2a06a46e690e913fe0144131859d035506a63af8e411ada0cf48ee805706c251ba022c75f004e0eac0ca96d71ada011402b926d08721a7c2ce96212a2e12b43cb4045a1d227fc02880451269068e0c880270756130472096d7067a00543b2880314ba068c93f943303520d744db821503564b0c0c98a7709862cec18f8afd166a1ae4b7d41ab842a13048c98a7709862cec57e8b350d7205148118957205d06a61d5801500ae0b7c1d580270302130419e8a5d034649fca1996d7100611e425693c50f2e1e3c10a96d12401068e0c083ab067a1d945918130832b390419e85e50bd204c467b419189820cf40c085b1002a009c3c086650dea1d9400c855327820fc40c88183008d06461e087a717662d0453b831b023621ac21341818efe009a0bcc7a71c0d05c63d48cea82d325dc999415f802a0ec2049c0150681012e31c9106802b1bb40b48015004e29741e3877f0dca16c437882150306012ca84871924b6015c65b8b2f2d4207f408b835b1ef61a7c28f815f0b421d7c377863f2aae05fc25484ad0c22221c3a8818b0622464c59d8b1902ee08e4749809302f205c413f916c82f3285c3a9816e8127130c049818114d5019e93f894e8097009c52e83c704d21dfc0c186f10dca05a400a8cb702f2019c19e80372c06012c4c3417f8dde4dca033c7ed0de20054033894882f3009c52e83c704d21dfc0c181690de21b9400a817902623c2c0bf806710b225220bfc33d287200da0bcc02724fe06440138a5d078e09a40b482150de21b94376801504a6019c0c98177043e05fc4fc417782ee05e20c9c193032a426414290a0832b09cc13690a88327423c8458279212d064619e894e83070f1c92a85e5026105fe3538b3a82fb44bc13982711d8505e65078a31040a28e20bbcae5284e2b7a0b8cecd02d63aa4a338e9082d31bc401386e50efe006451f80150de2019c4a4802714ba0f1c789826880cf009c52e83c725f21d2c43e403d839a25dc997401594ba0d640af802714ba0d7401e86ef06b20f1c37286ed00ce1bc400c8d6f08a61eac1108171131a13ac2fe80150e322cb43a84067807a1bbc52e835d0a8a2c6c378923e807b2974013803d0dde0d64219877f0dda019a01ec215007a1bbc37895ae807b05dc0408169007a05e40b885412dae1bb437887ab034d00f60bb817d007a05c60fa8d70807b05dc37886ed0f56069c013845502ee05a437286f127fa05f452e83c70dde3c143768d6f09ae17d492a877f0b6249fc3c4835906ba253c25695090c2a00f40b8817f143628443198a1882e3542430a87190efe16c4372927f24aa05c456184c11ec61ea45178a6d0c6629ba0b8ca5f02e20606100820319a500f6a84861524aa49fc0c0818314be064401e87a91999064608d819104021ea47248fb90bfe3eda0c8cc2b12b2333a0c1d25509821ea45368a75089229aa0c0c17f144228642248a1682ff297c58687a9164905f68318d6d0dda1bc40d54179a0c635b40d491db003a1bc4376935c82ef05dc52e8359244e1b94378960282ef29741ac8027078e05a43bf927f129e12a438c925b27162cc20b8d00d1d1205947da416f966e29b20b4ca5d06b2057e0138a5d078e04c4b8293bf09061dfc2d0950882af01549ae415587ba31820a8c151069a59120a8cc3302a217a42f3804714b60edc62941518d5230fc619815118c6055462284450f6a036469a91f882ab3c3406c8c31258253ac4228c5d11b63c7cb678c5a82a31e74619414f8f4a01ba0a6c6f3077502be05781c52431052e012801b049105265dd84d6828f298409dc7a901b104d63ce899a826708ec1ab862d0eae211a091c7a5008d044611d9408821f3fb4b1e8176815f07ac057410b82ca1cfa081c3b5145100ee17894d6806b00d401d40ff870605c207ec16520ad01be5ec91ef0de201bc26d8c0e80df))))) (q (q (q (ReplayFast.packedGroup 6 0x28d2055c0ab0d4e1ab456740ab95961ae456a40a7975a00fc1018ae6813f029c04f828b0155030638895a7000d02561399616812739341398e4a80c302ec9764057830a0b2c0234051ab46269a021c11b00f100f63cd806e806b0474ab0402f8b8a1202013c96525ed0056b0c840b12c2526c0fb83bf0f21000e96380d88003005401380010dd2000c93f9433005e03040af804304d200d402886f5007a081c04a9192807b347467d8c391a461a9c6c940358dd2010c134806102be0054060802f030229741cf8001065206b44a4803d1cae49cc103868d0069010e030815f002a03040178181004e2974001927f03060e7c37480010b62015c1ad810f02421bd455380670cca024c4a4825500860a7444e87a9109633ec61c811318f1010e5ce8c4d19d636ac6e48043191d018600a80c1005e009c0c08a5d03061ba410a80df14ee464c030803c82430054013818114ba060c06086e9005e015c1ad810f000649fc00085b1024200640b8965b136e0a74451889d11da214c4e287a91c1a30e45c18c79067203d2090c057024a04ac1ad810f002a108437b89b7150a10e49038b2102e213a43d48cd91a3a30e4694837b18f103e6877913704e640b2072c303100d037e134805713fe098cb509400812b00bc37487ed00c20b94b1e803c812749ccb4481aa80c3005409e96d72b29014601786e9002a25dc999886704322524072963d05c900f64a48169032500be00087a5004e1ba452e800324fe50cc1ae802f007a005412283290346000402881ff0f2e0842028c015000208440138a5d000649fc01e8015005e091419481a3133e25dc10c86e928660d741ac8241048e0144b258061121e00043d48cfb18720514049406196160182049c01500a200f40138a5d005e091419481a306b20d74374800324fe50cc4c696d116a63b3c82e4051807a297400a802f048a0ca40d18215018229dc4cf403d830212b4001402f8302000c256802e806b348c68e8c39052e2e0a017ca5d06b20d740c08027000649fc0c186e9005e10cc4b68055006a1bdc78687ab26ba00f42b881990c0a263201ac02f004e060452e818306b225b437b80de805f000404a803500a2024c0138a5d042a090c11f800306b249fc4a7847703460d743749433002a2a3403a802f06c24bf434b879112461e5a028c0950dee009c52e8035042a02540c086e906b2000c93f894f021e068c1ae94330306005417182df0f2e267c7f48a25143a285c59d843d02dd00d604a802714ba1ba4001927f03460d74a198001006a014416e8797012500d652e835906ba009c3748181000649fca198095047e253c23b82432c9600bc58580f9021e1bdc3a381b1057e12a423c81a3000200541a6897710ce086490f931b019a03940cd891d13a600d404587cb0fc6048452f81911d9e061c6c686171b05064671d81651e4d061e35c8ecf1b16185c6c040958302009c52e86e906b2000c93f894f021e12a41ae8015012a037c00c805112ee263461e84cb25ad037e0138a5d0dd2000c93f80150652068c1ae943301bd02560c0802714ba1ba41ac800324fe253c00a87ab065211dc0d1835d2866060c03f804d150a15c404a80df842a1e5c48d899e812b01343d58a5d034601fc96f86e906b2043c1ae80150df200f404a8199151103063d28000808b25dc95740038dd22974098818100060cf46b5400380061ba452e8131030200542d0859d10b21e4c49196eb1291000e3748a5d026206041ac8d6a8003009cb898027018209a402280030302005468a8d0f14e630cc6888195075e09740008183008e037c031927f19e650cca7e40df80ca111cb5240c1808a000c0c085b1002a009c2608d151a1e1ae40608a5d03063fb40238d130cc2061c11a83591f42235446e88a501be33cc2f3806328f61734032880881bf005468a86b918661ddc2aa8ed529ce1ebc6698b1306723c3406f4187804e3fb46898c33075e005468a8d0f0d72015c08b835b13164e14031927f19e605142aa902f204618bc13887f5030d03060138781004e30cc00a8d151a1e1ae42d881830346011c02b811706b6043c689938500c649fc67981450eee155431788ab0b31011600181810b62009c3748a7318660ebc06087810cca23c40c1872b008e011412a926d04c65a2402b89bd13fe0a7493f8aa7113a33cc06c884b022705143bb837c808b030433280270f021ba40228181022604c43dd8b6506b22522089c0270182000c00a8d150dea2df418e81810f023dfc3328a73134a1ba4022927f0de6118425684a508ee12a44a4943319a6052480491e506ba297c08986c11d0503063748045000600541348d1518663444356825d0dea44f418e8b7c808b00540334003802a000c02280678dea0ca2022c0272e26000c0228181002a009c060806704d206a43c086f5032206ac4a4835d1d065a020d5c01524e61b9c0d58691048e1fbc03541ab802a4b3c8bb92988353019c0228003002a25dc10c80bb0dce45ca033c02703020114060800301b216c426087810306011c0d4806710b225dc10c8949131a02dc1ac8241048e16843b5890e8353009c478872b002a3dfc37a86650f0249b402b829d113a1e9c706885314aa317a033c0270f0221645748948800701140c08015004e29741e380c100065a04033885903460d7400a82df0f2d) (ReplayFast.packedGroup 6 0x50c0f1803b05461e4c6b1878f0b5e47c418795270df607e425f8295127e446488d807511d6192c2a0884311b22fc40918d3d222e275c69a80a50add0a8ea0286e527f21854111803b000211ec14993a70532549c25f82a32882235446f924310920ef497185fa854711ec3538292853b04740584299a7f20004100428d877a4b0209dc13b05190a262948208850f0a2402b8287011208ec0a0429780020f4214ad459097e00ea0cec28f2bb6504204ec19d002900e601c809c81af00e406b417b807205ea009c039002500ce01c8032852700e48e0428f80724d0a146c03918f50a2601c8d16850f00e466d427d80722f82135c0390d9109a601c8c3a84bf00e44b4420d8072309a105c20b041909662b0801484ab1d9c6b880ca849f508c00a424d93d21d92124c38707d23afa123c60b00290916ac5801484830da460d8c88847f084c79f42339bf61bb47034225888608220bfc02917150466aa6801481f739e42fb8ee281131aa41128cfb0dde02245bc82250de233ea044ccf3011208fc5ea4089869a08cc67a8bd5044a33ec3728cf90cc20afc679899d0496022400c8c7100821e6c07d8cfe811329bc1198cf5047a089467d82bf19e6333c58882152c2a022408c8fa902fe3cf211fc0010cd108ce3768cfb044b1e946794223a4aa19d2110c5e9096d086e289802e84330c6c18f8b92842f34d42a3421388b2119c6e741bf8baa0822098c1290261018e29582088097111c10440158096018c376918b002a5a3a025c0632d1e1bb46818015802a012a031c1bf00c5083e0238f6700dd082e10587050dfa38a2106ce190dfe386a105c6b51c41082643186ed0cf9081610a8b190002292c09b8e0d181a19e411d8fa904071bc4125420184764e9a0ffc349207507f60cc872483ef0d0c17c83b883eb24740b291cd01d10276125809c81fb03f477a41f3975a048a0f8c5f1117507be3d4805683db1ea46ee41e986ba1e020f3cd2d186e0ff463b41e5808e15547b394b7258d048e03792c101b103fe08c818880d301a402bc057024633aa02bc1e520ee00045e9823b0d52015c67386a701fe30b402b8ce70cbe41dc33f800111be50b45e940ffa8221aa4023805719ce5c4c5e9818511be21249608c6f20ea0d0c02b82bd08165864a4d877f01fe30bc1ce405780ae000483b405797a641dc02b81e7007233b20f3d25b081631bc35486ed19ca26643728e4519d21bc432e8b77008203ea02bd077185a1b9467486ef0de2015a0f2c6ed19c9015e02387a9008e4834536800117a60e9419a86cb06d20aec6768ccd16ee1bb467296cb047a211441f83a711da214c44680f524fe31bc66f801900ae2c3a0f1cb4d0ca90786000961c80731de4a0287a10f461bb4adf80392bb1050e90881570796162a020c1430081077e0a1841880db050c03641dd82860a220ecc143252d05ee0bd8e5283af2a8c18e831f170d04a6b89812883ab15a4332824c838f2f945ee41c5a06e34c20e0cd21264633ba0dec001082e22f402d41b7819202f444440e380de0004631404ba5fe1e6c99c40158cf21e14000801501c6122c0db824b036a180402541b58002496c3c081b5070e59e20dac77f2a1216840de404b838206dc3c28015036a071c188848b01c60004a1d916300961e041cf86e50792250c88a8343088e07120e3c1c106221e1400a8001180e1a94a2088df104a1aa414c806500f107060db8785002a000433c81d50d4a07045eb8b59049618040eb41c1800206dc3008781073e1e1400a81d50d4a070407186e5038e237c424848b069e0ccc025c04b287507560e08001180e07540db80010cf234145d3823d0496075e18d90f283ab1e1400a81b503831dfc0e0878501c6542438c87510b42222a0e0c78501c607040e5c7352a1107063c08785002a06d400081b70c020314071839f0396104c2078715038e235446f884b109207045e28c0717ae43545e541cb8f0a005424596c92875071e7d08df320f22ea20dac6a5036906f6a848719188506de3c286f101c506d66f387a91a09053e000967881c7038c0de806281c7018c07192ff0002053a071c01500c61aa403280150d6e038c0da4015837e0054031cdeb0f52342200ac6e525fe5a3437680630dde1bc4b0780151bca1ea46814015838e0004300925524fe000400a8c0117ea01bc0a08bec802b49543c0839f24fe00546808cf119c233440a0c14118a100563d48dd1008e2ae416581b718ae005406c41c79bd21ea468341c5972e36cc4f68c8a8383573461041bf8f4e06d20dec7a5157106de3d495411ba106d63d28d008367269c1ae9358835f58442f383ce8357464413f9136835309fc81341a385b256320ccc63529190656a1f83568323081c023418780020f220c2c6a72939035e5f98af501122d7a03ec0d700fa3d220c0c3832d2d057e08e80468287057c4d8814282e339b41c6415f800206f20a1c9a30f3a27ea06ac33d121500e63bc93f90f421de4a0280010ef22fc401c87a32b1e1b944d089a3000201bc15f80191a260364330804101f500e615f86790ef206c49ff80010496050c3778038815304745644003800601ba047c0d509c602a4047413d8f3628aa095d2750ef903760008f6a81af035c06e8ed0824b250c65f4121abee093a089c0792562051a087cb3b0d7229da06fcaa10472)) (q (ReplayFast.packedGroup 6 0x3c208800d0dde020c0198013287500ce00080870065020e0008d4b12861dec60b40358072004401186f10dda000412587810efe006c208800d131e0e1cb3980350b361e4a01ac0390022008c3bf8b3d0de21bb4000824b0036003c208800d010600ce35d894880471b9401c86a92a4e1bb463386f108ae04ec01181e280371bb4372800f002a00e400884110d520034000801b0de200cc3bf824b0b6249044b1832701da024c01a8069012e029408e80a322b60362052c1471476040c53a40a3a9961ea419b8c74812f32b456683d71bf900d600080970cce029405183372582211446d8035173628f49478b80806b41e401a8ad2814b03646898e0506aa2ec204bc23b012e0364023833700460c1c51c4097806a051c01187a9146100d63d48057006a25c2049c03900221dfc2d886e50002003c00a8411001a01bc60692510126082493f86bb121e1b72049d6f303dd00ce3788c6700721b94a9380010d5202da012d193151a00940ba81631cca09cc733402581260a2c7c5401b8dca006c09280390d52003400080330526319ca9386a70276439c9d3401b8036319c04b80a50e9e0092052c03900221044a8e402580360034012800d00263c0c6d293b4804b07c4104401b801a0342007c0390022104400680011e0a003c2b08929004a02e4376801b25c20c94b3980a5052e03463bf8083a4aa1794a1d401b801e1bbc041812500364a6a041c6f100720044208800f0ac20034b39800114d209d41e88033a4aa50ea00dc03900220004007801b0dca3c14354878d2b164c5426b89bb280e4f441c087490105006e01c800f002224a4012800d2e56006c3a885450501006e01c8011001e24a437686f12e561e4401280b90ac23c14208800d00024b84b3980a50702253a007c03900021b9437886ed0dde006ca938c67001e18c401987a9050e09f205bc13b03c6008c9d3400f80361bb437886e50f1e1d2401c80010d520a5c125800f006643ec32790fe803700e4008800d0f02006c1c080b7129e49fca7f40b7807200443c0801b07020034318894e80371bc437680390022006c01280b90dca1bbc006879125361d2c2db8da700021aa41ce8333016e01a4ada80d113ca0222068c7a9175a37540688abe816f000412580b700de30343d480891446015c0a08bd0816f02dc4a4862502d202c435389f9032502de1028949016300040b48086804b3c14208825480371bb43788039002210440068001004a006c05b82512b0206b2041c24b0f0200cc00791c880731bc400680830dda000434e81870f0200e414986a718cd0296125826e8107102c372949b08121e4400c80d280ff3aac75482c31c6d00460009679002100ee9088120804708f49608845107e23b4429833701e90046376800118ce0804633800d052626a400093a718ce1aa41d192c10419003637686f100221c643a88001001a009400d825100ea030c05b808500fe020c04080110dde152410f895b04be1dfc02287d9095e05dc2a1400d8022496c0e587190002092c006802326420c2c13a4023801a004438c86ef24b654240118751105e5692011c0010f02003c1258001077a3a5c104806501610036008925b2a121c643a88023036a319c0068387012e310a011cd55030d0046377925b07e2072ca84871900020c04052848b00761bb43bf927f0f02495437285b1073e3564596801127121bc4125802301ae1b4c09b95812cf203b44878369081639141c395f504a6062c26584a50246037c04f91931d2649340dc810b2562279c581412382461ea4067412380ae02242aa8579114e212451181231f92196c7d440d780020c041f880192b024b9c48781fd03a6062c08b80cf0f52015c51180890aaa06545ed822d17a1033e0378def01b1008e0008b2d06020fc4606802300325604973890f03fa074c0c581171bde0364051c7a918ed008e10295d080231c64052803b24aa1bb434780010e72020c00d802300fe021403a83510272592c48f8fcb1fde3fe47ec8011058a08740d0403b831a029438c863b00021bc437286ef0dda1c6492d95092712319c18081cb033218d4970824b001e4b9c01d8253077a549c3a383d1115d00ee00083bd0e325caca9386ef24b6557c20580a300760034a9f90fb1e9e05ec273970901ad029692d83010622072ca848209014a1bb406781990c6a0c8c0da86e50dde000463383bd001e549c01d844528fa237c41d8849274e078cae592c1059e045c09d954d2b41033e37681cb2a12033c31f81b5012e319a067c51f2a1102960da818c812f4fe4a028001274e025c11e819c812f50143729527280a4fe4067845500024e9c0528209077a050c3d486bf2dea53ac04b815482874fe400083bd280a033c22a93a7014a082435f96f529d609a404bc3330d8e025c92d822904c9033ea0280cf02764fe400093a7280a050c149925b07e2088c42b88430519088e9fc8001274e04ec19b922d197e078a0a1d3f900024e9c19b80a504121a941de94ea814b0a64a0293f900024e9c23d82930cbe029400a87552e5618c494d95270df60fc40a1813b066e0f6414f819d8de2078a0a1d52727f200049d3955f0dde0dbc0ce95a0814b19d4052941108f60a4c32f93f900024e9c14c828f0d060a74ab240a58bea11ec14993f900024e9ca0282990cf2004c092855f0446) (q (ReplayFast.packedGroup 6 0x21412a86f50dd61bdc01d878107920384351824508fa483c13540e18a8e00340c880e10e5a3bd477e8ea50346071a070c06501ab1ea453f4023825e04b40708de1022e008c0d3800d00e201941038be3170e31f411b80ff0dda075c698815501a903fe5f18b87046e092c69081a11d49008e008825524aa1aa4006817b00ca06243fa884101fe1ea45f1802318f903fe5b892c716c10386070801881531ea4006cf6b0dda380c0d08f6b0dda380c054800d016f1bbc6cc40a9815209540f4806f0cee3dac3768e03159205ec08880b700ca1fd406c8d35168a28ac07f40a983d201bc7b586ed1c06011c0548132816f1bb470180b70dca38420f4c129000a016c06d894b159206360328ede82f7063455b817b159106360c681bf1bb9076683680091d91075612a8204834f495400841338d52012c09941a38476082a029c053177d057e8608ef502d6415a050c15f00dd025658b80950141002e0058010832306940aa81fc831f095410d411b825601cc08d416fa2463a7c0ce911282cf3b9413f828b0522456488992cd23190496786821681f704940a980fb02ce06741298e7a82cf46d42fb907e81f706b40cf80fa82a7054c0d6819f1dd1054e779819d237504961148ae1036a097a08dd1bb2396067477940dd84760eda06dc00100b6105a039c0731b462b22039c62105190016a2595130252000402d841702621734a09950500e201cc4f7894104aa007c00e80bb0172098c0d383650ec61f5cb3280db1e6a278c50781670009036e12d895115f22d8c08d85d881a707a400840c180ae06440b7405b8252021c19e826902620a4c12a805b006e034c06e80c1024a464c06d819100ad04961348131043e167419e8b6500b600dc9df8e41025200049cd89b72956528c60f8482822b0b54b2a40c184d204c419e821f16ca016c9df82930252021c72080010dce19941139529018103761348131067a087c5b280d300b600dc9df8255052604a40438e411292464c0418231203a05bc06d86ed051e23a424140db935a2cec0d0804b04f63baa069c05b006e0cf409480d300fb070c10a405b80220cf41348131277e39041ae80db048601f402d818f2789016e0948087067a000434f866d083a02ec02d80dd0ea21bbc417407d867a09a409893bf1c82036c8f2835d048616441498129000238e404384832a524ef40648503183e4c4c985875107ce1e5c4ae82db015644f48c49039133e01f40ec40db84d20d740988293067a04a40008e39010e15ac08a819b042a036c05e85130a42307c02d87510f2e267c2cf8a770f4a0fe206dc269026200a419e93bf1c8200748ba835d02a604a40008e390ad6045406d8483024a4f14332866d03aa16bc2d88297052a068c04b8653105e1bbc0f841a3803a068a14bc12905a2020a14ac131067a04a40008e390ad604540cd821501b6095414980870ea21e5c4cf814302de2cec58c8557009657b2134c7810021099e13496028487090c1334293aa0a173401b428f8cca5a243b285831acd0a3630c8aac850f1e7455b40c1842a464c0608a2b056627e213ec01124aa1bb42a340858102021213ac07100ca3b12137d20f048d082612a8208848b095412c906f010225fc122426b80ee091e12c82468037055400d422b847208aa0acc3810f25040eaba96e914cd005608196910029043671c810d02b109a615b965684bf420c8e585f7238909564a1801084a73bb42fb8ef284a336746324203a17e42e42fb906883ff080c4e24085810a040a070d65b01ae096408181ff0aee03848434249820a595a116d6ad02ba04343b2422ba35e0dd2114cefb1dde39f2005d62b08b2119c22e89430cca01d424090ab0192002a111d62b0021087e3bf801082872cec0a18a76843b00443c0877f03060f22106c0111286560a104c131127908163ce80888407002487242018f361e7468741fd8342386a0f8c8bd183e153a0f1c45d08c5072e12c858881eb03d408541b9891609aa0dac491041106b624e820880cb019410441a58d6608220d0c6bf0411067e2478208833b125c10441998b9e08220c9c52f041106362e1820882f716ec10441638b8e08220aac6c50411050e35b8208827717d42b841258bea190a091c5f524bd005630680148217183c00a41038c220052080c613002903d6268801481c3134c00a40df8c0a005206dc1a50029035e0cf801480a30d74028408f8a0a023a06ac6a901c1034e000928681a30e0c12440b78d52439a052c0090201028e3548a08812f0004583409380121b8a043c00101a9020e000886880d700241f640398d524aca01ac6a91e0d00ce376806680471aa481f401b8d52036a008d3f900125012007c7a91c150036222820880131bb400082030012003c01c801100461e043bf801b08220034043400f80461bb400d800102d2003c0198b3b032500ce3f6941324aa289a007c03900221044006800e801300e400886ed00361b94208800d00021bc4129824b012600d401980090fda01ac0c9800f801e59ca035c17713f21a9c10f400f8072004401187810efe003c0069001070e007c3c9806b0b36243a004c01b0ea21bec01187810efe00344a480830011024e01c8011004600343c0801b0efe10440b48087929259cc041c22b0ebe2b02019c0390022008c37680010de2092c3bf801b0dca) (ReplayFast.packedGroup 6 0x179c0084055806e09a48238e9f1d960a1477a4037802209a492a8059006e0d7402a40378dda00dc77a8e9f050a019c76540378dda4a6496187ed00ea0d340008129010e00dc93286f52c7a075c8c2916b21de4f247b74075a53202ecb0f96e70212041c962405980b206fc86891231d3e09e40f4405980224954376826906ba1bd41948f972c3e04b2019c011004e09a402f803300b201d4068835d01da495409b40ed80220b74134835d01da0144b3585e9203e12da076c0110dda49541ae8867259103460df81a280eb004402c803300be009c134832925f24c2c00486ed24fe087c2f48a8b0c8a2cb40d980750dba214203ac01104d217a459681b3037e061a02cc03301da06aa019c01101da009c1348059006603c4094838307160e1c81a8173230a05ac2f490a7026e07240e181b127d23dbc83d83e901a245ac150807481a30b3406840f1a32209a41e4835d051643ba019c01100b2017c013826905fe04cc0a792d1259a0f240169257069a00cc04381cb096e17a40d7817b006e252cadd958101e21ea40af81c102cd072e2c195bb182504ce02f802704d204a41c18133039609a4013805f00b204a4099838b05fe12dc34d8d390022009c2f4946d00be5604078815f0516061e810816b212504ce00882ff03bd016600880ed00be009c0c382ff026604a402c81dfa7ee099480f82212dcd0166134802702660e1c130805929d21e4202cc0110d1e009c0768187026609a41c3812905fe01647b587390dda49fc8238da70de2560401f80cd106a442489281df224107c609481cba03e4d2a099c1330021061e00881870267053c0e3826906ba021c12d84170265071eb3c8010830f46441348129051601d603a90ee82e7463c0b9903481db09dc0764161830e09a2076c0ed02c1064617c8a5882c30a44141912281db009c148826906ba457c03ad04700ab1bd497240279fea009c02a86ed038e3f7403a8e5b04fe0a2c7e98fc905fe092c094926c80eb009c7fa81c71fba4c2c97c807501da4c447e9827324423f2202ac0271fea0ca410240279fea08140088161029e015491986f1040e3fd403a8033004e45c47dc81d3021d058637881911fea071c0f88fdd03fa02ae37b81d30132510a02ac6f11fea02ac0e38fdd124201541039559039502ae3788161040e3fd403a81fb1fba00cc07280272b2a02aa0fdc1c71fe9058602a82070396164413481fb02c1015610381cb0b223fd413481c71fba248402a8161891200ac1c2816080ab3fd40e38fdd00663fcc0e580551f2a164c7f884ad03e202ae09580aa840f3fd44748205838e3f720fec21514563ee20c8c191006e0d3434386ed0f361bc41258bad1f91072e008805524fe0814008805524fe3fd40e38fdd0066072c7f981fd0112071c7ee86371f72081c6ea8ddd0d7200246ec41fd955e2adc35c80091565072e0088055039649fc04480091fea071c33980111fba015493f800903fa2cb437892f883fb02247dc8207050d072e0088ff500aa071c7ee8033039607c47dc864d1fe2179c0448207155e1ae455941f1838e219c7ee41cb83961a9c35c8e0708f637620e5cdd51bfe1ab423d8dfa838f09e414882851fa6396c09f8fc8837b49fc00841918022495402acff503223f7402a8feb033a250472d405583223f7401989451cb606f402a828b1f9106f621795bb08d906461428fc903223fac1488e711cb506460ce85cd1cb503f60aa8bdf03421bb45ed40f9837e03e4891827921a1035e134835d039500de3cd878500de04a409780d701fa06f420b8191006d06f60bd9109229e09cc8d6417b8252044420b910902f626fc0e341118252021a07ec0d7025203f4937813f259a3b6c8c28291235903f606b81290f0a06f407e8417022106f693b9221117a453c8c28279235903f606b812901fa06f4088d14f1db609fc8d640fd84d21e1409483591c720d7406b859f01fa025c18792fb0ea204ac5628a73063e06ac76540fd8f0a09a42cf8129183e22f41ac8e3906ba53ec095880a81af004408881290f0a09a41f881f106b20d740fe82091c72566410585e707f212b40958215262607ac59680af1e1a035c5538955123a25b407e8ecf08be188452f8d7e841745748e3827f04f23bc4910918e84131e14094894a83fb04a48d3894a83e30fc409481f12c7a194c4a541f18252252c01b81bf21a2448c13c827f21de4b0c74f41bf837e457c14582851d6607a696180f8837f09cc138826d1dea4b0c8c8419184d20d740c881bf1db6072e88492c3038f461414291ac837f0644134835d0252105c45e808725323acc74f82731de90646134835d025204cc20b80870322068e868827f22450646138828b22bd05ee76d8133a2120a2c8d6412fa7c60042096ceb31d9609e477a411182521e1402d80db000a252c76d8065101503fe243848304aa4df2070c199037e011a06ac2071d1502760c98d76802b00540d38259013a01c42c3409d802209542f48023013a093cb05920f26e2091a04ec0110bd201c612a945304dd008e0988268802b00440278023039617a41048015001a093c93980d500ca1ea407f40158022072c2f482590412093c04286ed283e437423381e303ae0ca403883c904261b9c3b28015013a0aa2038c6a904ea14b48be4023804600440968259043e17a403886f1025e)))) (q (q (ReplayFast.packedGroup 6 0xc342ce934a808704a400086650dda1b9c399965b0d3e49b4252868c807709a437680398792006c7b540258d525a4a00dc21f04d2006c02c85a1164605645b2401b8036013400d801300e2006c2c28013007649cc2208043004a5ba4979402584d20024094840b070e0e244a4832910ce02ac8c9802514ee493401c8b3a8087006c2bf803b24e60024373846708b2010c109906f2cee19ac800806b129223a4aba80928087006c00481e3002649cc04080c300ea04ca01dc269003604a402f857f007608fc79f80bf010a0e04021405f8036013625285ec80370024094805f0026029c03083290036065c0458f9724c251b4792913b019204a4125806702961bcc00980090652006c7cb946d08a6219454480cd0d1e02c40c58235123a0284026879307e203f4070404d8d5204a40098f9728da0024194801b01622474229818b04961b9c93081490cf208d40d884eb03c200c402689d3011e01e40a390cf12720a7c706408f8026297c07c808d0f96234c047895f043204745e8408f81d21ea40dc8bd118da028c66b408b80be01840048329095a03244a4401b8252085409b801b02ee28d47df8faf013a0a147d4406180c20294205949b081254c43c8804301be07da030c6a900be004c2d881290116023c11a8095018204049268061032a079406c40618252018204ac08f0116002416f812900be004c09b8215012a02767df911f1f5e04fc13c8faa811f017c0098129011604dc10a86f5011e025404e809f1f5e3ea41428fbe813f0024094924d021e3e0459d409d80120394aca40958252002404e408f825204dc10a80090192464c04a80c114ee49343d3913481170afc053805f00260024094836903621bdc05a808f0192252449080e501ae45c4066809f149e022c43385d103a61f2c3e391930dd6073c08b937d0f82206c42f886f0e8e5acc0c58105006644ec091868f019e03fc081906b21c224c486f4103a02a3a4417590cc81ff1e141b4817d20d603fc0ed82f3084a100a07fd15505163aba067c6a9014e00cc00480c91292219c8c9812907e2196c06740c984d20e1c6d38790811f002416f8269046a017c00980b502520b8c37a92c900a20eec97d8977265e44ec0c5808f27ce1e3c3c9954907e203fc48e408f82520024047891d014203240048340814304a405084c081ff04a407080a101fb0024064c0c903dd038635481290225032608e8d50816b04a43f68169144d029e254805e80c3493405a8af280bf00242f6805f0a8e01844b9936880c300240308ffb0a8e17b40948581011e263c0a69368811f09a405d967280bf09a4abd85ed001204a4907943b2466012c2408a0b005a10a42b183810706017c08b803301922524194892122e20afc37b8043013e14b4527808f00ca3a749dd8eb080bf50ec0258f610901012e394851f0f1d010e08187928037017c00d8043057e04dc10a80e100121bb4125831b00963ea411b8ec880970afc053804a81c30c6c15f8329042a3ebc3d388e080bf006c02182bf026e01e411b831b042a012c37683291be23eba025c215057e092c7e28fa9065200243ce8a2a8037010c02b801b142629cc3548079046e065404481bd0d5208dc1ab8847114a058c07f8a750dda37da00dc6a900ae010c09b805f046e0d5c42387b7114a25e404481bd00ca03840c48f4d2bbe012c3ad8b3b0dda006c470405f857e1aa410a806f249a172c7df80fd037a0224a67879b114e2f8c3fc800903120ca402f911e8087010c05ac0b5001204d2080c089126e585435e40f58c3618844a5810101ea4c041f74133a41e4fac098c0fb021504360fc810d082d04263ce90f8820f00243d4817881ff012c2be40ad82c23daa021caf3015a010c02b40f996aa04745c740f1917a4ab2073c0c72cad035e072832e81ab1b841448193164d02762eb820e807300e40a340878482306c62440558bde07ca029c09d001900fe30b8621001900ce10f8269006600fc12a81310792015401395050b0a16047c480bb00a61d84b11808701933e8c090405384aa483ca288a0b0eca4dc406180c7048e1a8c12480fa807f09a40198027019200fc1ad843300a50326019821f0bda0154013859d01aa09a4a82835d06b605bc9a580c881ab09a41e48033043e17b402a80272a0a167405d808700a2269c0839676819308d40df40bb87064d2a02ac21f04d2009c019944900aa120c06480bd2a521e3cac08a44810f06fc0b74055a86a54140158021087610bc9df843906b60f2409c80ff2a5e091c063812301f500fe9be8052806f015c025822519a900ce0d3803f004e00cc02a803704d201440df8e9e80ab00fc0138033006e09a4961805101f100fe0138033006e09a401f9299258602ec0d380552c3e0f24b738109020e0e1c0c8826480ab09a43f692c32532411c0008129010e4994b1e80d705ca2d8c5b482391aa500fe0138033034e00dc13490471d3e015417f8ef5007e0004094808725a2200c20b802d03963b6c772867b16d100fe0e3826901e20bfc8238e9f04c204dc01f94e901aa039c8b8807b03921f6206ac26907063bd48238e9f03e23b9433d8132807f49045d6803f01aa288a099c6f70de21bac3a396b306da3b046cd40f185fe569c13281292dcd00460a8801081db060c00840d18db6004203acb750021019e478801080b3) (q (ReplayFast.packedGroup 6 0xc0d38023033600ca01ec255034e008c001803380660d0c0e34033802a087cb2d8013001a09342c28d5d2b0d005612a81a710b6069c0018d3504aa008c398401384aa006410f80130101003612a8763043e004c00680190fe1003610f801300ea00540c78015001a095412c807d14ce087c009856504461d8c9078a0b01ce04c200ac00d04aa096403e8a67043e1604009822300063c3469a81251e4a046c296805300da1864030803f00c63762006c21f0026544c2c081d304aa01d4017821f00260242005c7a51865000e03e81a7043a00540058003006620fc454821f0b62003401e82550b2a251a019c12900aa1bcc13e4003843a002c01e800300660124094818e8093531404d81cd03a609f4915809902fe048a019c00b01e64c4c1ff4003802a08740948117000620fc454821f0b62003401e85950065002e005803d843e00ee12c8255241e01dc123400b84aa002c00c8080806700540ea800c801709545338015001a075401f8033043a2bc400a800d01b2095410f82230b0a00ec01f807301120fd403381a1007a002c6ea403b95e204a403780d9066e299c00693eb115a01e401d82ad01120fd4430403d834206940aa8232807716c42ac876f27d622b403c85950a421a7c59988aa806700cc01d91ca806700cc01dd57b02a500ce8e181b50079005610e812904aa020c00a8a670066012401d8085027a01ea042c03f0c3201cc0448c9b180a06ec59c407ba17e430c0cf90b4807704a412a9591027a144c9b48c290af600ec827899e8093083410f821d15e215fc04180150066095453381290e6200bc0618521206601e46a381210db900ce0198255002a020c2899369005601240918aff0dde48aa019c21d043e504c12a801514ce04a40428087022e16142c08127006604c4144812300f6031405c80c70a02121cac0806100f2054c7ba4087843a095400a80831f0e121424080c7055a07348ef812301660d1c1ce408584aa483a03bc51f2de201da041c01904aa02069898486802b1e6c00a406d82a62a32016c021005a010e3cd816c805b1e7410086fb006a087c03a86e5005a015c3cd8d1301b21bbc3788cd316fa1124115403580b6044410f86e50d3e12a43388751022a020a016c79d2b8900a63cc879d187100863ce87050e02008453d86e514f1008601a868f145a00b40e3808100ae00d40cc8065034a1c243478ef928923bec3c58edf0086008401493bf16ce120c9de93131dea019c747806d026e20440d893a4810300d4380868f0df60954040808514f5020601a82550d1e1bec0408085850206dc24340818d1e00d40d28255011201943808d150c36511c01ed57b1df500d60168701006a1e6c68a4035834e1bbc10f85b10dda015c3cd8d0f00de29cc669865f0d4e03aa016c02d02525712016c7050e021a3c3c283690f3a00f4016805b01b6001401a825d034a020437281e681034554ad3959f0cdd00d6002836901b6016c0d28a7b038a0632016c03d0f3a1c143808785005a34a404081c518f200d442688d70dce347437590791705020653d8369067a044471c825d01021a9c3738d1c810340bc0a2808904aa016402b91610b963452016c03d0f3a0da438287850dda06f404486e514f2346c0a2865f04ba1a9c016833d022238e4817402d86d21e1463b81e7067200b201ec081007900b63b6802d109e239434a4081869a01fe1b481c680fb006c0b04079817609a2028c05104d1000e354800280831aa4020407581da09a2035c18104d1019e077826880bb32c4134404f8d523bfa026c6a9132d01163548f4c80870e1c134403b870609a201cc6a906ad00b6354837880530e241344021870209a200fc12901b5006600f86ef003201147b5401f843e243400cc01f007200ec00c812904964bec920821512921fb496c933303d6074200fc03925f6490400c8261003653a4522401984d2087c97d8215079203b4b2d801904c649b400f8029005a19c419f86af06ca01f45b282690792000498989550276042caab8f6a803309a410f83c9000203c410a965b25f600e492081b1262600ec00c8067008606f44aa8e3f009e01f40f580af1e5a4ccc066802100ba1ccc23b804c80bb0c349bd92de804309a415c83c900020084018804d0e661be426f89d30b3e02345b1825b0f8e017c0968ee100fe01740ee8ecf1df5017e48e81f502ca0a440d4404d84d20f240009557094a01342cf404f84d2087c02181bd1c7e0f24000931312aa019c10a92fb00724904027929f23f9013e13483c92cb6017c23b804e80bf0c3434f89b715ae227c1d681d0809f09a41e480ed00021ccc34b86ef2aae0dc4085804f01a22522021c26900ce087c10a92fb00720f2400c800101da4c4c01d802313de11fc02f80430e661bbcaab84691ae604c2021c269004611fc4f7821f042a596c0768001262600ec34f8d73136e5284021813080bf09a410f83c9004611fc989800113de03b401d878900fa02bc02f86ef1ed5017e23484d700bd019e37280ac8033006404b866d0dae1a7a027c59d027500e601c8001009d0186b5186191b0d00e6378803904d1017e20b804d00be01840cf81b51dbd018676d819d2359017e8d48ed9035a46aa026c50104b6297c0434043845e074201dc6650dda087c10a92fb262600ec00081290086008c37387330d3e) (ReplayFast.packedGroup 5 0x16e44284017802e00043394017802e29ca002c0270006087c02c80130012007c018803d007600640448129005a1dbc2aa879b1a1e30cc0a280051a221b946898661008a044402e80351cea399c38e827904e6025c73494691cc901164a580d906721ee4027403d8f3a00c601381ff0006087c009800900b200c40448d190076002437886ef0dca2e1c66e8d2d0472050201bc6ef19b900c60068003043e004c004805903da004c377801f01ba076409487a901c6155400980091b32524444e88a9003e1ddc0a28598803f004c00481091bc1001634786a704ba3bf4b038eb8800700c400986ed008a016c00280010252007c5b4825b000606840328eeb0dde00f200fc6ed003e1bbc01b401f808a1bb400f80050dde00f476c91ab00ca068453a4045804e0064018c013001200c2001c00302e100de00180368083000c028403f8006011a01ec00308d100ee00180568073000c5544033800636ba018c79d0151006600c86ef0025009639c80128033004c378800303fe01f402b8019089207043cd8cd28033087c37285b1004a000c689800b1a2200644d0805703b22df411e8045009a095c08b80411626046406c40258006015c0ec879b170e29fc11e80248017002c00dc02703fd002e005800c8023000c83b400b801600440ec8031023a3782008c1d900620474084400b83b200c408f811d0d4e01fc004801b03b208ec12880110012002c108403183b206140ec823b11be212401c402f8f3a30d2013c6ed0025008e094810c802f000c02b85b90111005648e80d31291004e03e8f6a8017006c3d3800a801b01a4001c01504aa069c0118003001a004c06384812902071a009c00d005e004c2c680150de6000c37b815708ca09540d38023006615ec01e92f3018602f45fc964f24c64d2c4a44013805e00540d3800d000609542c692f3085e030c00990ab08ce593c9a54013802a087c0d3800d005e163412a92f3017a498c019907d009610bc0388967241e00f401d801300060f4c2b9964308da056cb2b8031007e080c013812b0286005c0399088807f00bc01981a7002614b406a8a8d035a38ca01ec03b007a1bbc376802f002a069c009800d0b1a1bc4b21935f17fe00fc3a8871b0e3a03dc065403f802a069c372803300061d2c01f92bb04ce01c201fc06b25a100f63778033007a1bc4a77403d805e00342c6403b84aa069c0118033031d00be0178255034e008c019960b241e12049b88247018e0922017c1a704aa008c019802f04aa069c01180332c1602f4a06936904aa00540d380230066087cb058585241e012c9b880fb007500ce0098033039a049c01e403384aa))) (q (ReplayFast.packedGroup 4 0xa2c0a040078f3a000c08480010026002c094801b0dca002410f85b1037a00ec044876f0aaa1e6c6198d130cc2011401a871d012e0a6c57788eb11425244aee4001800e010c000400b804e04a4016400780020424013800b0252000400780070d4e00ba003c003004e0014000800f000e06f4005812900421e1400887890046584471f805d02ba5ab49cb9061003a00ac1169231002e05d486290b3002a430a00bc00b025200843c28ff91fce3fdc00ac0f50d5500460018027000a00440058021037a005c0128271002a2a34020916c802b000c0058011037a005c01092fb002a03a43789240802b009c08b8041002a1d2c3884025a2ca1d2c89e401782520014188829104ee005408b817500be38fc8504011801604a4014400f8006009c005812900021db40108785037a001c12e879d007602243cd8555028a343c32f86a7263a011481783331c71001e005812900020084ad3959f2c0e001a000c01b004a003c0058011000600040de8017006200e42d98ab68063172c2df80328023000c007800b00021a9c32f8011007634c40de86ef01123b5466e4011801e1ea400580011c2a003c00580010d4e197c3778011000606f46ee8ed51b31003e0188001001e349a018c0270032041c007401f8f520062002c12f0009005e000803f002e) (q (ReplayFast.packedGroup 2 0x76400d8013001206f40028ac9007e03746ee4005804e007c000c00300261b9400481bd000e000401d80891a5a346400280368003000c0038129069a006c00080130dca002410f85b1037a00343d48ac901c6377470884a10aaa198402280350df61c7404b829b15de23ac4509491016d001600d80051ad2) (ReplayFast.packedGroup 0 0x60004256821e8003009c00080190f3a009c00180010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37609 : (runProg 6 (evenMask 217) (s37609,get4 s37609 0) p37609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h96 h99 h112 h116 h118 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s37609 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,(R Z7186 u116 116),(R u1 Z3 1)⟩,⟨Z770,Z4683,Z770,Z770⟩,⟨Z1577,Z5382,Z1577,Z1577⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5841 u112 112),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3663,(R Z7375 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z981 20),(R Z4838 u76 76),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5530,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R Z2584 u58 58),Z6780,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z405 1),Z3837,(R Z7529 u116 116),(R u1 Z405 1)⟩,⟨(R u71 Z1163 71),(R Z4966 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1972 u110 110),(R (R Z5625 u96 96) u112 112),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2830,Z6885,Z2830,Z2830⟩⟩,⟨⟨Z564,Z4364,(R Z7695 u116 116),Z564⟩,⟨Z1368,(R Z5243 u96 96),Z1368,Z1368⟩,⟨Z2166,Z5719,Z2166,Z2166⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z7026,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3509,Z7210,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4745 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1612,Z5423,Z1612,Z1612⟩,⟨Z2413,Z5857,Z2413,Z2413⟩⟩,⟨⟨Z296,Z3710,(R Z7421 u116 116),Z296⟩,⟨Z1044,(R Z4862 u76 76),Z1044,Z1044⟩,⟨Z1844,(R Z5566 u112 112),Z1844,Z1844⟩,⟨Z2667,Z6802,Z2667,Z2667⟩⟩,⟨⟨Z461,(R Z3992 u76 76),Z7558,Z461⟩,⟨Z1206,(R Z4995 u112 112),Z1206,Z1206⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5642 u96 96),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2860,Z6902,Z2860,Z2860⟩⟩,⟨⟨Z637,(R (R Z4441 u96 96) u112 112),Z7744,Z637⟩,⟨Z1395,(R Z5278 u112 112),Z1395,Z1395⟩,⟨(R u99 Z2220 99),Z5748,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7056,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R Z7255 u116 116),(R u1 Z44 1)⟩,⟨Z899,(R Z4782 u76 76),Z899,Z899⟩,⟨Z1712,Z5448,Z1712,Z1712⟩,⟨(R Z2450 u112 112),Z6726,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u71 Z325 71),Z3738,(R Z7481 u116 116),(R u71 Z325 71)⟩,⟨Z1077,(R (R Z4884 u76 76) u112 112),Z1077,Z1077⟩,⟨Z1885,(R Z5592 u96 96),Z1885,Z1885⟩,⟨Z2683,Z6824,Z2683,Z2683⟩⟩,⟨⟨Z496,Z4076,Z7589,Z496⟩,⟨(R u121 Z1271 121),(R Z5039 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2062,Z5663,Z2062,Z2062⟩,⟨(R u64 Z2887 64),Z6934,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4539,(R Z7813 u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨(R u20 Z1411 20),(R Z5314 u96 96),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2250,(R Z5773 u112 112),Z2250,Z2250⟩,⟨Z3353,Z7082,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3608,Z7294,(R u20 Z155 20)⟩,⟨Z958,(R (R Z4813 u76 76) u96 96),Z958,Z958⟩,⟨Z1754,(R Z5492 u112 112),Z1754,Z1754⟩,⟨(R u57 Z2512 57),(R Z6746 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3784,Z7506,(R u7 Z344 7)⟩,⟨(R u118 Z1118 118),Z4925,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z1925,(R Z5609 u96 96),Z1925,Z1925⟩,⟨Z2764,Z6855,Z2764,Z2764⟩⟩,⟨⟨(R Z545 u67 67),Z4231,(R Z7628 u116 116),(R Z545 u67 67)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5207,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u121 Z2115 121),(R Z5690 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),Z6973,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4635,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,(R Z5350 u96 96),Z1485,Z1485⟩,⟨Z2268,Z5814,Z2268,Z2268⟩,⟨Z3413,Z7128,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3454,Z7192,(R u1 Z7 1)⟩,⟨Z779,Z4716,Z779,Z779⟩,⟨Z1591,(R Z5397 u112 112),Z1591,Z1591⟩,⟨Z2339,(R Z5845 u112 112),Z2339,Z2339⟩⟩,⟨⟨Z267,Z3674,(R Z7395 u116 116),Z267⟩,⟨(R u20 Z985 20),(R Z4843 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5541,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2596,Z6785,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z422 65),Z3854,Z7534,(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),Z4978,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),(R Z5629 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2843,Z6889,Z2843,Z2843⟩⟩,⟨⟨Z572,(R Z4396 u112 112),(R Z7703 u116 116),Z572⟩,⟨Z1373,Z5249,Z1373,Z1373⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5725 u112 112),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u64 Z3221 64),Z7038,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,Z7217,(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4749 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R Z5431 u96 96),Z1659,Z1659⟩,⟨Z2425,Z5861,Z2425,Z2425⟩⟩,⟨⟨(R u7 Z303 7),Z3716,(R Z7442 u116 116),(R u7 Z303 7)⟩,⟨Z1051,(R Z4867 u76 76),Z1051,Z1051⟩,⟨(R u99 Z1849 99),(R Z5570 u112 112),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2671,Z6806,Z2671,Z2671⟩⟩,⟨⟨Z476,(R Z4012 u76 76),(R Z7564 u116 116),Z476⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5014 u112 112),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2041,(R Z5647 u96 96),Z2041,Z2041⟩,⟨Z2868,Z6912,Z2868,Z2868⟩⟩,⟨⟨Z647,(R Z4455 u96 96),Z7771,Z647⟩,⟨(R u20 Z1399 20),Z5288,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2228,(R Z5754 u112 112),Z2228,Z2228⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7068,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,(R Z7263 u116 116),(R u65 Z65 65)⟩,⟨(R Z911 u84 84),(R Z4793 u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1729,Z5463,Z1729,Z1729⟩,⟨Z2459,Z6733,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z332 71),Z3752,Z7491,(R u71 Z332 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4888 u76 76) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1895,(R Z5596 u96 96),Z1895,Z1895⟩,⟨Z2687,Z6833,Z2687,Z2687⟩⟩,⟨⟨Z514,(R Z4096 u112 112),Z7594,Z514⟩,⟨(R u121 Z1279 121),Z5049,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2078 u112 112),Z5670,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u118 Z2907 118),(R Z6944 u116 116),(R u118 Z2907 118),(R u118 Z2907 118)⟩⟩,⟨⟨Z689,(R Z4563 u112 112),Z7845,Z689⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5327 u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2254,Z5783,Z2254,Z2254⟩,⟨Z3373,Z7090,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z180,Z3614,Z7302,Z180⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4826 u76 76) u96 96),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1759,Z5506,Z1759,Z1759⟩,⟨(R u121 Z2541 121),Z6753,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3801,Z7512,(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z4935,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5613 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u118 Z2806 118) 126),Z6860,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨Z550,Z4248,Z7637,Z550⟩,⟨Z1341,Z5221,Z1341,Z1341⟩,⟨(R u121 Z2123 121),Z5695,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),(R Z6980 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4651 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5357,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2282,(R Z5819 u112 112),Z2282,Z2282⟩,⟨Z3422,Z7146,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3469,Z7198,(R u1 Z13 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4736 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1597,(R Z5401 u112 112),Z1597,Z1597⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5849 u112 112),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z271,Z3689,Z7401,Z271⟩,⟨(R u20 Z989 20),(R Z4848 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1831,Z5549,Z1831,Z1831⟩,⟨Z2620,Z6793,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z430 65),Z3868,Z7540,(R u65 Z430 65)⟩,⟨Z1182,(R Z4982 u96 96),Z1182,Z1182⟩,⟨(R u71 Z2007 71),(R (R Z5633 u96 96) u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2851,Z6893,Z2851,Z2851⟩⟩,⟨⟨Z621,Z4411,(R Z7725 u116 116),Z621⟩,⟨Z1381,(R Z5261 u112 112),Z1381,Z1381⟩,⟨Z2189,(R Z5733 u112 112),Z2189,Z2189⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7043,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3525,Z7239,Z35⟩,⟨(R u65 Z856 65),(R (R Z4771 u76 76) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R Z5435 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z6715,Z2439,Z2439⟩⟩,⟨⟨(R u7 Z315 7),Z3725,Z7448,(R u7 Z315 7)⟩,⟨Z1064,(R Z4872 u76 76),Z1064,Z1064⟩,⟨Z1857,Z5576,Z1857,Z1857⟩,⟨(R u20 Z2675 20),Z6812,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z486,(R Z4035 u76 76),Z7578,Z486⟩,⟨(R (R Z1234 u84 84) u96 96),Z5019,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2048,(R Z5651 u96 96),Z2048,Z2048⟩,⟨Z2874,Z6920,Z2874,Z2874⟩⟩,⟨⟨Z652,(R Z4467 u96 96),(R Z7792 u116 116),Z652⟩,⟨(R u20 Z1403 20),(R Z5294 u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2242,(R Z5761 u112 112),Z2242,Z2242⟩,⟨Z3326,Z7072,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,Z7278,(R u65 Z69 65)⟩,⟨Z915,(R Z4798 u76 76),Z915,Z915⟩,⟨Z1738,Z5472,Z1738,Z1738⟩,⟨Z2463,Z6737,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z336 7),Z3757,Z7496,(R u7 Z336 7)⟩,⟨Z1103,(R Z4892 u76 76),Z1103,Z1103⟩,⟨Z1905,(R Z5600 u96 96),Z1905,Z1905⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6837 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z519,Z4120,Z7601,Z519⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5195 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2082 u112 112),Z5678,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6950,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4584,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5341 u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2258,(R Z5789 u112 112),Z2258,Z2258⟩,⟨Z3380,Z7098,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3632,Z7314,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z973 20),(R (R Z4830 u76 76) u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1763,(R Z5512 u96 96),Z1763,Z1763⟩,⟨(R u121 Z2548 121),Z6759,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3809,Z7518,(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),Z4948,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u118 Z1953 118),(R Z5617 u96 96),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u126 (R u118 Z2813 118) 126),Z6874,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨Z554,Z4276,(R Z7665 u116 116),Z554⟩,⟨Z1352,Z5234,Z1352,Z1352⟩,⟨Z2131,Z5702,Z2131,Z2131⟩,⟨(R u57 Z3031 57),(R Z6990 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4663 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,Z5370,Z1553,Z1553⟩,⟨(R (R Z2293 u76 76) u112 112),Z5826,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3428,Z7163,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3475,Z7205,(R u1 Z18 1)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z4741 u76 76),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R Z1602 u96 96),Z5419,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2404,Z5853,Z2404,Z2404⟩⟩,⟨⟨Z290,Z3694,Z7412,Z290⟩,⟨(R u20 Z996 20),(R Z4856 u76 76),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1835,Z5557,Z1835,Z1835⟩,⟨Z2652,Z6797,Z2652,Z2652⟩⟩,⟨⟨Z452,(R Z3973 u76 76),Z7553,Z452⟩,⟨Z1191,(R Z4987 u96 96),Z1191,Z1191⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5637 u96 96) u112 112),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2856,Z6898,Z2856,Z2856⟩⟩,⟨⟨Z629,(R Z4429 u96 96),Z7736,Z629⟩,⟨(R Z1391 u123 123),(R Z5270 u112 112),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2213 u35 35),(R Z5737 u112 112),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7051 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3533,(R Z7246 u116 116),(R u1 Z39 1)⟩,⟨(R u20 Z877 20),(R (R Z4777 u76 76) u112 112),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5440 u96 96),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2444,Z6719,Z2444,Z2444⟩⟩,⟨⟨(R u71 Z320 71),Z3732,Z7474,(R u71 Z320 71)⟩,⟨Z1073,(R (R Z4876 u76 76) u112 112),Z1073,Z1073⟩,⟨Z1871,(R Z5588 u96 96),Z1871,Z1871⟩,⟨(R u20 Z2679 20),(R Z6816 u116 116),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R Z490 u76 76),Z4060,Z7584,(R Z490 u76 76)⟩,⟨(R u57 Z1248 57),Z5028,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2055,Z5659,Z2055,Z2055⟩,⟨Z2878,Z6928,Z2878,Z2878⟩⟩,⟨⟨Z663,Z4499,Z7808,Z663⟩,⟨Z1407,Z5301,Z1407,Z1407⟩,⟨Z2246,(R Z5769 u112 112),Z2246,Z2246⟩,⟨Z3339,Z7077,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3594,Z7287,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z922 20),(R Z4802 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1746,(R Z5488 u112 112),Z1746,Z1746⟩,⟨(R u64 Z2473 64),Z6742,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u7 Z340 7),Z3778,Z7500,(R u7 Z340 7)⟩,⟨(R u118 Z1109 118),(R Z4899 u76 76),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z1921,(R Z5605 u96 96),Z1921,Z1921⟩,⟨(R u118 Z2755 118),Z6848,(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4211,Z7607,(R (R Z540 u67 67) u76 76)⟩,⟨Z1316,Z5200,Z1316,Z1316⟩,⟨(R u57 Z2095 57),Z5685,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),Z6960,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4607,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5345 u96 96) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2262,(R Z5799 u112 112),Z2262,Z2262⟩,⟨Z3386,(R Z7116 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3641,(R Z7341 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z977 20),(R (R Z4834 u76 76) u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u99 Z1797 99),(R Z5518 u96 96),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2560,Z6771,Z2560,Z2560⟩⟩,⟨⟨Z387,Z3825,Z7525,Z387⟩,⟨(R u7 Z1148 7),Z4952,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u118 Z1962 118),(R Z5621 u96 96),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2821 118),(R Z6879 u116 116),(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨Z559,Z4299,(R Z7683 u116 116),Z559⟩,⟨Z1363,(R Z5238 u96 96),Z1363,Z1363⟩,⟨(R (R Z2159 u46 46) u58 58),Z5707,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3071,Z7010,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z748 71),(R Z4668 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1560,Z5376,Z1560,Z1560⟩,⟨Z2313,Z5837,Z2313,Z2313⟩,⟨Z3439,(R Z7172 u116 116),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3447,Z7188,(R u1 Z4 1)⟩,⟨Z771,Z4691,Z771,Z771⟩,⟨Z1578,(R Z5383 u112 112),Z1578,Z1578⟩,⟨Z2332,(R Z5842 u112 112),Z2332,Z2332⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3665,(R Z7390 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z982 20),(R Z4839 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5531,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6782,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z415 65),Z3839,Z7530,(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z4968,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,(R Z5626 u96 96),Z1977,Z1977⟩,⟨Z2834,Z6886,Z2834,Z2834⟩⟩,⟨⟨Z566,(R Z4372 u96 96),Z7697,Z566⟩,⟨Z1369,(R Z5244 u96 96),Z1369,Z1369⟩,⟨Z2171,Z5722,Z2171,Z2171⟩,⟨(R (R (R Z3120 u122 122) u123 123) u128 128),Z7028,(R (R (R Z3120 u122 122) u123 123) u128 128),(R (R (R Z3120 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3512,(R Z7213 u116 116),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z4746 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1614,(R Z5424 u112 112),Z1614,Z1614⟩,⟨Z2418,Z5858,Z2418,Z2418⟩⟩,⟨⟨Z297,Z3712,Z7428,Z297⟩,⟨Z1046,(R Z4864 u76 76),Z1046,Z1046⟩,⟨(R u99 Z1845 99),(R Z5567 u112 112),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2668,Z6803,Z2668,Z2668⟩⟩,⟨⟨Z462,(R Z3996 u76 76),(R Z7559 u116 116),Z462⟩,⟨Z1212,Z4996,Z1212,Z1212⟩,⟨(R u71 Z2023 71),(R Z5644 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2862,Z6904,Z2862,Z2862⟩⟩,⟨⟨Z638,(R (R Z4443 u96 96) u112 112),(R Z7746 u116 116),Z638⟩,⟨(R u20 Z1396 20),Z5283,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2222,Z5749,Z2222,Z2222⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7058,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,Z7257,(R u65 Z62 65)⟩,⟨Z907,(R (R Z4786 u76 76) u96 96),Z907,Z907⟩,⟨Z1723,Z5453,Z1723,Z1723⟩,⟨(R Z2451 u112 112),(R Z6729 u116 116),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u71 Z326 71),Z3739,(R Z7486 u116 116),(R u71 Z326 71)⟩,⟨Z1079,(R (R Z4885 u76 76) u112 112),Z1079,Z1079⟩,⟨Z1888,(R Z5593 u96 96),Z1888,Z1888⟩,⟨(R u20 Z2684 20),(R Z6827 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z499,Z4084,Z7591,Z499⟩,⟨(R u121 Z1274 121),(R Z5040 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2069,(R Z5665 u112 112),Z2069,Z2069⟩,⟨Z2888,Z6936,Z2888,Z2888⟩⟩,⟨⟨Z679,Z4543,(R Z7815 u116 116),Z679⟩,⟨(R u20 Z1412 20),Z5315,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2251,Z5774,Z2251,Z2251⟩,⟨Z3355,Z7083,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3610,Z7295,(R u20 Z158 20)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z4819 u76 76) u112 112),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1755,(R Z5493 u112 112),Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z6749,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z361 71),Z3786,Z7507,(R u71 Z361 71)⟩,⟨(R u118 Z1121 118),Z4927,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z1928,(R (R Z5610 u96 96) u112 112),Z1928,Z1928⟩,⟨(R Z2771 u125 125),Z6857,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z547,Z4239,(R Z7630 u116 116),Z547⟩,⟨(R Z1338 u122 122),Z5208,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2117 121),(R Z5691 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),Z6974,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4639,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,(R Z5351 u96 96),Z1487,Z1487⟩,⟨Z2270,Z5816,Z2270,Z2270⟩,⟨Z3415,Z7137,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3455,Z7193,(R u1 Z9 1)⟩,⟨Z780,Z4723,Z780,Z780⟩,⟨Z1592,(R Z5398 u112 112),Z1592,Z1592⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5846 u112 112),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z268,Z3675,Z7398,Z268⟩,⟨(R u20 Z986 20),(R Z4845 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1818,Z5543,Z1818,Z1818⟩,⟨(R u118 Z2605 118),Z6788,(R u118 Z2605 118),(R u118 Z2605 118)⟩⟩,⟨⟨(R u65 Z424 65),Z3859,Z7535,(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R Z4979 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),(R Z5630 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2846,Z6890,Z2846,Z2846⟩⟩,⟨⟨Z599,Z4399,Z7706,Z599⟩,⟨Z1375,(R Z5251 u112 112),Z1375,Z1375⟩,⟨(R Z2186 u122 122),Z5726,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3231,Z7039,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,Z7218,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4750 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),(R Z5432 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2426,Z5864,Z2426,Z2426⟩⟩,⟨⟨(R u7 Z304 7),Z3718,Z7444,(R u7 Z304 7)⟩,⟨Z1053,(R Z4868 u76 76),Z1053,Z1053⟩,⟨(R u99 Z1851 99),(R Z5571 u112 112),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2672,Z6807,Z2672,Z2672⟩⟩,⟨⟨Z483,(R (R Z4021 u76 76) u112 112),(R Z7566 u116 116),Z483⟩,⟨(R Z1231 u84 84),Z5015,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2042,(R Z5648 u96 96),Z2042,Z2042⟩,⟨Z2869,(R Z6915 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z649,(R Z4459 u96 96),(R Z7774 u116 116),Z649⟩,⟨Z1400,Z5290,Z1400,Z1400⟩,⟨(R u99 Z2230 99),Z5758,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3317,Z7069,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,Z7266,(R u65 Z66 65)⟩,⟨(R Z912 u84 84),(R Z4795 u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1734,(R Z5466 u112 112),Z1734,Z1734⟩,⟨(R u64 Z2460 64),Z6734,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3753,Z7492,(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4889 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1897,(R Z5597 u96 96),Z1897,Z1897⟩,⟨Z2719,Z6834,Z2719,Z2719⟩⟩,⟨⟨Z515,Z4100,(R Z7595 u116 116),Z515⟩,⟨(R u121 Z1280 121),Z5052,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2079,Z5671,Z2079,Z2079⟩,⟨(R u118 Z2908 118),Z6946,(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4564 u112 112),(R Z7846 u116 116),(R Z700 u110 110)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5332,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2255,Z5784,Z2255,Z2255⟩,⟨Z3375,(R Z7093 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3616,Z7303,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z969 u67 67),(R (R Z4827 u76 76) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1760,(R Z5509 u96 96),Z1760,Z1760⟩,⟨(R u121 Z2542 121),Z6754,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3805,Z7513,(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z4939 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5614 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u118 Z2807 118) 126),(R Z6861 u116 116),(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨Z551,Z4251,Z7638,Z551⟩,⟨Z1346,(R Z5222 u96 96),Z1346,Z1346⟩,⟨(R u121 Z2125 121),Z5696,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),Z6983,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4652 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5360,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2289 u112 112),(R Z5820 u112 112),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3424,Z7147,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R Z7200 u116 116),(R u1 Z15 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R Z4738 u76 76) u96 96),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1598,(R Z5402 u112 112),Z1598,Z1598⟩,⟨(R Z2347 u125 125),(R Z5850 u112 112),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z287,Z3690,Z7406,Z287⟩,⟨(R u20 Z990 20),(R Z4849 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1832,Z5550,Z1832,Z1832⟩,⟨Z2635,Z6794,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z431 65),Z3875,Z7541,(R u65 Z431 65)⟩,⟨(R u20 Z1183 20),(R (R Z4984 u96 96) u112 112),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5634 u96 96) u112 112),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2852,Z6895,Z2852,Z2852⟩⟩,⟨⟨Z623,Z4412,Z7727,Z623⟩,⟨Z1384,Z5265,Z1384,Z1384⟩,⟨Z2196,(R Z5734 u112 112),Z2196,Z2196⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7044,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,Z7242,(R u1 Z36 1)⟩,⟨Z859,(R Z4772 u76 76),Z859,Z859⟩,⟨(R u65 Z1694 65),(R (R Z5436 u96 96) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,Z6716,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z316 7),Z3726,(R Z7459 u116 116),(R u7 Z316 7)⟩,⟨Z1067,(R Z4873 u76 76),Z1067,Z1067⟩,⟨Z1859,Z5579,Z1859,Z1859⟩,⟨(R u20 Z2676 20),Z6813,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4040 u76 76),Z7579,(R Z487 u76 76)⟩,⟨Z1235,Z5020,Z1235,Z1235⟩,⟨Z2052,(R Z5652 u96 96),Z2052,Z2052⟩,⟨Z2875,Z6922,Z2875,Z2875⟩⟩,⟨⟨Z653,Z4473,(R Z7794 u116 116),Z653⟩,⟨Z1404,(R Z5295 u112 112),Z1404,Z1404⟩,⟨Z2243,Z5764,Z2243,Z2243⟩,⟨Z3328,Z7073,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R Z7281 u116 116),(R u65 Z70 65)⟩,⟨(R Z916 u84 84),(R Z4799 u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1740,(R Z5474 u112 112),Z1740,Z1740⟩,⟨(R u64 Z2464 64),Z6738,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u7 Z337 7),Z3763,Z7497,(R u7 Z337 7)⟩,⟨Z1105,(R Z4894 u76 76),Z1105,Z1105⟩,⟨Z1914,(R (R Z5601 u96 96) u112 112),Z1914,Z1914⟩,⟨(R (R Z2743 u54 54) u61 61),Z6838,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z532,Z4191,Z7602,Z532⟩,⟨(R Z1312 u58 58),Z5196,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2083,Z5679,Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z6953,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4592,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1447,(R Z5342 u96 96),Z1447,Z1447⟩,⟨Z2259,Z5794,Z2259,Z2259⟩,⟨Z3382,Z7102,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3633,Z7322,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z974 20),(R (R (R Z4831 u76 76) u96 96) u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1764,(R (R Z5514 u96 96) u112 112),Z1764,Z1764⟩,⟨(R u121 Z2550 121),Z6760,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3818,(R Z7520 u116 116),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),Z4949,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1954,(R (R Z5618 u96 96) u112 112),Z1954,Z1954⟩,⟨(R u126 (R u118 Z2815 118) 126),Z6875,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨Z555,(R Z4287 u112 112),Z7673,Z555⟩,⟨Z1358,(R Z5235 u96 96),Z1358,Z1358⟩,⟨Z2136,Z5703,Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z6992,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4664 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,Z5371,Z1554,Z1554⟩,⟨(R (R Z2294 u76 76) u112 112),Z5828,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3430,Z7164,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7206,(R u65 Z20 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4742 u76 76),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R Z1603 u96 96),Z5420,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2407,Z5854,Z2407,Z2407⟩⟩,⟨⟨Z293,Z3696,Z7413,Z293⟩,⟨Z1023,(R Z4857 u76 76),Z1023,Z1023⟩,⟨Z1836,Z5558,Z1836,Z1836⟩,⟨(R u99 Z2655 99),Z6798,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z453,(R Z3976 u76 76),Z7554,Z453⟩,⟨(R u20 Z1193 20),(R Z4988 u96 96),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2018 71),(R Z5639 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2857,(R Z6899 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z631,(R Z4432 u96 96),Z7737,Z631⟩,⟨(R Z1392 u123 123),Z5273,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2216,Z5739,Z2216,Z2216⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7053,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3534,Z7247,(R u1 Z40 1)⟩,⟨(R u20 Z879 20),(R Z4778 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5441 u96 96),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2446,Z6720,Z2446,Z2446⟩⟩,⟨⟨(R u71 Z321 71),Z3733,(R Z7477 u116 116),(R u71 Z321 71)⟩,⟨Z1074,(R Z4881 u76 76),Z1074,Z1074⟩,⟨Z1873,(R Z5589 u96 96),Z1873,Z1873⟩,⟨Z2680,Z6817,Z2680,Z2680⟩⟩,⟨⟨Z491,Z4064,Z7585,Z491⟩,⟨(R u121 Z1265 121),(R Z5036 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2056,Z5660,Z2056,Z2056⟩,⟨Z2884,(R Z6930 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4503,Z7809,(R (R Z675 u30 30) u46 46)⟩,⟨(R u20 Z1408 20),Z5309,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2247,(R Z5770 u112 112),Z2247,Z2247⟩,⟨Z3341,Z7078,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3595,Z7289,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z924 20),(R (R Z4806 u76 76) u112 112),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1749,(R Z5489 u112 112),Z1749,Z1749⟩,⟨(R u64 Z2474 64),Z6743,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u7 Z341 7),Z3780,Z7502,(R u7 Z341 7)⟩,⟨(R u118 Z1112 118),(R Z4901 u76 76),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z1922,(R Z5606 u96 96),Z1922,Z1922⟩,⟨Z2757,Z6851,Z2757,Z2757⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4212,(R Z7610 u116 116),(R (R Z541 u67 67) u76 76)⟩,⟨Z1317,(R Z5201 u112 112),Z1317,Z1317⟩,⟨(R u57 Z2100 57),(R Z5687 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2947 57),Z6961,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4612,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5346 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2264,(R Z5800 u112 112),Z2264,Z2264⟩,⟨Z3388,Z7119,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3653,Z7348,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z978 20),(R (R Z4835 u76 76) u96 96),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u99 Z1799 99),(R Z5519 u96 96),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2576,Z6774,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z389 1),Z3830,Z7526,(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z4953 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1963,(R Z5622 u96 96),Z1963,Z1963⟩,⟨Z2825,(R Z6881 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z560,Z4303,Z7688,Z560⟩,⟨Z1364,(R Z5239 u96 96),Z1364,Z1364⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5710 u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 Z3088 64),Z7015,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4671 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1564,Z5378,Z1564,Z1564⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5838 u112 112),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,Z7173,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3449,Z7189,(R u1 Z5 1)⟩,⟨Z774,Z4711,Z774,Z774⟩,⟨Z1579,Z5389,Z1579,Z1579⟩,⟨Z2334,(R Z5843 u112 112),Z2334,Z2334⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3670,Z7392,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z983 20),(R Z4840 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5535 u112 112),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6783,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),Z3840,Z7531,(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z4972 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),(R Z5627 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,Z6887,Z2836,Z2836⟩⟩,⟨⟨Z569,Z4388,Z7700,Z569⟩,⟨Z1370,(R Z5245 u96 96),Z1370,Z1370⟩,⟨Z2177,Z5723,Z2177,Z2177⟩,⟨Z3211,Z7031,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3515,Z7215,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z4747 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1616 64),Z5425,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2422,Z5859,Z2422,Z2422⟩⟩,⟨⟨Z298,Z3713,Z7435,Z298⟩,⟨Z1047,(R Z4865 u76 76),Z1047,Z1047⟩,⟨(R u99 Z1846 99),(R Z5568 u112 112),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2669,(R Z6804 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z472,(R (R Z3997 u76 76) u96 96),Z7560,Z472⟩,⟨Z1224,(R Z5005 u112 112),Z1224,Z1224⟩,⟨Z2030,(R Z5645 u96 96),Z2030,Z2030⟩,⟨Z2865,Z6909,Z2865,Z2865⟩⟩,⟨⟨Z644,(R (R Z4444 u96 96) u112 112),Z7755,Z644⟩,⟨Z1397,(R Z5285 u112 112),Z1397,Z1397⟩,⟨(R u99 Z2224 99),Z5750,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7059,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,Z7261,(R u65 Z63 65)⟩,⟨Z908,(R Z4787 u76 76),Z908,Z908⟩,⟨Z1724,(R Z5457 u112 112),Z1724,Z1724⟩,⟨(R Z2452 u112 112),Z6731,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u71 Z330 71),Z3741,(R Z7488 u116 116),(R u71 Z330 71)⟩,⟨Z1082,(R (R Z4886 u76 76) u112 112),Z1082,Z1082⟩,⟨Z1893,(R Z5594 u96 96),Z1893,Z1893⟩,⟨(R u20 Z2685 20),Z6829,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z503,Z4088,Z7592,Z503⟩,⟨(R u121 Z1276 121),(R Z5041 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2075,Z5668,Z2075,Z2075⟩,⟨Z2897,Z6937,Z2897,Z2897⟩⟩,⟨⟨Z680,Z4548,(R Z7835 u116 116),Z680⟩,⟨(R u20 Z1414 20),Z5319,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2252,Z5777,Z2252,Z2252⟩,⟨Z3359,Z7084,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3611,Z7297,(R u20 Z161 20)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4824 u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1756,Z5497,Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z6750,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3789,Z7509,(R u71 Z362 71)⟩,⟨(R Z1123 u94 94),(R Z4930 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1931,(R Z5611 u96 96),Z1931,Z1931⟩,⟨(R u126 (R u118 Z2800 118) 126),Z6858,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨Z548,Z4243,(R Z7632 u116 116),Z548⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5209 u96 96),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u121 Z2119 121),(R Z5692 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6976,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z722 7),Z4644,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1490,Z5352,Z1490,Z1490⟩,⟨Z2271,(R Z5817 u112 112),Z2271,Z2271⟩,⟨Z3417,Z7141,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3456,Z7194,(R u1 Z11 1)⟩,⟨Z782,Z4727,Z782,Z782⟩,⟨Z1594,(R Z5399 u112 112),Z1594,Z1594⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5847 u112 112),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z269,Z3677,Z7399,Z269⟩,⟨(R u20 Z987 20),(R Z4846 u76 76),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1829,(R Z5544 u112 112),Z1829,Z1829⟩,⟨(R (R Z2610 u116 116) u122 122),Z6789,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z3861,Z7536,(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R Z4980 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R Z5631 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,Z6891,Z2848,Z2848⟩⟩,⟨⟨Z609,Z4400,Z7707,Z609⟩,⟨Z1378,Z5255,Z1378,Z1378⟩,⟨(R (R Z2187 u110 110) u122 122),Z5729,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3257,Z7041,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3522,Z7223,(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z4768 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1668 1),(R Z5433 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2427,Z5866,Z2427,Z2427⟩⟩,⟨⟨(R u7 Z305 7),Z3719,Z7445,(R u7 Z305 7)⟩,⟨Z1054,(R (R Z4869 u76 76) u112 112),Z1054,Z1054⟩,⟨(R u99 Z1853 99),Z5573,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u20 Z2673 20),Z6808,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z484,(R (R Z4023 u76 76) u112 112),Z7568,Z484⟩,⟨(R Z1232 u96 96),Z5017,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2044,(R Z5649 u96 96),Z2044,Z2044⟩,⟨Z2872,Z6918,Z2872,Z2872⟩⟩,⟨⟨Z650,(R Z4460 u96 96),(R Z7789 u116 116),Z650⟩,⟨Z1401,(R Z5292 u112 112),Z1401,Z1401⟩,⟨(R u99 Z2233 99),Z5759,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3319,Z7070,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,Z7267,(R u65 Z67 65)⟩,⟨(R Z913 u84 84),(R Z4796 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1735,Z5470,Z1735,Z1735⟩,⟨Z2461,Z6735,Z2461,Z2461⟩⟩,⟨⟨Z334,Z3754,Z7493,Z334⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4890 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1899,(R Z5598 u96 96),Z1899,Z1899⟩,⟨Z2735,Z6835,Z2735,Z2735⟩⟩,⟨⟨Z517,Z4111,Z7596,Z517⟩,⟨Z1288,Z5053,Z1288,Z1288⟩,⟨(R Z2080 u112 112),(R Z5673 u112 112),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z2914,Z6947,Z2914,Z2914⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4575,Z7850,(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5333 u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2256,Z5786,Z2256,Z2256⟩,⟨Z3376,Z7096,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3619,Z7308,(R (R Z189 u67 67) u76 76)⟩,⟨(R u20 Z971 20),(R (R Z4828 u76 76) u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1761,(R Z5510 u96 96),Z1761,Z1761⟩,⟨(R u121 Z2544 121),Z6755,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3806,Z7516,(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R Z4945 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5615 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u118 Z2809 118) 126),Z6869,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨Z552,(R Z4264 u96 96),(R Z7641 u116 116),Z552⟩,⟨Z1347,(R Z5228 u112 112),Z1347,Z1347⟩,⟨(R u121 Z2126 121),Z5699,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),Z6986,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4655 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5365,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z5821 u112 112),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3425,Z7158,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3471,Z7202,(R u1 Z16 1)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z4739 u76 76),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R Z1600 u96 96),Z5406,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2401,(R Z5851 u112 112),Z2401,Z2401⟩⟩,⟨⟨Z288,Z3691,Z7407,Z288⟩,⟨(R u20 Z992 20),(R Z4850 u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1833,Z5551,Z1833,Z1833⟩,⟨(R Z2637 u35 35),Z6795,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨Z436,Z3881,(R Z7544 u116 116),Z436⟩,⟨Z1184,(R Z4985 u96 96),Z1184,Z1184⟩,⟨(R u71 Z2012 71),(R (R Z5635 u96 96) u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2853,Z6896,Z2853,Z2853⟩⟩,⟨⟨Z625,Z4416,(R Z7730 u116 116),Z625⟩,⟨(R Z1389 u123 123),Z5266,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2210 u35 35),(R Z5735 u112 112),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7048,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3530,Z7243,(R u1 Z37 1)⟩,⟨Z864,(R Z4774 u76 76),Z864,Z864⟩,⟨(R u65 Z1695 65),(R Z5437 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2441,Z6717,Z2441,Z2441⟩⟩,⟨⟨(R u7 Z317 7),Z3727,Z7465,(R u7 Z317 7)⟩,⟨Z1070,(R Z4874 u76 76),Z1070,Z1070⟩,⟨Z1862,Z5582,Z1862,Z1862⟩,⟨Z2677,Z6814,Z2677,Z2677⟩⟩,⟨⟨(R Z488 u76 76),(R Z4044 u76 76),Z7582,(R Z488 u76 76)⟩,⟨(R u57 Z1239 57),(R Z5022 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,(R Z5656 u112 112),Z2053,Z2053⟩,⟨Z2876,Z6923,Z2876,Z2876⟩⟩,⟨⟨Z654,(R Z4485 u112 112),Z7803,Z654⟩,⟨(R u20 Z1405 20),(R Z5296 u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2244,Z5766,Z2244,Z2244⟩,⟨Z3333,Z7074,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,Z7284,(R u65 Z71 65)⟩,⟨Z917,(R (R Z4800 u76 76) u96 96),Z917,Z917⟩,⟨Z1741,Z5480,Z1741,Z1741⟩,⟨(R u64 Z2471 64),Z6739,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u7 Z338 7),Z3775,Z7498,(R u7 Z338 7)⟩,⟨(R u118 Z1106 118),(R Z4895 u76 76),(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨Z1919,(R Z5602 u96 96),Z1919,Z1919⟩,⟨(R (R Z2744 u54 54) u61 61),Z6839,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z535,Z4199,(R Z7603 u116 116),Z535⟩,⟨(R (R Z1313 u30 30) u58 58),Z5197,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),(R Z5680 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2941 57),Z6954,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z705,(R Z4593 u112 112),Z705,Z705⟩,⟨Z1461,(R Z5343 u96 96),Z1461,Z1461⟩,⟨Z2260,(R Z5796 u112 112),Z2260,Z2260⟩,⟨Z3384,(R Z7105 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z194,Z3635,Z7335,Z194⟩,⟨(R u20 Z975 20),(R (R Z4832 u76 76) u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u99 Z1793 99),(R Z5515 u96 96),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u121 Z2551 121),(R Z6762 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3823,Z7521,(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),Z4950,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1957,(R Z5619 u96 96),Z1957,Z1957⟩,⟨(R u126 (R u118 Z2816 118) 126),(R Z6876 u116 116),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨Z557,(R Z4288 u112 112),Z7675,Z557⟩,⟨Z1359,(R Z5236 u96 96),Z1359,Z1359⟩,⟨Z2151,Z5705,Z2151,Z2151⟩,⟨(R u57 Z3033 57),Z7003,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4665 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1557,Z5374,Z1557,Z1557⟩,⟨Z2295,Z5830,Z2295,Z2295⟩,⟨Z3433,(R Z7165 u116 116),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7207,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z4743 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1604 u96 96),Z5421,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2411,Z5855,Z2411,Z2411⟩⟩,⟨⟨Z294,Z3707,Z7414,Z294⟩,⟨Z1030,(R Z4859 u76 76),Z1030,Z1030⟩,⟨Z1837,(R Z5559 u112 112),Z1837,Z1837⟩,⟨(R u99 Z2658 99),Z6800,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z456,(R Z3984 u76 76),(R Z7555 u116 116),Z456⟩,⟨(R u20 Z1195 20),(R Z4989 u96 96),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u71 Z2019 71),(R Z5640 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2858,Z6900,Z2858,Z2858⟩⟩,⟨⟨Z632,(R Z4433 u96 96),Z7738,Z632⟩,⟨(R Z1393 u123 123),Z5274,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u99 Z2217 99),Z5741,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7054,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,Z7248,(R u1 Z41 1)⟩,⟨Z882,(R Z4780 u76 76),Z882,Z882⟩,⟨(R u65 Z1703 65),(R Z5442 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2448 u112 112),Z6723,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u71 Z322 71),Z3735,Z7479,(R u71 Z322 71)⟩,⟨Z1075,(R Z4882 u76 76),Z1075,Z1075⟩,⟨Z1874,(R Z5590 u96 96),Z1874,Z1874⟩,⟨(R u20 Z2681 20),Z6818,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R Z492 u76 76),Z4068,(R Z7586 u116 116),(R Z492 u76 76)⟩,⟨(R u121 Z1268 121),(R Z5037 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2057,Z5661,Z2057,Z2057⟩,⟨Z2885,Z6932,Z2885,Z2885⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4504,(R Z7810 u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨(R u20 Z1409 20),Z5310,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2248,(R Z5771 u112 112),Z2248,Z2248⟩,⟨Z3351,Z7079,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3596,(R Z7290 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z926 20),(R Z4811 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1752,(R Z5490 u112 112),Z1752,Z1752⟩,⟨Z2507,Z6744,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z342 7),Z3782,Z7503,(R u7 Z342 7)⟩,⟨Z1114,Z4921,Z1114,Z1114⟩,⟨Z1923,(R Z5607 u96 96),Z1923,Z1923⟩,⟨Z2758,Z6853,Z2758,Z2758⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4227 u112 112),Z7623,(R (R Z543 u67 67) u76 76)⟩,⟨Z1328,Z5205,Z1328,Z1328⟩,⟨(R u57 Z2102 57),(R Z5688 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6965,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4623 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5348 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2266,(R Z5801 u112 112),Z2266,Z2266⟩,⟨Z3390,Z7123,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3658,Z7367,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z979 20),(R (R Z4836 u76 76) u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u99 Z1803 99),(R Z5520 u96 96),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6777 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z3833,Z7527,(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R Z4959 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u118 Z1966 118),(R Z5623 u96 96),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2826,(R Z6883 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z561,Z4348,Z7692,Z561⟩,⟨Z1365,(R (R Z5240 u96 96) u112 112),Z1365,Z1365⟩,⟨(R (R Z2162 u46 46) u58 58),Z5715,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3095 u58 58),Z7024,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4672 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1566,Z5379,Z1566,Z1566⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5839 u112 112),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,Z7179,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,Z7191,(R u1 Z6 1)⟩,⟨Z777,Z4715,Z777,Z777⟩,⟨Z1590,Z5392,Z1590,Z1590⟩,⟨Z2336,(R Z5844 u112 112),Z2336,Z2336⟩⟩,⟨⟨Z247,Z3671,(R Z7393 u116 116),Z247⟩,⟨(R u20 Z984 20),(R (R Z4842 u76 76) u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5540,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u118 Z2593 118),Z6784,(R u118 Z2593 118),(R u118 Z2593 118)⟩⟩,⟨⟨(R u65 Z421 65),Z3841,Z7533,(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),Z4977,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),(R Z5628 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2839,Z6888,Z2839,Z2839⟩⟩,⟨⟨Z570,Z4392,Z7701,Z570⟩,⟨Z1372,(R Z5246 u96 96),Z1372,Z1372⟩,⟨(R (R Z2183 u110 110) u122 122),Z5724,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u64 Z3220 64),Z7037,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,Z7216,(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z4748 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1627 u30 30),Z5429,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2423,Z5860,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z302 7),Z3715,Z7439,(R u7 Z302 7)⟩,⟨Z1049,(R Z4866 u76 76),Z1049,Z1049⟩,⟨(R u99 Z1848 99),(R Z5569 u112 112),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u20 Z2670 20),Z6805,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z473,(R (R Z4000 u76 76) u96 96),(R Z7562 u116 116),Z473⟩,⟨(R (R Z1229 u84 84) u96 96),Z5009,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2038,(R Z5646 u96 96),Z2038,Z2038⟩,⟨Z2866,Z6911,Z2866,Z2866⟩⟩,⟨⟨Z646,(R Z4451 u96 96),(R Z7764 u116 116),Z646⟩,⟨Z1398,Z5287,Z1398,Z1398⟩,⟨(R u99 Z2226 99),Z5751,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7064,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,Z7262,(R u65 Z64 65)⟩,⟨Z910,(R (R Z4792 u76 76) u112 112),Z910,Z910⟩,⟨Z1726,Z5462,Z1726,Z1726⟩,⟨Z2453,Z6732,Z2453,Z2453⟩⟩,⟨⟨(R u71 Z331 71),Z3750,Z7490,(R u71 Z331 71)⟩,⟨Z1088,(R (R Z4887 u76 76) u112 112),Z1088,Z1088⟩,⟨Z1894,(R Z5595 u96 96),Z1894,Z1894⟩,⟨(R u20 Z2686 20),Z6830,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z509,Z4092,Z7593,Z509⟩,⟨(R u121 Z1277 121),Z5045,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2077 u112 112),Z5669,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u64 Z2898 64),Z6942,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z683,Z4556,(R Z7844 u116 116),Z683⟩,⟨Z1424,(R Z5320 u112 112),Z1424,Z1424⟩,⟨Z2253,Z5781,Z2253,Z2253⟩,⟨Z3372,Z7086,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z163,Z3613,Z7298,Z163⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4825 u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1758,Z5498,Z1758,Z1758⟩,⟨(R u121 Z2538 121),Z6751,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3795,(R Z7510 u116 116),(R u71 Z363 71)⟩,⟨Z1129,Z4931,Z1129,Z1129⟩,⟨Z1937,(R Z5612 u96 96),Z1937,Z1937⟩,⟨(R u126 (R u118 Z2803 118) 126),Z6859,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨Z549,Z4247,Z7634,Z549⟩,⟨(R (R Z1340 u94 94) u122 122),Z5210,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u121 Z2121 121),Z5693,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3020 57),Z6979,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4648,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5356 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2276,(R Z5818 u112 112),Z2276,Z2276⟩,⟨Z3420,(R Z7143 u116 116),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,Z7197,(R u1 Z12 1)⟩,⟨Z783,(R Z4734 u76 76),Z783,Z783⟩,⟨Z1595,(R Z5400 u112 112),Z1595,Z1595⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5848 u112 112),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z270,Z3679,Z7400,Z270⟩,⟨(R u20 Z988 20),(R Z4847 u76 76),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1830,Z5548,Z1830,Z1830⟩,⟨Z2613,(R Z6791 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R Z7537 u116 116),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R Z4981 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),(R (R Z5632 u96 96) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2850,Z6892,Z2850,Z2850⟩⟩,⟨⟨Z620,Z4408,Z7723,Z620⟩,⟨Z1379,Z5258,Z1379,Z1379⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5732 u112 112),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7042,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3524,(R Z7225 u116 116),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z854 65),(R Z4769 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5434 u96 96),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2438,Z6713,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z314 7),Z3722,Z7447,(R u7 Z314 7)⟩,⟨Z1058,(R Z4870 u76 76),Z1058,Z1058⟩,⟨Z1855,Z5575,Z1855,Z1855⟩,⟨Z2674,Z6809,Z2674,Z2674⟩⟩,⟨⟨Z485,(R (R Z4024 u76 76) u112 112),(R Z7576 u116 116),Z485⟩,⟨(R (R Z1233 u84 84) u96 96),Z5018,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2047,(R Z5650 u96 96),Z2047,Z2047⟩,⟨Z2873,Z6919,Z2873,Z2873⟩⟩,⟨⟨Z651,(R Z4464 u96 96),Z7791,Z651⟩,⟨(R u20 Z1402 20),(R Z5293 u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2238 u123 123),Z5760,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3321,Z7071,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,(R Z7270 u116 116),(R u65 Z68 65)⟩,⟨(R Z914 u84 84),(R Z4797 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1736,Z5471,Z1736,Z1736⟩,⟨(R u64 Z2462 64),Z6736,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u7 Z335 7),Z3756,Z7495,(R u7 Z335 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4891 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1902,(R Z5599 u96 96),Z1902,Z1902⟩,⟨(R (R Z2740 u54 54) u61 61),Z6836,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z518,Z4116,Z7600,Z518⟩,⟨(R (R Z1310 u30 30) u58 58),Z5056,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2081 u112 112),Z5674,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u118 Z2920 118),Z6949,(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4579,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5340 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2257,Z5788,Z2257,Z2257⟩,⟨Z3378,Z7097,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3620,Z7310,(R (R Z190 u67 67) u84 84)⟩,⟨(R u20 Z972 20),(R (R Z4829 u76 76) u96 96),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1762,(R Z5511 u96 96),Z1762,Z1762⟩,⟨(R u121 Z2547 121),Z6758,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3808,Z7517,(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),Z4946,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,(R Z5616 u96 96),Z1951,Z1951⟩,⟨(R u126 (R u118 Z2812 118) 126),(R Z6872 u116 116),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨Z553,Z4271,Z7646,Z553⟩,⟨Z1349,Z5233,Z1349,Z1349⟩,⟨(R u121 Z2128 121),Z5700,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),Z6987,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4659 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),(R Z5366 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5822 u112 112),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3427,(R Z7161 u116 116),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,Z7204,(R u1 Z17 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z4740 u76 76),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1601 u96 96),Z5414,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2402,(R Z5852 u112 112),Z2402,Z2402⟩⟩,⟨⟨Z289,Z3692,(R Z7409 u116 116),Z289⟩,⟨(R u20 Z994 20),(R (R Z4852 u76 76) u112 112),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1834,(R Z5552 u112 112),Z1834,Z1834⟩,⟨(R u99 Z2651 99),Z6796,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z440,Z3898,Z7552,Z440⟩,⟨(R u20 Z1187 20),(R Z4986 u96 96),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u71 Z2013 71),(R (R Z5636 u96 96) u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2855,Z6897,Z2855,Z2855⟩⟩,⟨⟨Z628,(R Z4427 u96 96),(R Z7732 u116 116),Z628⟩,⟨(R Z1390 u123 123),Z5269,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2212,(R Z5736 u112 112),Z2212,Z2212⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7049,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,Z7245,(R u1 Z38 1)⟩,⟨(R u20 Z875 20),(R Z4775 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5439 u96 96),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2443,Z6718,Z2443,Z2443⟩⟩,⟨⟨(R u71 Z318 71),Z3729,(R Z7466 u116 116),(R u71 Z318 71)⟩,⟨Z1072,(R Z4875 u76 76),Z1072,Z1072⟩,⟨(R Z1870 u116 116),(R Z5587 u96 96),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2678,Z6815,Z2678,Z2678⟩⟩,⟨⟨(R Z489 u76 76),Z4056,Z7583,(R Z489 u76 76)⟩,⟨(R u57 Z1242 57),Z5027,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2054,Z5657,Z2054,Z2054⟩,⟨Z2877,Z6926,Z2877,Z2877⟩⟩,⟨⟨Z657,(R Z4487 u112 112),(R Z7806 u116 116),Z657⟩,⟨Z1406,(R Z5297 u112 112),Z1406,Z1406⟩,⟨Z2245,(R Z5768 u112 112),Z2245,Z2245⟩,⟨Z3337,Z7076,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z87,Z3593,(R Z7285 u116 116),Z87⟩,⟨(R u20 Z919 20),(R Z4801 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1743,(R Z5481 u112 112),Z1743,Z1743⟩,⟨Z2472,Z6740,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z339 7),Z3776,(R Z7499 u116 116),(R u7 Z339 7)⟩,⟨Z1108,(R Z4896 u76 76),Z1108,Z1108⟩,⟨Z1920,(R Z5604 u96 96),Z1920,Z1920⟩,⟨(R u118 Z2749 118),(R Z6846 u116 116),(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨Z538,Z4208,Z7606,Z538⟩,⟨(R (R Z1314 u30 30) u58 58),Z5198,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z5684,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),(R Z6957 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4596 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1464,(R Z5344 u96 96),Z1464,Z1464⟩,⟨Z2261,(R Z5798 u112 112),Z2261,Z2261⟩,⟨Z3385,Z7107,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3637,Z7337,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z976 20),(R (R Z4833 u76 76) u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u99 Z1794 99),(R Z5517 u96 96),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2556,Z6764,Z2556,Z2556⟩⟩,⟨⟨Z386,Z3824,Z7522,Z386⟩,⟨(R u7 Z1146 7),Z4951,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u118 Z1960 118),(R Z5620 u96 96),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u126 (R u118 Z2818 118) 126),Z6877,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨Z558,Z4291,(R Z7676 u116 116),Z558⟩,⟨Z1362,(R Z5237 u96 96),Z1362,Z1362⟩,⟨(R (R Z2157 u46 46) u58 58),Z5706,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R Z7007 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4667 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1558,(R Z5375 u112 112),Z1558,Z1558⟩,⟨Z2310,Z5833,Z2310,Z2310⟩,⟨Z3437,(R Z7170 u116 116),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7209,(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R Z4744 u76 76) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1605,Z5422,Z1605,Z1605⟩,⟨Z2412,Z5856,Z2412,Z2412⟩⟩,⟨⟨Z295,Z3708,Z7418,Z295⟩,⟨Z1032,(R (R Z4861 u76 76) u112 112),Z1032,Z1032⟩,⟨Z1838,Z5564,Z1838,Z1838⟩,⟨(R (R Z2661 u116 116) u123 123),Z6801,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z459,(R Z3988 u76 76),Z7556,Z459⟩,⟨(R u20 Z1200 20),(R Z4990 u96 96),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5641 u96 96),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2859,Z6901,Z2859,Z2859⟩⟩,⟨⟨Z635,(R Z4436 u96 96),(R Z7739 u116 116),Z635⟩,⟨Z1394,Z5275,Z1394,Z1394⟩,⟨Z2219,Z5745,Z2219,Z2219⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7055,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,Z7251,(R u1 Z42 1)⟩,⟨Z895,(R Z4781 u76 76),Z895,Z895⟩,⟨(R u65 Z1704 65),(R Z5447 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2449 u112 112),Z6725,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u71 Z324 71),Z3737,Z7480,(R u71 Z324 71)⟩,⟨Z1076,(R (R Z4883 u76 76) u112 112),Z1076,Z1076⟩,⟨Z1879,(R (R Z5591 u96 96) u112 112),Z1879,Z1879⟩,⟨(R u20 Z2682 20),Z6823,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z493,(R Z4072 u96 96),Z7588,Z493⟩,⟨(R u121 Z1270 121),(R Z5038 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2059,Z5662,Z2059,Z2059⟩,⟨(R u64 Z2886 64),Z6933,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4531,Z7812,(R (R Z677 u30 30) u46 46)⟩,⟨Z1410,Z5311,Z1410,Z1410⟩,⟨Z2249,(R Z5772 u112 112),Z2249,Z2249⟩,⟨Z3352,(R Z7080 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3606,Z7293,Z141⟩,⟨Z943,(R Z4812 u76 76),Z943,Z943⟩,⟨Z1753,(R Z5491 u112 112),Z1753,Z1753⟩,⟨(R u57 Z2509 57),Z6745,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3783,Z7504,(R u7 Z343 7)⟩,⟨(R u118 Z1115 118),(R Z4924 u96 96),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨Z1924,(R Z5608 u96 96),Z1924,Z1924⟩,⟨Z2761,(R Z6854 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4228 u112 112),(R Z7625 u116 116),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5206,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u121 Z2112 121),(R Z5689 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2961 121),(R Z6969 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4624 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,(R Z5349 u96 96),Z1484,Z1484⟩,⟨Z2267,Z5805,Z2267,Z2267⟩,⟨Z3412,(R Z7126 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3661,Z7372,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z980 20),(R (R Z4837 u76 76) u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u99 Z1805 99),(R Z5525 u112 112),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6779,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z3835,Z7528,(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z4965,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u118 Z1969 118),(R Z5624 u96 96),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2827,Z6884,Z2827,Z2827⟩⟩,⟨⟨Z563,Z4360,Z7693,Z563⟩,⟨Z1366,(R Z5241 u96 96),Z1366,Z1366⟩,⟨Z2164,(R Z5718 u112 112),Z2164,Z2164⟩,⟨(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R Z7025 u116 116),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z758,Z4679,Z758,Z758⟩,⟨Z1574,Z5381,Z1574,Z1574⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5840 u112 112),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3445,Z7185,Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37609 ok37609)
