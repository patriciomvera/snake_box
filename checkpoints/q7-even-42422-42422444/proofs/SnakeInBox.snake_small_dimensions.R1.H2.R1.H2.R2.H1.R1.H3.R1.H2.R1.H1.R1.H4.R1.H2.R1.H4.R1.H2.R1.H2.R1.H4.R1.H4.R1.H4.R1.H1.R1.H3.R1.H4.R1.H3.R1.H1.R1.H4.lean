import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s10100 : Store4 := (node (node (node (node (node (lf 286725) (lf 1794263) (lf 1008922871206674472) (lf 286725)) (node (lf 14161207443) (lf 3178785) (lf 8265123232001670463546) (lf 14161207443)) (node (lf 1333091880732508196) (lf 3252619) (lf 90165859352584) (lf 1333091880732508196)) (node (lf 12685107357) (lf 6845628427) (lf 12685107357) (lf 12685107357))) (node (node (lf 4630585349) (lf 1925227) (lf 963864885774172204) (lf 4630585349)) (node (lf 119859250946194) (lf 3522861) (lf 119853479051328) (lf 119859250946194)) (node (lf 1351106279510409228) (lf 9060122664) (lf 666609718046916620) (lf 1351106279510409228)) (node (lf 182524098199564) (lf 123154362925152) (lf 182524098199564) (lf 182524098199564))) (node (node (lf 614411) (lf 679987) (lf 6845628468) (lf 614411)) (node (lf 8117414157133615939724) (lf 3162439) (lf 119854284456026) (lf 8117414157133615939724)) (node (lf 1450159) (lf 94564711235595) (lf 693636813369327638) (lf 1450159)) (node (lf 14430134467) (lf 1008892084880932892) (lf 14430134467) (lf 14430134467))) (node (node (lf 1433735) (lf 3383707) (lf 123151745286198) (lf 1433735)) (node (lf 29140078370853) (lf 3424613) (lf 747680004065902600) (lf 29140078370853)) (node (lf 3959857203) (lf 119852807667723) (lf 6493992592248802672672) (lf 3959857203)) (node (lf 190221619183642) (lf 4295393320) (lf 190221619183642) (lf 190221619183642)))) (node (node (node (lf 1204357) (lf 1843361) (lf 119854284357672) (lf 1204357)) (node (lf 46732801187861) (lf 3309863) (lf 102262098395194) (lf 46732801187861)) (node (lf 129204361732267) (lf 3416479) (lf 909818389160312840) (lf 129204361732267)) (node (lf 5033746499) (lf 112157702848523) (lf 5033746499) (lf 5033746499))) (node (node (lf 73735) (lf 129758144512202) (lf 94565517017132) (lf 73735)) (node (lf 1279039888305635340) (lf 3473717) (lf 1053965465221333056) (lf 1279039888305635340)) (node (lf 130303739076749) (lf 112155286634507) (lf 693631313126834188) (lf 130303739076749)) (node (lf 5302214727) (lf 9060614246) (lf 5302214727) (lf 5302214727))) (node (node (lf 95118293082253) (lf 7986798679) (lf 123152013983796) (lf 95118293082253)) (node (lf 2080595991) (lf 3178841) (lf 7517028452) (lf 2080595991)) (node (lf 35737416605737) (lf 9060220980) (lf 6493992586751244533782) (lf 35737416605737)) (node (lf 14765695186) (lf 85769423683612) (lf 14765695186) (lf 14765695186))) (node (node (lf 3288473613) (lf 3244301) (lf 1008926169741606966) (lf 3288473613)) (node (lf 11544076450) (lf 3359083) (lf 738675003700232200) (lf 11544076450)) (node (lf 169328347856932) (lf 102258876825611) (lf 747687702794911780) (lf 169328347856932)) (node (lf 14698569883) (lf 7516635176) (lf 14698569883) (lf 14698569883)))) (node (node (node (lf 1335431) (lf 15772442819) (lf 7517028392) (lf 1335431)) (node (lf 954848892909928580) (lf 3162411) (lf 1008922871206674496) (lf 954848892909928580)) (node (lf 837765199746654370) (lf 85765396856843) (lf 909823886718533640) (lf 837765199746654370)) (node (lf 12027664488512300269574) (lf 116557293158484) (lf 12027664488512300269574) (lf 12027664488512300269574))) (node (node (lf 1237127) (lf 15906726061) (lf 918836583665713204) (lf 1237127)) (node (lf 103914386186389) (lf 3408183) (lf 128650377510976) (lf 103914386186389)) (node (lf 8707709974640019669132) (lf 9060515880) (lf 747674509863337996) (lf 8707709974640019669132)) (node (lf 1843345) (lf 85769423487004) (lf 1843345) (lf 1843345))) (node (node (lf 918828891648401540) (lf 1941693) (lf 7517028404) (lf 918828891648401540)) (node (lf 2886000675) (lf 3440987) (lf 747674506507681800) (lf 2886000675)) (node (lf 62125695672337) (lf 117653515960331) (lf 720660610156855322) (lf 62125695672337)) (node (lf 1761367) (lf 8265123215508996046876) (lf 1761367) (lf 1761367))) (node (node (lf 11879456909) (lf 3293455) (lf 7517028406) (lf 11879456909)) (node (lf 88859811084653856798556166) (lf 3539307) (lf 738678302235164680) (lf 88859811084653856798556166)) (node (lf 1396180759362289702) (lf 116553870213131) (lf 792723700276658212) (lf 1396180759362289702)) (node (lf 15101305045) (lf 117653516058664) (lf 15101305045) (lf 15101305045)))) (node (node (node (lf 873787397950718084) (lf 1603336999258325028) (lf 94565516623916) (lf 873787397950718084)) (node (lf 10738647188) (lf 3375405) (lf 1008923970718318656) (lf 10738647188)) (node (lf 26941055131661) (lf 981870486713761803) (lf 6124985642184786214924) (lf 26941055131661)) (node (lf 128656552321218) (lf 1008926169741606923) (lf 128656552321218) (lf 128656552321218))) (node (node (lf 9740061023700435124228) (lf 13503521126143666798638) (lf 117653516058676) (lf 9740061023700435124228)) (node (lf 121506572181645) (lf 3506491) (lf 1008922872280514644) (lf 121506572181645)) (node (lf 3288719399) (lf 94562295316491) (lf 6125057704176870785044) (lf 3288719399)) (node (lf 6107619411) (lf 1008892084880850972) (lf 6107619411) (lf 6107619411))) (node (node (lf 647179) (lf 925761) (lf 102262098051126) (lf 647179)) (node (lf 11476983971) (lf 3318163) (lf 792714901499052040) (lf 11476983971)) (node (lf 11879694508) (lf 7516618763) (lf 765696603746287642) (lf 11879694508)) (node (lf 189122443157590) (lf 1053928082228723740) (lf 189122443157590) (lf 189122443157590))) (node (node (lf 1543675923) (lf 3440925) (lf 102261427011642) (lf 1543675923)) (node (lf 26940786663461) (lf 3482023) (lf 87965628104712) (lf 26940786663461)) (node (lf 12550824091) (lf 119852807749643) (lf 909818389160575014) (lf 12550824091)) (node (lf 14832738461) (lf 6845628456) (lf 14832738461) (lf 14832738461))))) (node (node (node (node (lf 548869) (lf 15034171606) (lf 116555749425192) (lf 548869)) (node (lf 12013756563) (lf 3244321) (lf 1008908577824047162) (lf 12013756563)) (node (lf 1333091880732491784) (lf 3449251) (lf 765703198936973320) (lf 1333091880732491784)) (node (lf 12684992669) (lf 128649974513675) (lf 12684992669) (lf 12684992669))) (node (node (lf 4630618117) (lf 61030076604459) (lf 1008900881242652716) (lf 4630618117)) (node (lf 1286173) (lf 3375413) (lf 119853613269056) (lf 1286173)) (node (lf 103915460059301) (lf 3489988619) (lf 6272568601973985820684) (lf 103915460059301)) (node (lf 1495237412451287052) (lf 128649974808587) (lf 1495237412451287052) (lf 1495237412451287052))) (node (node (lf 42334217805837) (lf 1666396739890462770) (lf 128649974513716) (lf 42334217805837)) (node (lf 8117414157133615890572) (lf 3293511) (lf 123152819322976) (lf 8117414157133615890572)) (node (lf 11745452199) (lf 1053936877918584843) (lf 6125039690877872898070) (lf 11745452199)) (node (lf 1744981) (lf 85768618377244) (lf 1744981) (lf 1744981))) (node (node (lf 11678122118) (lf 3178761) (lf 7516717110) (lf 11678122118)) (node (lf 55528357437477) (lf 3457381) (lf 792716001010696200) (lf 55528357437477)) (node (lf 3959873587) (lf 123154362794038) (lf 6494001599448057430048) (lf 3959873587)) (node (lf 190221619118106) (lf 123151745187880) (lf 190221619118106) (lf 190221619118106)))) (node (node (node (lf 1335429) (lf 6913040483) (lf 123152013983784) (lf 1335429)) (node (lf 14295408787) (lf 3326247) (lf 102262098411578) (lf 14295408787)) (node (lf 102815948431523) (lf 3383707) (lf 91265370996744) (lf 102815948431523)) (node (lf 14161633475) (lf 981901273039798283) (lf 14161633475) (lf 14161633475))) (node (node (lf 188423) (lf 129758144512170) (lf 4295409716) (lf 188423)) (node (lf 1279038238836817932) (lf 3506485) (lf 123152819290176) (lf 1279038238836817932)) (node (lf 6936768500368374268044) (lf 116553870016523) (lf 7453178237092054122508) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 7517028363) (lf 7449731147) (lf 7449731147))) (node (node (lf 112710479126669) (lf 7986798647) (lf 123152819290164) (lf 112710479126669)) (node (lf 53330676293661) (lf 3227993) (lf 128650377511014) (lf 53330676293661)) (node (lf 26941055115281) (lf 4295393291) (lf 6494001593950499291158) (lf 26941055115281)) (node (lf 120960574963860) (lf 918820093407363100) (lf 120960574963860) (lf 120960574963860))) (node (node (lf 2214731785) (lf 3293453) (lf 119854284357686) (lf 2214731785)) (node (lf 11074289796) (lf 3441003) (lf 747682203089190920) (lf 11074289796)) (node (lf 169328347856916) (lf 981886979388424203) (lf 747687704002871332) (lf 169328347856916)) (node (lf 14698504347) (lf 1008908577555300392) (lf 14698504347) (lf 14698504347)))) (node (node (node (lf 1335443) (lf 15772442787) (lf 94562295382060) (lf 1335443)) (node (lf 10256777031044682629126) (lf 3195179) (lf 116554944118848) (lf 10256777031044682629126)) (node (lf 1053944579064430763) (lf 85765531074571) (lf 96762929217544) (lf 1053944579064430763)) (node (lf 12027736546106338197510) (lf 116555749425163) (lf 12027736546106338197510) (lf 12027736546106338197510))) (node (node (lf 1368199) (lf 15906480301) (lf 102261426962484) (lf 1368199)) (node (lf 103914386186381) (lf 3424567) (lf 112157703061580) (lf 103914386186381)) (node (lf 8707709976289488437388) (lf 6711214091) (lf 7453250294686092181516) (lf 8707709976289488437388)) (node (lf 15034056848) (lf 774704901438930972) (lf 15034056848) (lf 15034056848))) (node (node (lf 139275) (lf 1810621) (lf 128650377510964) (lf 139275)) (node (lf 11208532131) (lf 3473755) (lf 76970511663112) (lf 11208532131)) (node (lf 35737416572945) (lf 119852807651339) (lf 6125057707475405668378) (lf 35737416572945)) (node (lf 48934106488855) (lf 1008892085149630492) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1187981) (lf 3227927) (lf 981886979388473402) (lf 1187981)) (node (lf 95668720124038) (lf 3285391) (lf 747685501624123400) (lf 95668720124038)) (node (lf 1531963) (lf 117656804573248) (lf 792724798446108710) (lf 1531963)) (node (lf 15101304989) (lf 119852807749672) (lf 15101304989) (lf 15101304989)))) (node (node (node (lf 872488965) (lf 195719848296484) (lf 1008900880973955116) (lf 872488965)) (node (lf 50031738724379) (lf 3440941) (lf 117654455763008) (lf 50031738724379)) (node (lf 11068262641749675245580) (lf 1008892084880637963) (lf 6272559594774731063308) (lf 11068262641749675245580)) (node (lf 128657491853515) (lf 119854284357643) (lf 128657491853515) (lf 128657491853515))) (node (node (lf 106507) (lf 13503521126143398363182) (lf 119852807749684) (lf 106507)) (node (lf 6936696433977169445004) (lf 3522875) (lf 117655261200470) (lf 6936696433977169445004)) (node (lf 3154468903) (lf 918828887084204043) (lf 6493992585651732906004) (lf 3154468903)) (node (lf 14430150867) (lf 8264979100320919928860) (lf 14430150867) (lf 14430150867))) (node (node (lf 81605370723245044590002182) (lf 794689) (lf 116553870213174) (lf 81605370723245044590002182)) (node (lf 12013887651) (lf 3514795) (lf 693636807732150280) (lf 12013887651)) (node (lf 11879694480) (lf 9060220982) (lf 7453250302382673575962) (lf 11879694480)) (node (lf 189122443157588) (lf 94562295316520) (lf 189122443157588) (lf 189122443157588))) (node (node (lf 10134659219) (lf 3473693) (lf 102262098100282) (lf 10134659219)) (node (lf 22542605918217) (lf 3359091) (lf 909815090625380360) (lf 22542605918217)) (node (lf 12550758555) (lf 9060515904) (lf 12550758555) (lf 12550758555)) (node (lf 15101288663) (lf 128649974513704) (lf 15101288663) (lf 15101288663))))) (node (node (node (node (lf 548899) (lf 1843297) (lf 117655261069352) (lf 548899)) (node (lf 14161240211) (lf 3162407) (lf 1008908577958264890) (lf 14161240211)) (node (lf 90067113590792198824411146) (lf 3187075) (lf 91264028819464) (lf 90067113590792198824411146)) (node (lf 1532079) (lf 112156897542155) (lf 1532079) (lf 1532079))) (node (node (lf 10000375941) (lf 1630363545429098570) (lf 1008900882047959084) (lf 10000375941)) (node (lf 18143888236565) (lf 3391797) (lf 123152013983808) (lf 18143888236565)) (node (lf 130303739125901) (lf 9060220968) (lf 6125012663782550487052) (lf 130303739125901)) (node (lf 13758980237) (lf 9060614244) (lf 13758980237) (lf 13758980237))) (node (node (lf 80999653353768227677749252) (lf 1728691) (lf 7516717108) (lf 80999653353768227677749252)) (node (lf 2214846491) (lf 3457357) (lf 123152819339360) (lf 2214846491)) (node (lf 1433771) (lf 94565516541963) (lf 720658411133599766) (lf 1433771)) (node (lf 46734814781461) (lf 85768752594972) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 1187857) (lf 3227913) (lf 112157702848566) (lf 1187857)) (node (lf 55528894308389) (lf 3539301) (lf 82468069883912) (lf 55528894308389)) (node (lf 12550824099) (lf 123151745204235) (lf 6494001601647080685604) (lf 12550824099)) (node (lf 1558295504352788506) (lf 7516618792) (lf 1558295504352788506) (lf 1558295504352788506)))) (node (node (node (lf 1597573) (lf 7181475939) (lf 123152819290152) (lf 1597573)) (node (lf 14295474325) (lf 3408169) (lf 1053944574903140410) (lf 14295474325)) (node (lf 129204227498147) (lf 85764591550475) (lf 91266847391752) (lf 129204227498147)) (node (lf 15235375299) (lf 1008922873824018516) (lf 15235375299) (lf 15235375299))) (node (node (lf 319495) (lf 129758144315562) (lf 6711328820) (lf 319495)) (node (lf 103914654638235) (lf 3522869) (lf 7517012032) (lf 103914654638235)) (node (lf 8707709976289488486564) (lf 123154362794024) (lf 693631315811188748) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 128650377510923) (lf 7449731143) (lf 7449731143))) (node (node (lf 112711552966797) (lf 7986667575) (lf 6845923380) (lf 112711552966797)) (node (lf 10625756950164884652048) (lf 3277145) (lf 666609712007053320) (lf 10625756950164884652048)) (node (lf 62125695672361) (lf 116557292929076) (lf 6125039693076896153626) (lf 62125695672361)) (node (lf 14295908500) (lf 8265096193911231774748) (lf 14295908500) (lf 14295908500))) (node (node (lf 3288473609) (lf 3162383) (lf 123152819290166) (lf 3288473609)) (node (lf 11544076420) (lf 3457387) (lf 84667093172232) (lf 11544076420)) (node (lf 1387137825643986964) (lf 112155286831115) (lf 792723698934480932) (lf 1387137825643986964)) (node (lf 14832853205) (lf 112155286831144) (lf 14832853205) (lf 14832853205)))) (node (node (node (lf 1597587) (lf 195719848542276) (lf 1008900880973856812) (lf 1597587)) (node (lf 117657878806662) (lf 3309867) (lf 116555078336576) (lf 117657878806662)) (node (lf 1053944579064422562) (lf 837755296490422283) (lf 111055641034760) (lf 1053944579064422562)) (node (lf 58829979623499) (lf 1008923970718318603) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 9740061023700435124228) (lf 62129856929895) (lf 102262098051124) (lf 9740061023700435124228)) (node (lf 121506572230797) (lf 3359035) (lf 8265123246295321624660) (lf 121506572230797)) (node (lf 1433647) (lf 9060614184) (lf 765688909849247756) (lf 1433647)) (node (lf 1728595) (lf 774704904660156444) (lf 1728595) (lf 1728595))) (node (node (lf 253963) (lf 15839494332) (lf 102258876825654) (lf 253963)) (node (lf 12013838499) (lf 3490139) (lf 738671705165299720) (lf 12013838499)) (node (lf 62126769446953) (lf 9060515892) (lf 6493992588950267789338) (lf 62126769446953)) (node (lf 14430126230) (lf 1008892085283848220) (lf 14430126230) (lf 14430126230))) (node (node (lf 1319057) (lf 3293463) (lf 1008908577555349562) (lf 1319057)) (node (lf 11678310534) (lf 3309935) (lf 765699900402040840) (lf 11678310534)) (node (lf 172627285393434) (lf 117653516058635) (lf 792724798580326438) (lf 172627285393434)) (node (lf 14832804045) (lf 123151745286184) (lf 14832804045) (lf 14832804045)))) (node (node (node (lf 1409359877) (lf 61029808136231) (lf 94564711399468) (lf 1409359877)) (node (lf 119857237680274) (lf 3457325) (lf 117654589980736) (lf 119857237680274)) (node (lf 1351106279510458380) (lf 85769423388683) (lf 6493920523659648335884) (lf 1351106279510458380)) (node (lf 128657491845314) (lf 123152013983755) (lf 128657491845314) (lf 128657491845314))) (node (node (lf 221195) (lf 811091) (lf 123151745286196) (lf 221195)) (node (lf 8117288054694580748428) (lf 3350935) (lf 1008926170144309338) (lf 8117288054694580748428)) (node (lf 7449468967) (lf 1008900880973791243) (lf 6494001592850987663380) (lf 7449468967)) (node (lf 14698586323) (lf 918820090991345692) (lf 14698586323) (lf 14698586323))) (node (node (lf 1187975) (lf 3187075) (lf 117653516058678) (lf 1187975)) (node (lf 15235113123) (lf 3375461) (lf 720658405899026440) (lf 15235113123)) (node (lf 11879678096) (lf 4295409675) (lf 765696606430642202) (lf 11879678096)) (node (lf 1794139) (lf 1008900880973791272) (lf 1794139) (lf 1794139))) (node (node (lf 10403094675) (lf 3490077) (lf 918836586081779770) (lf 10403094675)) (node (lf 26940786663433) (lf 3391859) (lf 792723697592205320) (lf 26940786663433)) (node (lf 846779546229620890) (lf 6711410699) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843419) (lf 7516717096) (lf 1843419) (lf 1843419))))) (node (node (node (node (lf 1106053) (lf 1843421) (lf 1008926169741606952) (lf 1106053)) (node (lf 1220629) (lf 3211559) (lf 1008908578629353530) (lf 1220629)) (node (lf 90068884478223274941366282) (lf 3219847) (lf 91264163037192) (lf 90068884478223274941366282)) (node (lf 1523886) (lf 1053954470104891403) (lf 1523886) (lf 1523886))) (node (node (lf 11074183301) (lf 1630361895557480490) (lf 94565517000748) (lf 11074183301)) (node (lf 18143888236557) (lf 3424565) (lf 123152148201536) (lf 18143888236557)) (node (lf 103915460010125) (lf 4295294987) (lf 6272586616372495335436) (lf 103915460010125)) (node (lf 14832738445) (lf 7517011979) (lf 14832738445) (lf 14832738445))) (node (node (lf 81000833945388945089052676) (lf 15168323762) (lf 119854284357684) (lf 81000833945388945089052676)) (node (lf 2214846487) (lf 3490125) (lf 1053965465624068192) (lf 2214846487)) (node (lf 1433767) (lf 3624304651) (lf 6125057705276382412822) (lf 1433767)) (node (lf 48933972254741) (lf 1053928081825726492) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 1140957193) (lf 3260681) (lf 1008922871206674486) (lf 1140957193)) (node (lf 55528894341157) (lf 3424615) (lf 720660604922314760) (lf 55528894341157)) (node (lf 102266595197074) (lf 9060614198) (lf 747687702660694052) (lf 102266595197074)) (node (lf 14698569931) (lf 4295409704) (lf 14698569931) (lf 14698569931)))) (node (node (node (lf 1204359) (lf 7181492323) (lf 7517012008) (lf 1204359)) (node (lf 14295408773) (lf 3457321) (lf 981901273039798336) (lf 14295408773)) (node (lf 129205167038635) (lf 774704900767711243) (lf 96761721257992) (lf 129205167038635)) (node (lf 55531042086981) (lf 116557293060180) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 581639) (lf 15906726093) (lf 7516635188) (lf 581639)) (node (lf 86322065875085) (lf 3359031) (lf 7517028416) (lf 86322065875085)) (node (lf 8707655931444491223180) (lf 123151745089547) (lf 6272613637970259607564) (lf 8707655931444491223180)) (node (lf 1843405) (lf 1008892084880736284) (lf 1843405) (lf 1843405))) (node (node (lf 918820095555379332) (lf 1941725) (lf 7517012020) (lf 918820095555379332)) (node (lf 1335331) (lf 3359067) (lf 720652908340805640) (lf 1335331)) (node (lf 62126769446957) (lf 116553870114827) (lf 7453205266386399789082) (lf 62126769446957)) (node (lf 14765695124) (lf 963856089681149980) (lf 14765695124) (lf 14765695124))) (node (node (lf 3288604689) (lf 3211535) (lf 7517012022) (lf 3288604689)) (node (lf 56628540153895) (lf 3506539) (lf 909811792090447880) (lf 56628540153895)) (node (lf 169328347742228) (lf 116557292929088) (lf 792723699068698660) (lf 169328347742228)) (node (lf 14832853149) (lf 116553870213160) (lf 14832853149) (lf 14832853149)))) (node (node (node (lf 1597603) (lf 195719848542244) (lf 94565516607532) (lf 1597603)) (node (lf 1237141) (lf 3326251) (lf 116555749425216) (lf 1237141)) (node (lf 26941055131685) (lf 85766202163211) (lf 6051198665889813790732) (lf 26941055131685)) (node (lf 119860459299010) (lf 117656804786262) (lf 119860459299010) (lf 119860459299010))) (node (node (lf 1188959098322862084) (lf 110620845065368920025317422) (lf 116553870213172) (lf 1188959098322862084)) (node (lf 103914386137229) (lf 3440955) (lf 1008922871609426004) (lf 103914386137229)) (node (lf 3288719403) (lf 94567060111404) (lf 7453178241490100633620) (lf 3288719403)) (node (lf 6107603027) (lf 85766202359836) (lf 6107603027) (lf 6107603027))) (node (node (lf 385035) (lf 925793) (lf 1008908577555300406) (lf 385035)) (node (lf 15235063971) (lf 3539291) (lf 747678904554258440) (lf 15235063971)) (node (lf 62125695639569) (lf 9060614196) (lf 6272640667264605274138) (lf 62125695639569)) (node (lf 53332287348821) (lf 85769423978524) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1450129) (lf 3375389) (lf 102261292793914) (lf 1450129)) (node (lf 95668720124038) (lf 3342703) (lf 792721498568917000) (lf 95668720124038)) (node (lf 1414162721943142426) (lf 119855827861568) (lf 792724799788285990) (lf 1414162721943142426)) (node (lf 14832803997) (lf 6711410728) (lf 14832803997) (lf 14832803997)))) (node (node (node (lf 2483101701) (lf 13208400242012121219110) (lf 94565516705836) (lf 2483101701)) (node (lf 119859250954395) (lf 3506477) (lf 117655261069376) (lf 119859250954395)) (node (lf 1351104630041640972) (lf 94560953106443) (lf 666609715362562060) (lf 1351104630041640972)) (node (lf 42336231399437) (lf 123154362843232) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 352267) (lf 811059) (lf 6711410740) (lf 352267)) (node (lf 8117414157133615939732) (lf 3547567) (lf 119854284439642) (lf 8117414157133615939732)) (node (lf 11879702699) (lf 94567060504620) (lf 6125012669280108625942) (lf 11879702699)) (node (lf 14295916739) (lf 981870486714056732) (lf 14295916739) (lf 14295916739))) (node (node (lf 1433745) (lf 3318163) (lf 119852807749686) (lf 1433745)) (node (lf 1351717) (lf 3391845) (lf 738672804676943880) (lf 1351717)) (node (lf 3691421747) (lf 116553870131211) (lf 6125057710773940551712) (lf 3691421747)) (node (lf 190221619183690) (lf 94564711235624) (lf 190221619183690) (lf 190221619183690))) (node (node (lf 10403111059) (lf 3522845) (lf 8265096210403906191418) (lf 10403111059)) (node (lf 26940786647049) (lf 3539315) (lf 90164651393032) (lf 26940786647049)) (node (lf 12685107373) (lf 9060532288) (lf 12685107373) (lf 12685107373)) (node (lf 1843415) (lf 112157702848552) (lf 1843415) (lf 1843415))))))
set_option maxRecDepth 524288 in
private def p10100 : Prog := (q (q (ReplayFast.packedGroup 6 0x546118815080d301b4034414380e60eaa08fc21d05ed02e601280b881b3050c06c40f18346064c1d380f1034200ec020803f0462047c1a24001843a00020abc00d0331047e0738157023d05de01e803f02ed068e0c983ad01e2064c0d0824f007a010401d83a7044e0bbc16382d50346078c0c7839b06060e4a0c9c0f104b2064c0d083830462077401d803f06720df4073811e832701040eb81a1008200ec0c941dd808200ec0abc157053d06860d0803b007e0e14119822f06820e9c1d181dd023a053419941dd80820a6417481d78b4e0bda0d0c03b007e06840eb8389045e0eb41a2822701ce0ad417841d784660e220d0c1a103ae08c41198387044e083417582cb034e0ca20d0c03f0076039c08f829905d2089c12c81a083af0cec1178343044e083417582cb063e069e072821683430e0c117836c83270bbc0abc2c7034103c61ac82590695004e16f828c8007004c00480ea800300040014091804e0242068c1f10395021604280d0801f003c07e80f082a3043c096410783ba080a078c0fb0add0186152816e80bb031c2a64031843a08ea002c0e7043500060028001032500460e98546801f15a407f8574800f07a40788107001e00c4003801101d603c40308033034e017410181bd02a20e4202ec1570722095c1c64031800e0044075806100ba00cc0ad80310366164c0a8c36f069a0e3c0aa80e50ac900c602e83910b2606ca007c0f10062003c0a881d50742075c1cb415181e2003c083836705160ea2007c10700c201740ad800f03de05540a8837e8517092c0da815106ae0e940af80e5041604bc0b4415180c201740ad800f02aa0d241bd814b82be039411b400f800e004407581c300ba00cc007856503660c842b981c70a7a02442c2814a820f054408382570751041e077810683df0d6c0aa836683d3018402e80070022056c07581ef01e207a4137c0f901f6144a11bc301061507be003801101d60174030815b0066142c2b5857701fe03c20f4c50101fa01840038011034e03ac2b8418d82be0394105830b0496097a0abc031037607520a8c36301de0e7a0a5c33701c2039419f413b83de0952083c25b06b503c6196825b0649000e00180f081a307a405040c38302160a01cc18d048d00b6017821d0082088c0688039005a03c409d828b02a20af411b40398186041c14b8039057a09bc0ab8236818705340a5859b046d03060c180c1018601f405042ed85da0b4a190c321066203841aa432181ce038c19042cf859e02a22d3c235041e08922d2c0e3029204822d1c21706030c0417245a185c60aa22cfc15f02d5166e16c82708b33083410b458d832a0892267c0e30615036e06d80dd048d034e06980f2875701440c1804e808b008c022406f80ee06ca034c06900de133a1c0c14500c5020e04180a082bb01fc04a415982ba017c0ac430b8416085a184c1f103910c160de8592860706f40e4405180e60142180c2ad02d10bfe0f681bd03950bee0dd81cc85f3163414842f7875609641c042f582fe0952173c14f02390b8604480aa856b0a8408f4285850a09da0bbc16102ed0a06020803b0341089e020803f044d09b601e803b019602a2113c20d044d09ae0db81e484d301040d5805a84cb009c0754193832609b401a40c383e6030a12ec141034d09460fb8254834f01dc0ad4047806e09a4023401b80ce006c01b41198376164a03dc07b0129011603780a70232011205cc0730172069c02741f580b60a020c3c1f504a904be17982a2825704bc128812a82e70a0c1328036825305cc0c34045808a09ac08341278252049a016c02d0569000e0178002827704ec12e4035805200d201bc029006d041e01f8106832700bc0c94045807601120c8c02f032103c601680f0812700ac04940478076011a16dc30305cd0ace18182b285970c0c17042bf86020b2a02dc30500b50aee15f82ba855b0afc15642a1857e0a8213fc2bf04fd0b5616d82d4858f0b6c163427d85b609f2176c2f905d90b1617c82c485c70be417142f386160bea174c30b05d10af615e82f685b30b6417a42cd85e60b32121c2ff04850bee17d824281eb00cc07a40958062025207bc03301ed049e0938254860f08bc12a42fd823e0a7615480bd85f20a7205dc0bd04a602ea161c209040509b6160826280b709b402d42b58b3203c214ac30905fa090a137c26f00b509a61328268820b00fc082426b852a0b64135429385520a3e17c828e84e309c402d429182c205aa144c16102e90a1e182829084cb0c04132428586160ad212fc2430b360b7212ec03f005a03442cf8107050e00e6183829280070a14144825d04be098c16180030071167e06880f084e70c0413940038006064a2cec14701e700cc07942c1860a0b02140c2810199166e18582fa8b330a2402d825f04e103b60a2811281d303a400580ec8b2f01fc05045958066051c06980f28b2707d40e4458d8b1a0ad2152c3090549035606a80188b23055421342af86160aba2c7c1bb03ee02340e5458d86160a8a2c5c15f01de05c2167c2cf061609da130c261059e077a2c4c2d505b60ae22c3c30b059d0a9e18182a681af051408840d581aa035c1234585846607e40c182548b0707e412a40d981b2044216fc30905bd16060d880628aff021404e40f781b2050c07b457d8372077a2bdc0ef0201) (q (ReplayFast.packedGroup 6 0x3e00781a0805f0bc40a4802e8287083425683f7029a1072033c067045210fc070841c81f3096c212401182f2020a007c143001e004407c821703a61382008c4ff03a6137a007c00f01fe03f400841438436074c2a4814309c5088e07783b4807300e40cb421b842e15ba106c20d02921642106c3df029e103a0b2c165091104c610d830a81d7096421e40db81b601c200ac0150141009e0138017802e03aa082c1610419009601281308087010c2d24025804a0412003c1bb000d0456007821709fd0416038810500be045210cc25907b5085e007850701f2143a108c25b081906460d78196831f063c12c825b0985063e17284a482a308ac1168211032d034e0a8802501a504b60c7819080e301c4096421589aa03e426b41a1834209bc28080fd0ae106862bb81a10ad506ce111850880eb01d40d94103851a040a0b2c3d7013612fa04ec17f02ca042c04e817c827f039411d4131826204fc099417581de1102033c2970452038c209402380ce008a023c03d02e9008e011804682a308c40a8420f830a018a106c15f08b1065610781948403083411f40dd81ba08b20dec1bd052107be0dc818c83cf0b3c0f241bd81360bb2064c1830379001e00380c881e7001c0794027800e009a00cc00700310736003838080c7001c03141cb800e16020dec233009a04c20d3c1810275039e073823681f714f426c80fb0a75050e07d854a817702fc0a180ba800f001c0e581bd034e0cd41d2814b06ad072e12c83a8837b001c12c8366834f0964003c325000e069c0ff8372834f001c1bd837f03fa0ddc0dc83490416069c16e828b06b5068607f850a833306f42bf418b842a089a0bac03b008214aa0b6c1e70315032600c81cc818b083c11a819480bb017406280c90a85017602e853e818f05d427380c709b505a60b48545018a15020b4c0c9018e1542079c21104260062049c14901c603ca01ac16d04b608040ff818304a605fc163819902d212f4240840707a212d404982a3055e00d4234416984a60b1c0d083bb08fe121404483eb0906082c0b441a183420f341ea81b702c20ee412583af006a0ac414a820b07a5068604d81a1096e119c14482b708020acc01a416d833207fc0c1817f04a6072c23a83c1094e0b1c2488089094a082c0b683f4839708040c1819902fe094c0e583bf094611cc163848f011212841f9820b02db03940b641cb84ae094c0e582c7092d072e12b8199030605fc1e4847b0343026c04982e9054506660ff81a103fe068a09cc259090d023e0dd83088033022c0478018818704e40614189807606220a3c1f1039d00b60d6802c81ab07ac1014027804e035207ac14701e9030e0cc82330185020604781cc80f707c4040807b039506a62298259088505b610b85a102d9069607080e3089d05b60b0816c82d3039414281a682af0af40b74139845e030a09bc0e705be0a940d482168253031c066412184160924121409d80fa027208bc02503dd0416012804e81ef03dc08284f701f6158a082c0ff01f213ca07bc56109e203f42af408582f60212079c121042d034e118810f02fe04c2057c5a10431004e009859880db046c14e816880cb0604128403380fa02ba00fc1a502ae0142000c03300ee147c28e80010a3a00cc032805f099a034c28b80f3003d00ce019851e8003146409c84cd01fa01b400085208067148426680f70066146409c80fd00da0002019c1470066018a07bc25d0a3903ce131828700be034c28b80f301ee033c082851a80db01b42664105826e045c0948104847f06e40ca422987c20a5c1fb4225841e16320cac195044a077a111c503044614320a8c10f02fe0544038c13100e2013a113c3e30892038c20a4215844e108c070840a835308fc0b4403780d600da0c8c20b04be0852017c293060100ae0c18250805300a4015802f09c905d606480c509b905c60f68254800306b40004035849603bc0b8401f803e00d206bc0db01ad00d607f80348103020404a416382c605d20c4c03f007a149a089c0890b3d02be057809c822306a40c48190808f067c02340dd8226044406e822882e3058c0b8415182fe0542181c1ed060501e6063807881270224148407980f2024a18fc1450229062e0c581968603038408041f383e60952179c23104a90a860b0815f08ad0486150812085d3161c17442ed85e60a8a0ccc19905da129412c84c285db066412d82e584ae12b2123c15f0b4506661238199041a0b540eb815f05da0964172842485db091c16a81d702be0664106841b05cb039c2d1424784b6095c20f819908c6075c073815f048e05a2150c2a105c9091e2d08598843f083c125823501de087a112c2ed044907060e0824685e7161c0f042f182be03840b442ef85de106c0aa83dc85df053c0a683f485d306dc0f042d588da0964230408d83ee0232163c1bb0391023604681ce857b1684185422781ce089a15ac01302010a5e07380e507b504be0af812f0b3d0a2e0af824b05e50a162d0816e8477057c0b44039831600e2113c0e507b9086e2d0816c83df01cc02741e981ca0c2a0eec2e1050a05da09fc13f0229005600a819c81d70034075416b810e05aa0ebc1a10347096412d844a834310f412b84448333066412d8259098d06662548257096100b609b802c818307cc0604045826e01120c9c06b0199) (ReplayFast.packedGroup 6 0x165c04c401f81ea00e407d8097006603d401c8115001e010400f805d043a05a201cc007024200e40dc804784b20fb41fc80c507f501060d08115001e03dc01b81d905920afc1608283022203340c981530a2100fe0ff803d00be06bc08b81fd009e002404a82c3013100f603980628073096401bc49f07e210e401b8038807707f40038225032a0bac0da8241054e05ac068403984ae126201bc037003e126c01d801d007a021c06881b5007100f624d80e502ae007a01dc01f036e00e60c6845c806f07f40034035860a04640d782028027004c080402b846207f40e581af02120542012c4ed014e134a00fc49d04b212ea00ec4950926116c21b814b07dd00560ba842a800300040fa40118002016a006c00104e1001e0038447098212fc105840901ca091c2354007800e096421d400784b20fcc25084a301ca082c123845e80030004193800106960d740038339007600fc17880e105f90006000800704b20d12000c001007600fc006801101960cbc00a827b017a0b9c0904015800200f401d801506560b841914015800200f401d801e80230034008814f02410046000803d007600fc08e82170151003600680e1010100360a48001007a00ec01f811b05360a7c153827d04da0044170800d02de0d940a3835e802300040a4803b007e046c14f827d04da0a642c3803d008203ac0fe835304d602ac0a3834e800300041898001000e0c3c18b8311061a00360af803b007e0524070806c800f00040128015004a0034015801d000e0104078803506ea15f416982d7058a0aec008817f030e0a041b64035801a009400e8007006a00f4020825b072a06e40f282d1054e0d94197813f073900d601e804100760d4c1a580eb06a2032c0dc81e68057022c1cc4025801a00f402080f1003a07c417a802505ae078c1a9836b028e01ba012c0f1003a07c417a8001007a09fc15d802502ee058c1a34025807a00ec00f8314803b00f4020801d04f209dc153858703c60034000831906a60e2c044859f06c1007600e8001007a00ec18b834b05c20dc200ec001003a096418e401d803a00f401d82e10101007e0a380aa803b09641c94011869605dc1b4400d801a07f40d1834a801b004401e803b003a007c006836902fe00d41b882e1011209e4153859e801b096c0fe801f003a00f401d8025055609f41708173001a02aa012c1fd0b3e044c0068172803f07f41b2825b06b9007600081fd002b0c6c000825b062d00460008011002a07f412d831a802b005400e81fd01d60034037401d802a00f401d81fd01d607740b9401584b60046000803d00760c5c1a58177057209f417080ab06e2003604382fe8003003400a801d003e000400a801104b600f4020833d06ca03ac078806502e609ac16882a705e20cba00fc25b0731007600e8000802b000400a8379003b03c40d3401586ba004419c8001007a01041a580f100ca0dc413582d1054e0bc419340018002004401580150312007c01580110002005401f803d0aba0074078822a803b00f401f821305ee156410e859d0aad005601e803b01b2035c0e6816d00961494296811f0a510006008802500560074051805300b2015c01d803f03d603542cb80a10106005401c81d10a4601f411081f9060e000405685350a5e01e413a827305b20a0c11c8257025100ae008802b003a004401e8041007e156c076814501e2037200ec0b3016a0072015c03b008200fc2998047004b021406b4011804a0044101800700e10046061802b00760104008803f0a66042c0878037008d0046008810f004a066a008c025005606240088038804b060c012402b830600940248055009a060c01e8041007e01c40fb802b05e604940cd855a80e300f40208071073204dc0b980eb04d616240bb407180fe01c4045c25b06f101c601e804100e209aa03fc25b06e101c6038825b069501c616b82bb02ee096c1b440498092083a02ac0b5030600760788254801b0074006405183fa066a00ec18300e1003607881af03e6082400680b10132060403f859703f60252006c181040a028c04580b700a200240068099003a02540fd8196803b015401e80410a6e153c00e84ee81170bdc01e803b007e149c06c85250a5a0874294408184b20d62038c0f103e501be17c8176806b03c40b8402581e204ea005c4c501de11b2003c1190376163c16382fb0606022c012806f00e2001c04e824f004e00d40054071849e00d400b80b9026501be08c808f00dd009617d808b058e093c0dd80810b1e046401a80f3004a034c038810d000e059c0e0402585f6022c0dd80268017009400580da81ff083422840fb81f6085407f80fd0a7104e612c84c4825f096c257412d84b20fda071c14901c6074a073c15f01cd04861fe821107fa048409c840482430f940fe840907d204b4201821b07d2057c15681fd081206e42088121081d04b61f4824d07ca04b41d8812f081e082c208421b8b3e051e0438146825b0fa40ff8405049a07f420481b907ca057c0468403035e0ffc208812d081d04e612d81ff081903ae075844a826f04e423a410381ca052409b8102842f09f414f420d885e03bc1f2417b84b605ce2488259097101ae274855301fa155201bc17b063d007600e806a8043008401b406b80d605cc06641d3856a133a0bcc25907c104be0db8089025d))) (q (ReplayFast.packedGroup 5 0x95c23040118022003a009c001031d0046000818f0026039400d81050b46082c008401b84ae09641508237094d0066057823a801703a401a80190016070c0ac800105de062c2b884fd03b60b3413380750ada00842b0401984ae002e00780190242000400d84ab08da002c017401b8036021c00c812104b603840b782a905c612b40f484ae803700140e74019883e000407c401784b604e200ac0010027048412b825907e9004609784c4801f00040eb400980120722003c01d000205ea002c00503e2001c083400d848a06640be4009837e00640e7400785f606ec04b81d4800b07b400340038496162a000c001001a07f400381af03fe00440018259000a108420b8429083207bc21340038002056407a81fd001a06bc0ff82c3002203dc0d0820700ce00dc007809700f6057404a80fb003a01ac00481c7014a02ec2b680030acd0046090821902f204b412c83e701ce0fe2002c00501fe114422780e3088900160d28159000a11bc232847108c6082c0f481490126168c16e856d033e09041304005834a0bc4154828f000a050c2bd84c8800b0bc41518587055202f4171815f000a133c2d184b3095e08f402181030b4a008c0ef400d800203a2001c003029205341e4400384460eca000c01f0002081c0934001803e07f41038017000208c41798123032208b2000c1ff003e000c04a81fd0586037c00381cb030a02640608087004e06d4000800d0022004c0b782a905460b8c2c381e102ca166418584ca802706a407f8013089d004612c8011007e06f40b083c302620f12008c1a9087e0054009400d803e000c0fe81ff058602540d78099004e06d40194001803e000c0fe81ff058602540d78099004e06d4019801f000607f40ff82c30b2a005c04a819d035e072c0c280c1028a026404881c304ca033c01381b5010e027c09a80df000e0814000802b007a096401d400180d200a4000805d001a004413182c90036076c2984011802209a40d68578801b13cc281850509d606cc02284d0800301a401480fd018e0104006802d0002055401c803f00290036034813d0052031c0168041001a000416c8031004901060d581ad0a2900b627a84fb005a13e201ec3cb07ae0f3c10083d880770f1c1e283bd00760eda015c1fd000e00ac0fe8007003e037c01c803d007e096423e848b0076123201fc45508ee063423c403d886206a421980c5086900e604d81bd03c206a416882cb05b61664227844d043e10b2019c0070057011c090401f803e01dc00f814102b5007e00f812b0362073200fc20703fe00f402f803f03fa0734064802b00a2060c05182050586061400f8087017e) (q (ReplayFast.packedGroup 1 0xb54003825b08c5000e00780150416039400c818d01ca071403082b10005001e000825900350016003808d002200140058009021605fc00681c88037) (ReplayFast.packedGroup 0 0x140018001002d001600184af0002000c12b84a68007004c00280030002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10100 : (runProg 5 (evenMask 217) (s10100,get4 s10100 0) p10100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  intro h64 h69 h76 h84 h96 h100 h104 h119 h124 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u124 (R u100 (R u76 Z2288 76) 100) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3118 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3120 u108 108) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u76 Z1430 76) 92) 124)
  have u90 := (R u124 (R u92 (R u76 Z1436 76) 92) 124)
  have u31 := (R u95 Z1553 95)
  have u99 := (R u116 (R u104 (R u100 Z1850 100) 104) 116)
  have u98 := (R u116 (R u104 (R u100 Z1856 100) 104) 116)
  have u68 := (R u116 (R u104 (R u100 Z1863 100) 104) 116)
  have u103 := (R u111 (R u104 (R u71 Z2012 71) 104) 111)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u100 Z2700 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2706 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2709 100) 116) 124)
  have good : Claims4 f s10100 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R u111 Z2439 111) 127),(R Z5150 u84 84),(R u1 Z6 1)⟩,⟨(R u65 Z428 65),Z3469,Z5559,(R u65 Z428 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z3854,(R (R Z6802 u68 68) u108 108),(R (R Z992 u28 28) u52 52)⟩,⟨(R u126 Z1536 126),(R (R Z4451 u96 96) u115 115),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨(R u1 Z39 1),Z2719,(R Z5282 u120 120),(R u1 Z39 1)⟩,⟨(R (R Z651 u69 69) u79 79),Z3534,(R (R Z5626 u96 96) u114 114),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4126 u84 84) u90 90),(R Z6900 u119 119),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z4662 u120 120),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u57 Z2947 57),(R (R (R Z5347 u90 90) u96 96) u115 115),(R u7 (R u1 Z207 1) 7)⟩,⟨Z702,Z3642,(R (R Z5829 u115 115) u120 120),Z702⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z4231 u114 114),(R Z7187 u119 119),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 Z2123 121),(R Z4984 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3341,(R (R Z5436 u91 91) u96 96),(R u71 Z328 71)⟩,⟨Z875,Z3778,(R Z6751 u68 68),Z875⟩,⟨(R u57 Z1242 57),(R Z4339 u91 91),Z7400,(R u57 Z1242 57)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z5075 u84 84) u90 90) u96 96),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u111 (R u104 Z2489 104) 111),(R (R Z5169 u84 84) u120 120),(R u65 Z21 65)⟩,⟨Z459,Z3505,(R (R Z5574 u114 114) u120 120),Z459⟩,⟨Z1053,Z3875,(R Z6812 u68 68),Z1053⟩,⟨(R u1 Z1672 1),(R Z4543 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2766 u119 119) u125 125),(R (R Z5304 u115 115) u120 120),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z676 u30 30) u46 46),Z3568,(R Z5634 u96 96),(R (R Z676 u30 30) u46 46)⟩,⟨Z1121,(R Z4147 u84 84),(R Z6925 u99 99),Z1121⟩,⟨(R u7 Z1990 7),(R (R Z4698 u115 115) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩,⟨⟨Z287,(R u57 Z3032 57),(R (R Z5397 u90 90) u114 114),Z287⟩,⟨(R u7 Z716 7),Z3725,(R (R (R Z5854 u114 114) u115 115) u120 120),(R u7 Z716 7)⟩,⟨Z1193,(R (R Z4262 u90 90) u96 96),Z7204,Z1193⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R Z4988 u96 96) u120 120),(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z3375,(R Z5481 u91 91),(R u7 Z337 7)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z3801,(R Z6765 u68 68),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4371 u96 96),(R Z7494 u99 99),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2334 111),(R (R (R Z5099 u84 84) u91 91) u120 120),(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z2550 121),(R (R (R Z5184 u84 84) u115 115) u120 120),(R u65 Z26 65)⟩,⟨(R Z491 u90 90),Z3517,(R Z5610 u96 96),(R Z491 u90 90)⟩,⟨(R Z1070 u69 69),(R Z4059 u90 90),(R Z6833 u68 68),(R Z1070 u69 69)⟩,⟨(R Z1787 u36 36),(R Z4578 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u126 Z2807 126),(R Z5329 u90 90),(R u71 (R u65 Z125 65) 71)⟩,⟨Z684,Z3574,(R (R Z5647 u96 96) u120 120),Z684⟩,⟨Z1127,(R (R Z4166 u84 84) u114 114),(R Z6967 u108 108),Z1127⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z4918 u84 84) u120 120),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩⟩,⟨⟨(R Z296 u69 69),(R u126 Z3208 126),(R (R (R Z5409 u90 90) u115 115) u120 120),(R Z296 u69 69)⟩,⟨(R u1 Z823 1),Z3737,(R Z6718 u68 68),(R u1 Z823 1)⟩,⟨Z1198,(R Z4279 u90 90),(R Z7306 u119 119),Z1198⟩,⟨Z2189,Z5029,Z2189,Z2189⟩⟩,⟨⟨(R u71 Z363 71),Z3388,(R (R (R Z5500 u91 91) u115 115) u120 120),(R u71 Z363 71)⟩,⟨Z940,Z3809,(R Z6779 u68 68),Z940⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z4431 u96 96),(R Z7518 u108 108),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2386 126),(R (R Z5118 u84 84) u96 96),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2584 u52 52) u58 58),(R (R Z5219 u91 91) u120 120),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u76 (R Z594 u68 68) 76) u108 108),Z3527,(R Z5618 u96 96),(R (R u76 (R Z594 u68 68) 76) u108 108)⟩,⟨Z1079,Z4091,Z6888,Z1079⟩,⟨(R (R Z1920 u69 69) u103 103),Z4623,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩⟩,⟨⟨(R Z164 u36 36),(R Z2849 u63 63),(R (R Z5343 u90 90) u96 96),(R Z164 u36 36)⟩,⟨Z696,Z3595,(R Z5771 u120 120),Z696⟩,⟨(R u7 Z1135 7),(R Z4203 u96 96),Z7082,(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R Z4959 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨(R u7 Z310 7),(R u64 (R u62 Z3279 62) 64),(R (R Z5428 u91 91) u120 120),(R u7 Z310 7)⟩,⟨(R u65 Z849 65),Z3756,(R Z6737 u68 68),(R u65 Z849 65)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z4303 u90 90) u120 120),(R Z7336 u99 99),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),(R Z5051 u120 120),(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩⟩,⟨⟨(R u1 Z389 1),Z3454,(R (R Z5516 u96 96) u115 115),(R u1 Z389 1)⟩,⟨Z971,Z3830,(R (R Z6786 u68 68) u99 99),Z971⟩,⟨(R u95 Z1485 95),(R Z4439 u96 96),(R Z7612 u99 99),(R u95 Z1485 95)⟩,⟨(R u126 Z2394 126),(R (R (R Z5122 u84 84) u96 96) u115 115),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u111 (R (R Z2449 u79 79) u103 103) 111),(R (R Z5154 u84 84) u120 120),(R u1 Z7 1)⟩,⟨(R u65 Z430 65),Z3471,(R Z5566 u114 114),(R u65 Z430 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z3861,(R Z6806 u68 68),(R (R Z996 u28 28) u52 52)⟩,⟨(R u126 Z1546 126),(R Z4455 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨(R u1 Z42 1),Z2735,(R Z5292 u114 114),(R u1 Z42 1)⟩,⟨Z652,Z3563,(R (R Z5627 u96 96) u115 115),Z652⟩,⟨Z1107,(R (R Z4127 u84 84) u90 90),Z6905,Z1107⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z4679 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩⟩,⟨⟨Z267,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5348 u90 90) u96 96),Z267⟩,⟨Z704,Z3649,(R (R Z5840 u114 114) u120 120),Z704⟩,⟨(R u71 Z1167 71),Z4239,Z7189,(R u71 Z1167 71)⟩,⟨Z2136,(R (R Z4985 u96 96) u114 114),Z2136,Z2136⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103),Z3351,(R (R (R Z5440 u91 91) u96 96) u120 120),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103)⟩,⟨Z877,Z3780,(R Z6753 u68 68),Z877⟩,⟨(R u57 Z1248 57),(R Z4342 u91 91),Z7412,(R u57 Z1248 57)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z5081 u84 84) u90 90),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z2509 57),(R (R Z5172 u84 84) u114 114),(R u65 Z22 65)⟩,⟨(R u76 Z470 76),Z3506,(R (R Z5578 u115 115) u120 120),(R u76 Z470 76)⟩,⟨Z1054,Z3881,(R (R Z6814 u68 68) u108 108),Z1054⟩,⟨(R u65 Z1703 65),Z4559,(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2767 u119 119) u125 125),(R (R (R Z5314 u90 90) u91 91) u96 96),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z677 u30 30) u46 46),Z3569,(R (R Z5635 u96 96) u120 120),(R (R Z677 u30 30) u46 46)⟩,⟨Z1123,(R Z4151 u84 84),Z6926,Z1123⟩,⟨(R u7 Z1993 7),(R (R Z4699 u115 115) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩⟩,⟨⟨Z288,(R u57 Z3033 57),(R (R Z5400 u90 90) u120 120),Z288⟩,⟨Z774,Z3727,(R (R Z5863 u115 115) u120 120),Z774⟩,⟨Z1194,(R (R Z4263 u90 90) u96 96),Z7216,Z1194⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5009 u120 120),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z3378,(R (R Z5485 u91 91) u120 120),(R u7 Z339 7)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z3805,(R Z6766 u68 68),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4391,(R Z7497 u108 108),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2336 111),(R Z5108 u84 84),(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z2551 121),(R (R Z5195 u90 90) u96 96),(R u65 Z31 65)⟩,⟨(R Z515 u12 12),Z3519,(R (R Z5611 u96 96) u114 114),(R Z515 u12 12)⟩,⟨(R Z1073 u69 69),(R Z4063 u91 91),(R (R Z6835 u68 68) u108 108),(R Z1073 u69 69)⟩,⟨(R Z1788 u36 36),(R Z4579 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u126 Z2818 126),(R (R Z5335 u90 90) u115 115),(R u71 (R u65 Z126 65) 71)⟩,⟨Z686,Z3575,(R (R Z5744 u115 115) u120 120),Z686⟩,⟨Z1128,(R (R Z4167 u84 84) u114 114),Z6976,Z1128⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z4922 u91 91),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R u126 Z3209 126),(R (R Z5412 u90 90) u120 120),(R u7 Z302 7)⟩,⟨(R u65 Z840 65),Z3738,(R (R Z6724 u68 68) u99 99),(R u65 Z840 65)⟩,⟨Z1199,(R Z4283 u90 90),Z7307,Z1199⟩,⟨Z2198,(R Z5036 u114 114),Z2198,Z2198⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3425,(R Z5513 u96 96),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z964 u84 84) u91 91),Z3823,(R Z6780 u68 68),(R (R Z964 u84 84) u91 91)⟩,⟨Z1447,(R Z4434 u96 96),(R Z7580 u98 98),Z1447⟩,⟨(R u126 Z2390 126),(R (R Z5119 u84 84) u96 96),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5240 u96 96),(R u1 Z36 1)⟩,⟨Z609,Z3530,(R (R Z5619 u96 96) u114 114),Z609⟩,⟨(R Z1097 u30 30),Z4095,Z6889,(R Z1097 u30 30)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z4639 u120 120),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z2850 u63 63),(R (R Z5344 u90 90) u96 96),(R u7 (R u1 Z195 1) 7)⟩,⟨Z699,Z3596,(R (R Z5808 u115 115) u120 120),Z699⟩,⟨(R u7 Z1141 7),Z4211,Z7084,(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),Z4972,(R u121 Z2112 121),(R u121 Z2112 121)⟩⟩,⟨⟨(R u7 Z317 7),(R u64 (R u62 Z3280 62) 64),(R (R Z5433 u91 91) u96 96),(R u7 Z317 7)⟩,⟨(R u65 Z854 65),Z3763,(R Z6748 u68 68),(R u65 Z854 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z4318 u91 91) u96 96),Z7337,(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R Z5060 u84 84) u96 96),(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z2268 u12 12) u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z415 65),Z3455,(R (R Z5518 u96 96) u120 120),(R u65 Z415 65)⟩,⟨Z973,Z3833,(R Z6787 u68 68),Z973⟩,⟨(R u95 Z1487 95),(R (R Z4446 u96 96) u114 114),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u111 Z2428 111),(R (R Z5123 u84 84) u96 96),(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2454,(R (R Z5162 u84 84) u120 120),(R u1 Z17 1)⟩,⟨(R u65 Z431 65),Z3498,(R Z5567 u115 115),(R u65 Z431 65)⟩,⟨Z1044,Z3866,(R (R Z6810 u68 68) u98 98),Z1044⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z4531 u114 114),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z2740 u54 54) u61 61),(R Z5295 u120 120),(R u65 Z66 65)⟩,⟨Z653,Z3564,(R (R Z5632 u96 96) u114 114),Z653⟩,⟨Z1112,(R (R Z4138 u84 84) u96 96),Z6919,Z1112⟩,⟨(R u104 Z1954 104),(R (R Z4682 u114 114) u120 120),(R u104 Z1954 104),(R u104 Z1954 104)⟩⟩,⟨⟨Z268,(R u121 Z2963 121),(R (R (R Z5349 u90 90) u96 96) u120 120),Z268⟩,⟨(R u7 Z707 7),Z3675,(R (R Z5844 u115 115) u120 120),(R u7 Z707 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z4243 u120 120),(R Z7201 u119 119),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2145,(R (R Z4986 u96 96) u115 115),Z2145,Z2145⟩⟩,⟨⟨Z334,Z3353,(R (R Z5461 u91 91) u120 120),Z334⟩,⟨Z879,Z3783,(R (R Z6757 u68 68) u99 99),Z879⟩,⟨(R u121 Z1279 121),(R Z4343 u91 91),Z7490,(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z5085 u84 84) u90 90) u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z2512 57),(R (R Z5175 u84 84) u120 120),(R u65 Z23 65)⟩,⟨(R u76 Z479 76),Z3509,(R Z5581 u120 120),(R u76 Z479 76)⟩,⟨Z1056,(R Z4051 u84 84),(R (R Z6817 u68 68) u119 119),Z1056⟩,⟨(R u65 Z1704 65),Z4562,(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2769 u119 119) u125 125),(R (R (R Z5321 u90 90) u91 91) u114 114),(R u7 (R u1 Z100 1) 7)⟩,⟨Z681,Z3570,(R (R (R Z5640 u96 96) u114 114) u120 120),Z681⟩,⟨Z1124,(R Z4162 u84 84),(R Z6931 u119 119),Z1124⟩,⟨(R u7 Z1996 7),(R Z4711 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩⟩,⟨⟨Z293,(R u57 Z3034 57),(R (R (R Z5403 u90 90) u114 114) u115 115),Z293⟩,⟨(R Z780 u12 12),Z3729,(R Z6713 u68 68),(R Z780 u12 12)⟩,⟨Z1195,(R Z4274 u90 90),Z7294,Z1195⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z5014,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z3382,(R (R Z5491 u91 91) u120 120),(R u7 Z340 7)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z3806,(R (R Z6772 u68 68) u99 99),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z4427 u96 96),(R Z7514 u98 98),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2380 126),(R (R Z5116 u84 84) u96 96),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5201 u90 90),(R u65 Z32 65)⟩,⟨(R (R Z545 u79 79) u91 91),Z3524,(R (R Z5612 u96 96) u115 115),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1075 u69 69),Z4067,(R (R Z6863 u68 68) u99 99),(R Z1075 u69 69)⟩,⟨Z1879,Z4595,Z1879,Z1879⟩⟩,⟨⟨(R Z162 u12 12),Z2826,(R (R Z5337 u90 90) u120 120),(R Z162 u12 12)⟩,⟨Z687,Z3589,Z5761,Z687⟩,⟨Z1129,(R (R Z4178 u84 84) u120 120),(R Z6981 u119 119),Z1129⟩,⟨Z2083,(R Z4932 u115 115),Z2083,Z2083⟩⟩,⟨⟨(R u7 Z308 7),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R Z5418 u91 91) u96 96),(R u7 Z308 7)⟩,⟨(R u65 Z845 65),Z3739,(R Z6734 u68 68),(R u65 Z845 65)⟩,⟨Z1200,(R (R Z4290 u90 90) u114 114),Z7309,Z1200⟩,⟨(R (R (R Z2239 u99 99) u108 108) u123 123),(R Z5037 u115 115),(R (R (R Z2239 u99 99) u108 108) u123 123),(R (R (R Z2239 u99 99) u108 108) u123 123)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3428,(R Z5514 u96 96),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),Z3824,(R Z6781 u68 68),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z4435 u96 96),(R Z7581 u99 99),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2391 126),(R (R Z5120 u84 84) u96 96),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2632,(R (R Z5241 u96 96) u114 114),(R u1 Z37 1)⟩,⟨(R (R Z647 u69 69) u79 79),Z3531,(R (R Z5620 u96 96) u115 115),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4111 u120 120),Z6890,(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z4651 u114 114),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u57 Z2945 57),(R (R Z5345 u90 90) u96 96),(R u7 (R u1 Z205 1) 7)⟩,⟨Z700,Z3613,(R Z5818 u115 115),Z700⟩,⟨(R u7 Z1148 7),Z4227,Z7096,(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z4980 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3318,(R (R Z5434 u91 91) u96 96),(R u71 Z319 71)⟩,⟨(R u65 Z856 65),Z3775,(R Z6749 u68 68),(R u65 Z856 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z4319 u91 91) u96 96),(R Z7342 u119 119),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2295,(R Z5066 u84 84),Z2295,Z2295⟩⟩,⟨⟨(R u65 Z418 65),Z3456,(R Z5539 u120 120),(R u65 Z418 65)⟩,⟨Z976,Z3835,(R Z6795 u68 68),Z976⟩,⟨(R Z1498 u125 125),(R (R Z4447 u96 96) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 (R u111 Z2430 111) 127),(R (R (R Z5124 u84 84) u96 96) u120 120),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u111 (R u104 Z2482 104) 111),(R Z5165 u84 84),(R u65 Z19 65)⟩,⟨Z440,Z3500,(R Z5569 u120 120),Z440⟩,⟨Z1046,Z3868,(R (R Z6811 u68 68) u99 99),Z1046⟩,⟨(R (R u95 (R (R Z1600 u79 79) u91 91) 95) u96 96),Z4539,(R (R u95 (R (R Z1600 u79 79) u91 91) 95) u96 96),(R (R u95 (R (R Z1600 u79 79) u91 91) 95) u96 96)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z2744 u54 54) u61 61),(R (R Z5300 u114 114) u120 120),(R u65 Z69 65)⟩,⟨Z654,Z3566,(R (R Z5633 u96 96) u115 115),Z654⟩,⟨Z1119,(R (R Z4139 u84 84) u96 96),Z6920,Z1119⟩,⟨(R u104 Z1965 104),(R (R Z4683 u114 114) u120 120),(R u104 Z1965 104),(R u104 Z1965 104)⟩⟩,⟨⟨Z269,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z5394 u90 90) u120 120),Z269⟩,⟨(R u7 Z710 7),Z3677,(R Z5847 u120 120),(R u7 Z710 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z4255 u90 90) u91 91),Z7202,(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2151,(R Z4987 u96 96),Z2151,Z2151⟩⟩,⟨⟨(R u7 Z335 7),Z3355,(R Z5466 u91 91),(R u7 Z335 7)⟩,⟨Z882,Z3787,(R Z6764 u68 68),Z882⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4358 u91 91) u120 120),(R Z7493 u98 98),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u111 Z2332 111),(R (R (R Z5089 u84 84) u91 91) u96 96),(R u111 Z2332 111),(R u111 Z2332 111)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z2518 57),(R (R (R Z5180 u84 84) u114 114) u120 120),(R u65 Z25 65)⟩,⟨(R u76 Z481 76),Z3512,(R Z5609 u96 96),(R u76 Z481 76)⟩,⟨Z1058,Z4055,(R (R Z6832 u68 68) u99 99),Z1058⟩,⟨Z1729,(R Z4566 u114 114),Z1729,Z1729⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u126 Z2806 126),(R (R (R Z5324 u90 90) u91 91) u120 120),(R u7 (R u1 Z101 1) 7)⟩,⟨Z683,Z3572,(R (R (R Z5644 u96 96) u115 115) u120 120),Z683⟩,⟨Z1125,(R Z4163 u84 84),Z6934,Z1125⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z4914 u84 84),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩⟩,⟨⟨(R Z295 u69 69),(R u126 Z3207 126),(R (R (R Z5405 u90 90) u114 114) u120 120),(R Z295 u69 69)⟩,⟨Z811,Z3733,(R Z6716 u68 68),Z811⟩,⟨Z1197,(R Z4275 u90 90),Z7301,Z1197⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),(R Z5026 u120 120),(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z3384,(R (R (R Z5496 u91 91) u114 114) u120 120),(R u7 Z342 7)⟩,⟨Z926,Z3808,(R Z6773 u68 68),Z926⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4430 u96 96),(R Z7515 u99 99),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2384 126),(R (R Z5117 u84 84) u96 96),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5205 u90 90) u120 120),(R u65 Z33 65)⟩,⟨(R u92 (R u76 Z575 76) 92),Z3525,(R (R Z5614 u96 96) u120 120),(R u92 (R u76 Z575 76) 92)⟩,⟨Z1077,(R Z4071 u96 96),Z6887,Z1077⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z4610 u120 120),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z2848,(R (R Z5342 u90 90) u96 96),(R (R Z163 u12 12) u36 36)⟩,⟨Z695,Z3593,(R Z5769 u115 115),Z695⟩,⟨(R u7 Z1132 7),(R Z4190 u90 90),Z7062,(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R (R Z4939 u90 90) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u7 Z309 7),(R u64 (R u62 Z3278 62) 64),(R Z5424 u91 91),(R u7 Z309 7)⟩,⟨(R u65 Z847 65),Z3741,(R Z6735 u68 68),(R u65 Z847 65)⟩,⟨Z1201,(R (R Z4302 u90 90) u120 120),Z7320,Z1201⟩,⟨Z2243,(R (R Z5044 u114 114) u120 120),Z2243,Z2243⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3451,(R (R Z5515 u96 96) u114 114),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z969 u91 91) u115 115),Z3825,(R Z6782 u68 68),(R (R Z969 u91 91) u115 115)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4438 u96 96),(R Z7584 u108 108),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R (R (R Z5121 u84 84) u96 96) u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2635 u52 52),(R (R Z5244 u96 96) u120 120),(R u1 Z38 1)⟩,⟨(R (R Z649 u69 69) u79 79),Z3533,(R (R Z5622 u96 96) u120 120),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4123 u84 84),(R Z6894 u99 99),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1931,(R Z4654 u115 115),Z1931,Z1931⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u57 Z2946 57),(R (R (R Z5346 u90 90) u96 96) u114 114),(R u7 (R u1 Z206 1) 7)⟩,⟨Z701,Z3620,(R (R Z5825 u114 114) u120 120),Z701⟩,⟨(R u71 Z1158 71),(R Z4230 u114 114),Z7175,(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),(R Z4983 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3326,(R (R Z5435 u91 91) u96 96),(R u71 Z321 71)⟩,⟨Z864,Z3776,(R Z6750 u68 68),Z864⟩,⟨(R u57 Z1239 57),(R Z4331 u91 91),Z7398,(R u57 Z1239 57)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z5067 u84 84) u114 114),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z3458,Z5544,(R u65 Z424 65)⟩,⟨Z982,Z3841,(R (R Z6799 u68 68) u99 99),Z982⟩,⟨(R u126 Z1535 126),(R (R Z4450 u96 96) u115 115),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R (R Z5145 u84 84) u120 120),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10100 ok10100)
