import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s33933 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 105562445217856) (lf 7453340386469849055280) (lf 1161964990027153412)) (node (lf 1515687) (lf 918833288486420532) (lf 1515687) (lf 1515687)) (node (lf 129206509478091) (lf 1130504670667014152) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121147447) (lf 7453376393276635529224) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 7822230218754297856024) (lf 1433759) (lf 1433759)) (node (lf 167130062790700) (lf 1053942375477198902) (lf 167130062790700) (lf 167130062790700)) (node (lf 14430134467) (lf 1130493676758532122) (lf 14430134467) (lf 14430134467)) (node (lf 3440925) (lf 7674674273965792755724) (lf 3440925) (lf 3440925))) (node (node (lf 118207768879251) (lf 774704905868115996) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 963875880085143616) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154224209946) (lf 1103483075587145776) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391829) (lf 999880487445659668) (lf 3391829) (lf 3391829))) (node (node (lf 103914386186381) (lf 954857684640268332) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115624304816) (lf 981901275053113428) (lf 106115624304816) (lf 106115624304816)) (node (lf 13208400238163494748198) (lf 8190984947447971807240) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 83571943997464) (lf 909820588183601184) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 7158066364012550996100) (lf 1008922874092453972) (lf 7305793459875714990136) (lf 7158066364012550996100)) (node (lf 1342130966025822242) (lf 98964100399156) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1495239061920104460) (lf 1130484879725854732) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056381) (lf 6493920523659648335884) (lf 2056381) (lf 2056381))) (node (node (lf 1812111379) (lf 864774695634288664) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 112155286896698) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 137999849668640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162411) (lf 6789077440436839301140) (lf 3162411) (lf 3162411))) (node (node (lf 31338296188951) (lf 7527136358968959959068) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953526455) (lf 105561572819008) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 1130512370469748792) (lf 14832804045) (lf 14832804045)) (node (lf 3342687) (lf 7010591492808599076886) (lf 3342687) (lf 3342687))) (node (node (lf 999903581552459926) (lf 981879285223211052) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8338874188302428700867) (lf 117656200708182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941709) (lf 7305586267904576503816) (lf 1941709) (lf 1941709)) (node (lf 963856091224653852) (lf 107758045659168) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 13221798021) (lf 123154363039840) (lf 891820484265033796) (lf 13221798021)) (node (lf 1351104630041640972) (lf 7527136373262611120182) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854107422429315212) (lf 1130534357749841932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991329) (lf 6493947545257412608012) (lf 991329) (lf 991329))) (node (node (lf 46732801187861) (lf 83570937364504) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 119855223881786) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951430) (lf 1103473179177041956) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3408183) (lf 738671705165398036) (lf 3408183) (lf 3408183))) (node (node (lf 84122774184073) (lf 954848890963263516) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 119854821228616) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926708973726) (lf 1103492972534120516) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244399) (lf 828746997589868570) (lf 3244399) (lf 3244399))) (node (node (lf 11476983971) (lf 8264961099116549947444) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 123153758847072) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906513073) (lf 74772696530952) (lf 15906513073) (lf 15906513073)) (node (lf 94567329103916) (lf 792723700276658212) (lf 94567329103916) (lf 94567329103916)))) (node (node (node (lf 42334217805837) (lf 7822122132363240767512) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 918834386387435574) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448525) (lf 1130494776001740822) (lf 14027448525) (lf 14027448525)) (node (lf 3383707) (lf 7674584201973245181964) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670533) (lf 963853891194765336) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 105561169920064) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 1103489671985922086) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522881) (lf 765693306419363860) (lf 3522881) (lf 3522881))) (node (node (lf 120407194820755) (lf 810742498980167724) (lf 120407194820755) (lf 120407194820755)) (node (lf 105565935485086) (lf 963882478899740748) (lf 105565935485086) (lf 105565935485086)) (node (lf 1859683) (lf 134704133767248) (lf 1859683) (lf 1859683)) (node (lf 3506553) (lf 7231952423892539605018) (lf 3506553) (lf 3506553))) (node (node (lf 1368103) (lf 8265006135112823734324) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1130480481410842632) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 7010591485112017682440) (lf 2023651) (lf 2023651)) (node (lf 100064887291958) (lf 7010591503803715354666) (lf 100064887291958) (lf 100064887291958))))) (node (node (node (node (lf 1335429) (lf 105562445430848) (lf 7674728336952530599984) (lf 1335429)) (node (lf 1450149) (lf 954862083760619572) (lf 1450149) (lf 1450149)) (node (lf 120410416439491) (lf 1103490769484300296) (lf 120410416439491) (lf 120410416439491)) (node (lf 7986798679) (lf 7674755336560062316552) (lf 7986798679) (lf 7986798679))) (node (node (lf 106505) (lf 810731502655930392) (lf 106505) (lf 106505)) (node (lf 1450159) (lf 1053942376819408950) (lf 1450159) (lf 1450159)) (node (lf 1744981) (lf 1130504671874973722) (lf 1744981) (lf 1744981)) (node (lf 3178785) (lf 855760900920426508) (lf 3178785) (lf 3178785))) (node (node (lf 118209782145171) (lf 810733701544968220) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524816023607) (lf 981890279936835648) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 1103490772168654896) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3539285) (lf 828744798566613014) (lf 3539285) (lf 3539285))) (node (node (lf 846763051944411276) (lf 7822338316140471222316) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4765294659) (lf 1008922873220038740) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098538) (lf 6789068426640514777096) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1008889888475185176) (lf 909823886718533664) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1409392645) (lf 116557561708628) (lf 8191246182614638837816) (lf 1409392645)) (node (lf 129204361715875) (lf 98964503199796) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724082829) (lf 134699569905676) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941725) (lf 7453151215494289850380) (lf 1941725) (lf 1941725))) (node (node (lf 12013707411) (lf 864774696171208728) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 8456306746) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 138001057775648) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309867) (lf 675621313871790100) (lf 3309867) (lf 3309867))) (node (node (lf 48932092846103) (lf 864776898415689756) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288703129) (lf 112158239719496) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332690034775) (lf 1130517868027969592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424613) (lf 855766398478565398) (lf 3424613) (lf 3424613))) (node (node (lf 53330676293661) (lf 94566456524844) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 117656200872022) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438324327) (lf 693629111553441800) (lf 69826438324327) (lf 69826438324327)) (node (lf 85771235917852) (lf 936859778536783904) (lf 85771235917852) (lf 85771235917852)))) (node (node (node (lf 1630343) (lf 9329115238) (lf 936857580050448454) (lf 1630343)) (node (lf 97318390292621) (lf 8265006136212335362102) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 1103472078591655956) (lf 14966989007) (lf 14966989007)) (node (lf 3187075) (lf 693631314334793740) (lf 3187075) (lf 3187075))) (node (node (lf 99516071190675) (lf 918817895323631640) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 8456536122) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 1130500274499485732) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3309881) (lf 855765297221861396) (lf 3309881) (lf 3309881))) (node (node (lf 828746454143238280) (lf 981870488727535644) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 123153758814280) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 138001863344196) (lf 1843297) (lf 1843297)) (node (lf 3359091) (lf 84668301180954) (lf 3359091) (lf 3359091))) (node (node (lf 1351717) (lf 819754096281436212) (lf 1351717) (lf 1351717)) (node (lf 963883583311200390) (lf 1053965466563592288) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 974931) (lf 738665111585325064) (lf 974931) (lf 974931)) (node (lf 864790093830291508) (lf 7231979450987862016036) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 112711552966797) (lf 702645112806801432) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 954863183406465078) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1130507970141470742) (lf 1728595) (lf 1728595)) (node (lf 3293461) (lf 6789167508031340363788) (lf 3293461) (lf 3293461))) (node (node (lf 7822122132367603810436) (lf 981868289704280088) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642841239) (lf 8265060184905422045248) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 1130525563401519142) (lf 48933972287513) (lf 48933972287513)) (node (lf 3457353) (lf 7231952420594004721684) (lf 3457353) (lf 3457353))) (node (node (lf 981870491076804746) (lf 819749698234925100) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356228145) (lf 1008918474770874444) (lf 35738356228145) (lf 35738356228145)) (node (lf 7181492323) (lf 5460866824533992112136) (lf 7181492323) (lf 7181492323)) (node (lf 3416479) (lf 828746999737548826) (lf 3416479) (lf 3416479))) (node (node (lf 1324114369164140578) (lf 864790092555223092) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12101460469257547055112) (lf 1130485978969063432) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2056403) (lf 7674674271766769500168) (lf 2056403) (lf 2056403)) (node (lf 116557561364538) (lf 7453340383171314171946) (lf 116557561364538) (lf 116557561364538))))) (node (node (node (node (lf 1335431) (lf 9329115208) (lf 891809489148756016) (lf 1335431)) (node (lf 12416589961) (lf 963869284357554228) (lf 12416589961) (lf 12416589961)) (node (lf 8043708269824413548682) (lf 1103496267042521096) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577642678) (lf 936823495189987336) (lf 16577642678) (lf 16577642678))) (node (node (lf 270345) (lf 819738698957897752) (lf 270345) (lf 270345)) (node (lf 12953460909) (lf 963875879145439290) (lf 12953460909) (lf 12953460909)) (node (lf 1531272257522515988) (lf 1130512368456482842) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178789) (lf 8191237151226128269324) (lf 3178789) (lf 3178789))) (node (node (lf 7896026202252887867526) (lf 810733703289798684) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279119897) (lf 1008911877701107776) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 1130517867491098672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490135) (lf 6272631657866327261206) (lf 3490135) (lf 3490135))) (node (node (lf 8117414155484147122316) (lf 954857685714108460) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624713411) (lf 116556689096788) (lf 13624713411) (lf 13624713411)) (node (lf 9224444023324234498250) (lf 7674512142180183867400) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 83572212826136) (lf 909828284765110304) (lf 83572212826136) (lf 83572212826136)))) (node (node (node (lf 10000343173) (lf 117656804851798) (lf 936849883469054008) (lf 10000343173)) (node (lf 1053936882281627786) (lf 963870381587251254) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724033677) (lf 1130500272888872972) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735135) (lf 6272568601973985820684) (lf 8523735135) (lf 8523735135))) (node (node (lf 14161207443) (lf 864774698050256920) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 116554944118842) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 138001997414432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178801) (lf 6493947549655459119124) (lf 3178801) (lf 3178801))) (node (node (lf 31337759285257) (lf 85770363273244) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576050203) (lf 116554944118856) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576329145255452762) (lf 1130511271360757822) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3359079) (lf 7674737329858134196246) (lf 3359079) (lf 3359079))) (node (node (lf 1335331) (lf 1053936878858616876) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 119855223963738) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943823) (lf 693629115311538184) (lf 16040943823) (lf 16040943823)) (node (lf 810742500255236140) (lf 6789167521225479897124) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 83572078723204) (lf 128652189614186) (lf 83572078723204) (lf 83572078723204)) (node (lf 103915728511141) (lf 864791192066850870) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 1130507970007253012) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 855760899175350284) (lf 3252619) (lf 3252619))) (node (node (lf 117110136283283) (lf 954846690597830680) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930775) (lf 128650914381882) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882133) (lf 1103490771363348516) (lf 66526426882133) (lf 66526426882133)) (node (lf 3473723) (lf 81369766297620) (lf 3473723) (lf 3473723))) (node (node (lf 101165338640520) (lf 85769960849436) (lf 101165338640520) (lf 101165338640520)) (node (lf 69823216705591) (lf 8456552520) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 1130514570432561222) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506547) (lf 7305649328194964455450) (lf 3506547) (lf 3506547))) (node (node (lf 10773132750418740527108) (lf 963869282075623476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 963883583311200390) (lf 128650914381924) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 679987) (lf 6494019600652427411464) (lf 679987) (lf 679987)) (node (lf 98965375615028) (lf 6789194543922755797030) (lf 98965375615028) (lf 98965375615028)))) (node (node (node (lf 918828892453707914) (lf 7895981166252251250712) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12819226795) (lf 963870384271835190) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 1103492969447112726) (lf 5839151171) (lf 5839151171)) (node (lf 3293463) (lf 7231916387398939181068) (lf 3293463) (lf 3293463))) (node (node (lf 7822230220957885309060) (lf 83570937593880) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968320663) (lf 918839885556187200) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769369) (lf 1130504672948715562) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260747) (lf 7231979442191768993812) (lf 3260747) (lf 3260747))) (node (node (lf 18143888236557) (lf 94566456180780) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592289) (lf 112158239932492) (lf 4362592289) (lf 4362592289)) (node (lf 128658095751330) (lf 6051162634893771505672) (lf 128658095751330) (lf 128658095751330)) (node (lf 702645113813434392) (lf 909811793030365210) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 11879637157) (lf 963869282075738164) (lf 11879637157) (lf 11879637157)) (node (lf 58829979623499) (lf 1103472077786349576) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 7453340364479616499720) (lf 1728691) (lf 1728691)) (node (lf 123154631229498) (lf 7674755355251759988778) (lf 123154631229498) (lf 123154631229498))))) (node (node (node (node (lf 1597579) (lf 112159515197516) (lf 999895880608448560) (lf 1597579)) (node (lf 828759099600830600) (lf 1008905280631341108) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634058124478159274122) (lf 1103503963624030216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056427) (lf 5682263784414951669772) (lf 2056427) (lf 2056427))) (node (node (lf 663585) (lf 7896026202248525037592) (lf 663585) (lf 663585)) (node (lf 3959857203) (lf 105559961894970) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 1130525562596212762) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227943) (lf 999876089399148556) (lf 3227943) (lf 3227943))) (node (node (lf 13745439023113) (lf 819740902544556060) (lf 13745439023113) (lf 13745439023113)) (node (lf 11511308769138242387992) (lf 105561170149440) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 14832853149) (lf 1103486374658949176) (lf 14832853149) (lf 14832853149)) (node (lf 3473755) (lf 6494019608349008805910) (lf 3473755) (lf 3473755))) (node (node (lf 14966579355) (lf 963864886311043116) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 981902374967394390) (lf 14161600707) (lf 14161600707)) (node (lf 9224444022773874507946) (lf 6493929528659879837704) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 85771235573788) (lf 909831583300042784) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 11074117765) (lf 123154362826848) (lf 7674737351848366751806) (lf 11074117765)) (node (lf 26941055131661) (lf 100062403706934) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 1130512367516958732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 14093884494345342271550) (lf 693631310576697356) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 29138736029715) (lf 864774699795087384) (lf 29138736029715) (lf 29138736029715)) (node (lf 1387139475112755220) (lf 117656200593466) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 103367511432038389123694614) (lf 16442392608) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3473717) (lf 7305604288900155785236) (lf 3473717) (lf 3473717))) (node (node (lf 48930482233353) (lf 7896161312436369653788) (lf 48930482233353) (lf 48930482233353)) (node (lf 1414162721943142426) (lf 1008923970718318664) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162959) (lf 134702925807678) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359083) (lf 936831191771381782) (lf 3359083) (lf 3359083))) (node (node (lf 11208532131) (lf 7527091336166825705524) (lf 11208532131) (lf 11208532131)) (node (lf 116561454579844) (lf 1053962167626055770) (lf 116561454579844) (lf 116561454579844)) (node (lf 1958065) (lf 882780298318970888) (lf 1958065) (lf 1958065)) (node (lf 963864887586111532) (lf 765702102512386084) (lf 963864887586111532) (lf 963864887586111532)))) (node (node (node (lf 1663115) (lf 6715317487938654404632) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 100063611781174) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 137998642118676) (lf 1712209) (lf 1712209)) (node (lf 3326211) (lf 6789140486433576091660) (lf 3326211) (lf 3326211))) (node (node (lf 99516071190661) (lf 8043744270026546003992) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638307581975) (lf 954868679756546112) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 1103512761596231716) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244351) (lf 738671708655091732) (lf 3244351) (lf 3244351))) (node (node (lf 1270046982634954770) (lf 1053928082765594652) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 106115691372703) (lf 8265096220299510841420) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101313244) (lf 1130534361642156102) (lf 15101313244) (lf 15101313244)) (node (lf 3408249) (lf 8191120065332397817882) (lf 3408249) (lf 3408249))) (node (node (lf 11611185285) (lf 7527136372163099492404) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 128651317035110) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007267) (lf 7305703361494888349704) (lf 2007267) (lf 2007267)) (node (lf 981884783653765174) (lf 6789194546121779052586) (lf 981884783653765174) (lf 981884783653765174)))) (node (node (node (lf 1695883) (lf 810731499703140376) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 1008906380142968886) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 1130525562327777302) (lf 14698586323) (lf 14698586323)) (node (lf 3244315) (lf 8191147079233580695564) (lf 3244315) (lf 3244315))) (node (node (lf 1252047977019793426) (lf 1053925883742339096) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 9076626847213796245654) (lf 8634031095177303195712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1130514568553513002) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457357) (lf 891794095985967124) (lf 3457357) (lf 3457357))) (node (node (lf 1279039888305635340) (lf 864785693300752428) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691421873) (lf 8265105231896812109908) (lf 106115691421873) (lf 106115691421873)) (node (lf 195719848296484) (lf 7231754255613330292744) (lf 195719848296484) (lf 195719848296484)) (node (lf 810731505138958360) (lf 828753594659684384) (lf 810731505138958360) (lf 810731505138958360))) (node (node (lf 12416589991) (lf 98964502806580) (lf 12416589991) (lf 12416589991)) (node (lf 1486246157188956235) (lf 1130496974085505032) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2023543) (lf 7674728314962298044424) (lf 2023543) (lf 2023543)) (node (lf 918839886428602432) (lf 7453313364872084783152) (lf 918839886428602432) (lf 918839886428602432)))))) (node (node (node (node (node (lf 1106053) (lf 105562176946240) (lf 855780692129726512) (lf 1106053)) (node (lf 1368201) (lf 7896161325630509187124) (lf 1368201) (lf 1368201)) (node (lf 120410282221763) (lf 1130507969201946632) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800679) (lf 7674737322161552801800) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695903) (lf 7896017195049270280216) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 100063612026934) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 1130494776270176282) (lf 14430134419) (lf 14430134419)) (node (lf 3473693) (lf 828739303156154380) (lf 3473693) (lf 3473693))) (node (node (lf 100615985504407) (lf 774704906270769180) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813337) (lf 8634040102376557953088) (lf 31339772813337) (lf 31339772813337)) (node (lf 1558295504352788506) (lf 1130504673351368752) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424597) (lf 6051225692985136201750) (lf 3424597) (lf 3424597))) (node (node (lf 121506572230797) (lf 1008900880974020652) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624272048) (lf 981901275455766612) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925227) (lf 5534689829625983565832) (lf 1925227) (lf 1925227)) (node (lf 954846692946640920) (lf 93464394285088) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1089541) (lf 116557293224020) (lf 882806687940509752) (lf 1089541)) (node (lf 1342130966965346338) (lf 98964503052340) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1495237412451287052) (lf 1130485979237498892) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007277) (lf 6789068428839538032652) (lf 2007277) (lf 2007277))) (node (node (lf 1812127763) (lf 954846689523875864) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 119852807815226) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653250196) (lf 138000118136864) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195179) (lf 7231799298206673846292) (lf 3195179) (lf 3195179))) (node (node (lf 48930482233367) (lf 7896071240443822080028) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288719513) (lf 1053947873974894656) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832803997) (lf 1103492971728814136) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 7305739397988488773654) (lf 3514795) (lf 3514795))) (node (node (lf 35736342732825) (lf 1008900882584829996) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 117655798071382) (lf 1613893) (lf 1613893)) (node (lf 1941677) (lf 7453160220494521352200) (lf 1941677) (lf 1941677)) (node (lf 963856091493089308) (lf 909835981346619424) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 1122439) (lf 123154631475296) (lf 8191246189211708604484) (lf 1122439)) (node (lf 1351106279510409228) (lf 7822284278442500816950) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854109071898083468) (lf 1103466581033435156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 991297) (lf 6789095450437302304780) (lf 991297) (lf 991297))) (node (node (lf 83417800140907063963435012) (lf 83571340017688) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 123153356161082) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917328870719638) (lf 1130494776941264932) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3424567) (lf 765693303332274196) (lf 3424567) (lf 3424567))) (node (node (lf 101715094462613) (lf 954848891365916700) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058205) (lf 119855223881800) (lf 12685058205) (lf 12685058205)) (node (lf 1008928926708908190) (lf 1130514570298343492) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3285391) (lf 855768595756744730) (lf 3285391) (lf 3285391))) (node (node (lf 12013887651) (lf 819754094939258932) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 123153356210272) (lf 56630687899719) (lf 56630687899719)) (node (lf 1712305) (lf 6272631650169745866760) (lf 1712305) (lf 1712305)) (node (lf 94567329153068) (lf 7010591500505180471332) (lf 94567329153068) (lf 94567329153068)))) (node (node (node (lf 95118293049477) (lf 7895909108658213191704) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 918834387595395126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206735) (lf 1130496975025029142) (lf 15101206735) (lf 15101206735)) (node (lf 3227913) (lf 738667310608580620) (lf 3227913) (lf 3227913))) (node (node (lf 117110136348821) (lf 963853891597418520) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 105561572573248) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 1130514568285077542) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 7231916391796985692180) (lf 3547567) (lf 3547567))) (node (node (lf 711654513434574986) (lf 810742499382820908) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 981896877006602316) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913040483) (lf 1130525566220091472) (lf 6913040483) (lf 6913040483)) (node (lf 3539321) (lf 7305739400187512029210) (lf 3539321) (lf 3539321))) (node (node (lf 56628540137507) (lf 864790091213045812) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166948361) (lf 1103463281693196296) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023635) (lf 7231952413996934955016) (lf 2023635) (lf 2023635)) (node (lf 105562176487482) (lf 7453313361573549899818) (lf 105562176487482) (lf 105562176487482))))) (node (node (node (node (lf 1597573) (lf 117656804573256) (lf 882802289893998640) (lf 1597573)) (node (lf 12416491657) (lf 954862083894837300) (lf 12416491657) (lf 12416491657)) (node (lf 129206509461699) (lf 1130512367248523272) (lf 129206509461699) (lf 129206509461699)) (node (lf 7986798647) (lf 909801897425715208) (lf 7986798647) (lf 7986798647))) (node (node (lf 270349) (lf 8633886957998994522136) (lf 270349) (lf 270349)) (node (lf 12953460911) (lf 100064014827574) (lf 12953460911) (lf 12953460911)) (node (lf 48933972369477) (lf 1130507970409906202) (lf 48933972369477) (lf 48933972369477)) (node (lf 3211553) (lf 7305793435686459179020) (lf 3211553) (lf 3211553))) (node (node (lf 118209782210711) (lf 810733701679185948) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524279136281) (lf 981890280339488832) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 1130512369932877872) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359063) (lf 855766396733489174) (lf 3359063) (lf 3359063))) (node (node (lf 990878240020267148) (lf 918828890037256236) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730115) (lf 116556286427220) (lf 5033730115) (lf 5033730115)) (node (lf 1630361895557480490) (lf 7231790284410349322248) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 83572212662296) (lf 96762929217568) (lf 83572212662296) (lf 83572212662296)))) (node (node (node (lf 2483200005) (lf 981902375571374166) (lf 7674755362948341383224) (lf 2483200005)) (node (lf 783720904639398026) (lf 864791188308705334) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 137998104789004) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941693) (lf 666609716570521612) (lf 1941693) (lf 1941693))) (node (node (lf 14161191059) (lf 7527136356769936703512) (lf 14161191059) (lf 14161191059)) (node (lf 819754100241744018) (lf 954875276826345530) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48934106488855) (lf 138001460477984) (lf 48934106488855) (lf 48934106488855)) (node (lf 3440941) (lf 6051225691885624573972) (lf 3440941) (lf 3440941))) (node (node (lf 18143619751945) (lf 864776898818342940) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622745) (lf 112158642372680) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 134702523154488) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457381) (lf 7305793441184017317910) (lf 3457381) (lf 3457381))) (node (node (lf 4362346521) (lf 1053936877919060012) (lf 4362346521) (lf 4362346521)) (node (lf 55531042054213) (lf 1008926171352268890) (lf 55531042054213) (lf 55531042054213)) (node (lf 201218077835366) (lf 6789095448238279049224) (lf 201218077835366) (lf 201218077835366)) (node (lf 1053928084040663068) (lf 111056580591648) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 1122313) (lf 9060728934) (lf 8191291226307494019142) (lf 1122313)) (node (lf 103915460059301) (lf 864791190724673590) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040730831) (lf 1103478675661520916) (lf 16040730831) (lf 16040730831)) (node (lf 3195139) (lf 738667307118886924) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235091) (lf 7896161310237346398232) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 128649974825018) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 1103483074781839396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3359035) (lf 882786895388737556) (lf 3359035) (lf 3359035))) (node (node (lf 84122707067016) (lf 981870489130188828) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738356244535) (lf 8053882952) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018385) (lf 1103503967650562116) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391859) (lf 6272631660065350516762) (lf 3391859) (lf 3391859))) (node (node (lf 55528894275619) (lf 819754096684089396) (lf 55528894275619) (lf 55528894275619)) (node (lf 113263053914246) (lf 123153759010912) (lf 113263053914246) (lf 113263053914246)) (node (lf 974899) (lf 6789149491433807593480) (lf 974899) (lf 974899)) (node (lf 954862086377865268) (lf 882795692824231972) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 774704907278172292) (lf 702645113209454616) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819243183) (lf 954863184614424630) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1103489670912180246) (lf 5839167571) (lf 5839167571)) (node (lf 3162391) (lf 7305676342096147333132) (lf 3162391) (lf 3162391))) (node (node (lf 7822230220957885309074) (lf 981868290106933272) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015642742935) (lf 918839883811356736) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 1130534359494672422) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490121) (lf 7305739396888977145876) (lf 3490121) (lf 3490121))) (node (node (lf 981871590588432522) (lf 819749698637578284) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356228129) (lf 1008918475173527628) (lf 35738356228129) (lf 35738356228129)) (node (lf 6913024067) (lf 5534653800828964536328) (lf 6913024067) (lf 6913024067)) (node (lf 3359103) (lf 7231979445490303877146) (lf 3359103) (lf 3359103))) (node (node (lf 12282290339) (lf 864790092957876276) (lf 12282290339) (lf 12282290339)) (node (lf 12101460473106039078920) (lf 1130488177992351752) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2056371) (lf 828737104132898824) (lf 2056371) (lf 2056371)) (node (lf 117656804573242) (lf 855777393594843178) (lf 117656804573242) (lf 117656804573242))))) (node (node (node (node (lf 1597575) (lf 9060728904) (lf 7674755358550294872112) (lf 1597575)) (node (lf 1515697) (lf 963869284760207412) (lf 1515697) (lf 1515697)) (node (lf 8634004080183119200394) (lf 1130517864806744072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147449) (lf 8191291192222633558024) (lf 8121147449) (lf 8121147449))) (node (node (lf 401417) (lf 7084369463003828371480) (lf 401417) (lf 401417)) (node (lf 1581233) (lf 981890277923356730) (lf 1581233) (lf 1581233)) (node (lf 1531270608053633044) (lf 1130514567479771162) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227941) (lf 8781532961585907662860) (lf 3227941) (lf 3227941))) (node (node (lf 7896026205551422750854) (lf 7084369465202851627036) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524816023577) (lf 1008911878103760960) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101305051) (lf 134701986283568) (lf 15101305051) (lf 15101305051)) (node (lf 3359067) (lf 6493992586751244533782) (lf 3359067) (lf 3359067))) (node (node (lf 990895282651824268) (lf 954857685848326188) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14161584323) (lf 1053958869091172436) (lf 14161584323) (lf 14161584323)) (node (lf 9224444023324234498218) (lf 666607517547266056) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 774704907143184412) (lf 101160975794208) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 11074084997) (lf 117657073287254) (lf 7305793463174249873470) (lf 11074084997)) (node (lf 1053937981793255562) (lf 981884780365168694) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510062301325) (lf 1103483073171226636) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735103) (lf 6493929530858903093260) (lf 8523735103) (lf 8523735103))) (node (node (lf 14161240211) (lf 864774698184474648) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112869924) (lf 116556286296122) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 103367511432038939215151126) (lf 134703730999328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3375413) (lf 6789095454835348815892) (lf 3375413) (lf 3375413))) (node (node (lf 48929945329673) (lf 918820092602056732) (lf 48929945329673) (lf 48929945329673)) (node (lf 1414164371814629418) (lf 1053958868151468104) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195735) (lf 1130512370872401982) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408231) (lf 891795195497594902) (lf 3408231) (lf 3408231))) (node (node (lf 2617548835) (lf 1053936879261270060) (lf 2617548835) (lf 2617548835)) (node (lf 116561924366530) (lf 1053962166686498906) (lf 116561924366530) (lf 116561924366530)) (node (lf 16040943791) (lf 738665108095631368) (lf 16040943791) (lf 16040943791)) (node (lf 819749699509993516) (lf 7305676355290286866468) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 1155211) (lf 9060728952) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 864791192469504054) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1103489670777962516) (lf 14966972615) (lf 14966972615)) (node (lf 3260675) (lf 882782497342226444) (lf 3260675) (lf 3260675))) (node (node (lf 86321931657349) (lf 954846690732048408) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 128651317035066) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603545) (lf 1130514568150859812) (lf 48934106603545) (lf 48934106603545)) (node (lf 3506491) (lf 6272631656766815633428) (lf 3506491) (lf 3506491))) (node (node (lf 101165338624136) (lf 85770363502620) (lf 101165338624136) (lf 101165338624136)) (node (lf 1432179870104240182) (lf 128650914381896) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 6510223393) (lf 1103496271203270726) (lf 6510223393) (lf 6510223393)) (node (lf 3539315) (lf 738675007189975066) (lf 3539315) (lf 3539315))) (node (node (lf 11611185315) (lf 98964100038708) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453701) (lf 128651317035108) (lf 44535120453701) (lf 44535120453701)) (node (lf 1666396739890462770) (lf 7453250292487068925960) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 100064886734902) (lf 7453277330577507614758) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 7527046286980775231620) (lf 774702706844860440) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 8634058111277509328950) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 1130514567211335702) (lf 5839151123) (lf 5839151123)) (node (lf 3490073) (lf 7305703363693911605260) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 83571340247064) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7896161332227578953792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 1130507971483648042) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293515) (lf 7305793440084505690132) (lf 3293515) (lf 3293515))) (node (node (lf 15944730714125) (lf 7527136367765052981292) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953509409) (lf 112158642585676) (lf 35737953509409) (lf 35737953509409)) (node (lf 195719848542276) (lf 6272523563778688778248) (lf 195719848542276) (lf 195719848542276)) (node (lf 702645114081869848) (lf 891802890870751264) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 12416508069) (lf 1008905279020531764) (lf 12416508069) (lf 12416508069)) (node (lf 58829979607107) (lf 1130493675550572552) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224480056518695862450) (lf 7674701293364533772296) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 128652189450298) (lf 909820589123387434) (lf 128652189450298) (lf 128652189450298))))) (node (node (node (node (lf 1335443) (lf 963886877550231636) (lf 7231979461982978293816) (lf 1335443)) (node (lf 1400875) (lf 1008905281033994292) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1130525561388253192) (lf 1679437) (lf 1679437)) (node (lf 2056411) (lf 666609712812425228) (lf 2056411) (lf 2056411))) (node (node (lf 663601) (lf 819738701776470040) (lf 663601) (lf 663601)) (node (lf 3959873587) (lf 1053947873035026490) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653364932) (lf 1130534358689366042) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260711) (lf 5682272796012252938260) (lf 3260711) (lf 3260711))) (node (node (lf 31337759301653) (lf 864776894657544220) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719541) (lf 105561572802624) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 1130507972423172152) (lf 15101305045) (lf 15101305045)) (node (lf 3490139) (lf 765694405930991638) (lf 3490139) (lf 3490139))) (node (node (lf 12819095703) (lf 963864886713696300) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1008923972329013334) (lf 15235342531) (lf 15235342531)) (node (lf 1941739) (lf 6789077433839769534472) (lf 1941739) (lf 1941739)) (node (lf 864776899690758172) (lf 104459510726688) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 13221601413) (lf 123154362843232) (lf 891817185730150462) (lf 13221601413)) (node (lf 24741897609229) (lf 1053942375476838454) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 1130517865075179532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1040505) (lf 6051225687487578062860) (lf 1040505) (lf 1040505))) (node (node (lf 29139004497941) (lf 954846689523990552) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996995733) (lf 119853613269050) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976631447) (lf 16845045792) (lf 122609976631447) (lf 122609976631447)) (node (lf 3506485) (lf 7453178241490100633620) (lf 3506485) (lf 3506485))) (node (node (lf 48932092911641) (lf 8043735265026314502172) (lf 48932092911641) (lf 48932092911641)) (node (lf 12953559221) (lf 1053959967663112264) (lf 12953559221) (lf 12953559221)) (node (lf 123710025162911) (lf 1130525565012131902) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391851) (lf 738675003700281370) (lf 3391851) (lf 3391851))) (node (node (lf 11476967587) (lf 7822239241346715402292) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 1053962168028708954) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040730801) (lf 891787497707929608) (lf 16040730801) (lf 16040730801)) (node (lf 981879286095626284) (lf 7305703376888051138596) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1155085) (lf 702645108646051864) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 100064014434358) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395977) (lf 1130534358286712852) (lf 53331750395977) (lf 53331750395977)) (node (lf 3449251) (lf 7231862344203410636812) (lf 3449251) (lf 3449251))) (node (node (lf 117108257235077) (lf 8265105198911463276568) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 963875879145504832) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 1130496976098770982) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277119) (lf 6494019607249497178132) (lf 3277119) (lf 3277119))) (node (node (lf 1270064574820999186) (lf 1053928083168247836) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 864796144030826654) (lf 954875279242330188) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095056) (lf 1130517869235929162) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424633) (lf 7453277323980437848090) (lf 3424633) (lf 3424633))) (node (node (lf 12148056197) (lf 7822284277342989189172) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453641) (lf 8456700006) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007251) (lf 7453277314084833198088) (lf 2007251) (lf 2007251)) (node (lf 1008906381418037302) (lf 7305703380186586021930) (lf 1008906381418037302) (lf 1008906381418037302)))) (node (node (node (lf 1302663) (lf 7084360455804573614104) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 1008906380545622070) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 1130534358420930582) (lf 14295916739) (lf 14295916739)) (node (lf 3277083) (lf 7010591487311040937996) (lf 3277083) (lf 3277083))) (node (node (lf 1252047979033067543) (lf 1053925884144992280) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 9076653869361651826838) (lf 954868682172563520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 1130517867088445482) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490125) (lf 8191246162823429537812) (lf 3490125) (lf 3490125))) (node (node (lf 1279038238836817932) (lf 8633941012189639344172) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389105) (lf 8634040113371674230868) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 7305541231908302716936) (lf 61029808136231) (lf 61029808136231)) (node (lf 819738704393715736) (lf 909818389160312864) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 11879637129) (lf 7822338320538517733428) (lf 11879637129) (lf 11879637129)) (node (lf 1486246157188948034) (lf 1103478674856214536) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 8523817079) (lf 882780299661443080) (lf 8523817079) (lf 8523817079)) (node (lf 954868683447631936) (lf 828759094365454384) (lf 954868683447631936) (lf 954868683447631936)))))) (node (node (node (node (node (lf 1138821) (lf 105562445381696) (lf 7305793455477668479024) (lf 1138821)) (node (lf 12416589989) (lf 8043735278220454035508) (lf 12416589989) (lf 12416589989)) (node (lf 129206375243971) (lf 1103489669972656136) (lf 129206375243971) (lf 129206375243971)) (node (lf 8523800663) (lf 891787498916200456) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695919) (lf 8043591147639215128600) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 100064014680118) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 1130496975293464602) (lf 14698569923) (lf 14698569923)) (node (lf 3490077) (lf 8191183108030599725068) (lf 3490077) (lf 3490077))) (node (node (lf 118208171548823) (lf 6715425576528734748700) (lf 118208171548823) (lf 118208171548823)) (node (lf 66524279136309) (lf 963875881427320896) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610379350171) (lf 1130507971886301232) (lf 122610379350171) (lf 122610379350171)) (node (lf 3473749) (lf 738672804677025814) (lf 3473749) (lf 3473749))) (node (node (lf 103914386137229) (lf 94566053642284) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115490054320) (lf 1008922871475208276) (lf 106115490054320) (lf 106115490054320)) (node (lf 61030076604459) (lf 5682263782215928414216) (lf 61030076604459) (lf 61030076604459)) (node (lf 963853892201398296) (lf 828759092217905184) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 1409359877) (lf 116557561659476) (lf 7674737348549831868472) (lf 1409359877)) (node (lf 129204361732267) (lf 1053941276905127988) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495239061920055308) (lf 1103466580496564236) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007261) (lf 7010429357724455305228) (lf 2007261) (lf 2007261))) (node (node (lf 10134659219) (lf 83570937249816) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 6845694010) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 138000520839200) (lf 1761367) (lf 1761367)) (node (lf 3244331) (lf 7305586274501646270484) (lf 3244331) (lf 3244331))) (node (node (lf 31337759301641) (lf 864776897073512476) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 1053947874377547840) (lf 12416639129) (lf 12416639129)) (node (lf 14832738461) (lf 1130514569493037112) (lf 14832738461) (lf 14832738461)) (node (lf 3375461) (lf 7453313350578433622038) (lf 3375461) (lf 3375461))) (node (node (lf 53328528777241) (lf 1008900882987483180) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530236715075) (lf 117656200724566) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906480301) (lf 7674521149379438624776) (lf 15906480301) (lf 15906480301)) (node (lf 981870490002604060) (lf 936857579513495584) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1237127) (lf 9329115236) (lf 936856480538820676) (lf 1237127)) (node (lf 97318390292645) (lf 7896071254737473241142) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 1130488178797658132) (lf 14027448523) (lf 14027448523)) (node (lf 794689) (lf 7010456379322219577356) (lf 794689) (lf 794689))) (node (node (lf 83418980732527781374738436) (lf 7822338305145354944536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759956) (lf 123153758814266) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 1130496975964553252) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3522871) (lf 792714901499150356) (lf 3522871) (lf 3522871))) (node (node (lf 101715094462601) (lf 963856090218020892) (lf 101715094462601) (lf 101715094462601)) (node (lf 12684992669) (lf 123152013983816) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926440472734) (lf 1103496271069052996) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342703) (lf 882790193923620890) (lf 3342703) (lf 3342703))) (node (node (lf 15235113123) (lf 819754095073476660) (lf 15235113123) (lf 15235113123)) (node (lf 1468229558448218178) (lf 123153758863456) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 130857723101360) (lf 6493992579054663139336) (lf 130857723101360) (lf 130857723101360)) (node (lf 819754097556504628) (lf 7305739405685070168100) (lf 819754097556504628) (lf 819754097556504628)))) (node (node (node (lf 112710479093893) (lf 702645111464624152) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 918834387998048310) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206733) (lf 1130500273559961622) (lf 15101206733) (lf 15101206733)) (node (lf 3178773) (lf 8191093036038052151308) (lf 3178773) (lf 3178773))) (node (node (lf 117110136283269) (lf 8265123213309972791320) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 7822338327135587500096) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332377) (lf 1130517866820010022) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293511) (lf 7453277320681902964756) (lf 3293511) (lf 3293511))) (node (node (lf 8043492070650799079562) (lf 7084369473998944649260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015575691422) (lf 1008918473428697164) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 1130534362313244752) (lf 7181475939) (lf 7181475939)) (node (lf 3187075) (lf 7453313352777456877594) (lf 3187075) (lf 3187075))) (node (node (lf 161631833481250) (lf 864790091347263540) (lf 161631833481250) (lf 161631833481250)) (node (lf 48933703852041) (lf 1130484879457419272) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023603) (lf 7305739390291907379208) (lf 2023603) (lf 2023603)) (node (lf 105562444922938) (lf 828755795830571050) (lf 105562444922938) (lf 105562444922938))))) (node (node (node (node (lf 1138823) (lf 123154362794056) (lf 7453376415266868084784) (lf 1138823)) (node (lf 1515685) (lf 954862085102796852) (lf 1515685) (lf 1515685)) (node (lf 129207314800843) (lf 1103492968507588616) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986667575) (lf 8191264170624869285896) (lf 7986667575) (lf 7986667575))) (node (node (lf 401421) (lf 810731503863889944) (lf 401421) (lf 401421)) (node (lf 12953460909) (lf 918839882200645690) (lf 12953460909) (lf 12953460909)) (node (lf 48933972254741) (lf 1103489671180615706) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244321) (lf 7453367388276404027404) (lf 3244321) (lf 3244321))) (node (node (lf 6715326495144419672198) (lf 8633886960198017777692) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 1008911876358930496) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029609626) (lf 1130514568956166192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408215) (lf 909809593067241494) (lf 3408215) (lf 3408215))) (node (node (lf 990895282651873428) (lf 918828890439909420) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5033746499) (lf 116556689080404) (lf 5033746499) (lf 5033746499)) (node (lf 131407411962059) (lf 7305577260705321746440) (lf 131407411962059) (lf 131407411962059)) (node (lf 83571944243224) (lf 855785088431357984) (lf 83571944243224) (lf 83571944243224)))) (node (node (node (lf 4630814725) (lf 1008923973335646294) (lf 909828285704781880) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 918834384642457654) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301381) (lf 1130494775330652172) (lf 121510062301381) (lf 121510062301381)) (node (lf 1810621) (lf 5682272791614206427148) (lf 1810621) (lf 1810621))) (node (node (lf 10403111059) (lf 7896071238244798824472) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1053954470104891450) (lf 1482805) (lf 1482805)) (node (lf 65427317907527) (lf 134703328296992) (lf 65427317907527) (lf 65427317907527)) (node (lf 3457325) (lf 6125012668180596998164) (lf 3457325) (lf 3457325))) (node (node (lf 31338296188949) (lf 954848888547246108) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953526425) (lf 963886874261880904) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 1130534360702631992) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506533) (lf 7674728322658879438870) (lf 3506533) (lf 3506533))) (node (node (lf 53330676293657) (lf 94566053888044) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042086981) (lf 1008926171754922074) (lf 55531042086981) (lf 55531042086981)) (node (lf 201219084509290) (lf 7305604282303086018568) (lf 201219084509290) (lf 201219084509290)) (node (lf 85771236081692) (lf 1071967769371164704) (lf 85771236081692) (lf 85771236081692)))) (node (node (node (lf 1188989885655097348) (lf 128652189565034) (lf 999907975236354118) (lf 1188989885655097348)) (node (lf 95119232770189) (lf 864791190858891318) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1130500273425743892) (lf 13893198023) (lf 13893198023)) (node (lf 3219847) (lf 765688905285763084) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626131) (lf 8043735262827291246616) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 8053899322) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1130507971080994852) (lf 53332287348821) (lf 53332287348821)) (node (lf 3391803) (lf 891794094777696276) (lf 3391803) (lf 3391803))) (node (node (lf 101165338640532) (lf 1008892086491807772) (lf 101165338640532) (lf 101165338640532)) (node (lf 69823350956091) (lf 8456536136) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018337) (lf 1103512763743715396) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424627) (lf 6493992588950267789338) (lf 3424627) (lf 3424627))) (node (node (lf 55528894341157) (lf 864790088797077556) (lf 55528894341157) (lf 55528894341157)) (node (lf 117661100425350) (lf 8053899364) (lf 117661100425350) (lf 117661100425350)) (node (lf 811091) (lf 7453232278088559411208) (lf 811091) (lf 811091)) (node (lf 1008905281906409524) (lf 999889283538681892) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 918820095354028164) (lf 774702703623634968) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16040468655) (lf 954863185017077814) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1130511268676403222) (lf 6107603027) (lf 6107603027)) (node (lf 3227927) (lf 7453250294686092181516) (lf 3227927) (lf 3227927))) (node (node (lf 7822230218758660702340) (lf 1008889887468552216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322663) (lf 918839883945574464) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769417) (lf 1130500274902138922) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195211) (lf 7674674278363839266836) (lf 3195211) (lf 3195211))) (node (node (lf 1286173) (lf 1053936877918699564) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 112158239916108) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442819) (lf 5682227753418909384712) (lf 15772442819) (lf 15772442819)) (node (lf 3383707) (lf 7453340374375221149722) (lf 3383707) (lf 3383707))) (node (node (lf 12282355879) (lf 918833285130944564) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 134699301470216) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 7231979435594699227144) (lf 1859795) (lf 1859795)) (node (lf 117657073008698) (lf 7453367404769078444074) (lf 117657073008698) (lf 117657073008698))))) (node (node (node (node (lf 1204363) (lf 9329164360) (lf 909823887658270768) (lf 1204363)) (node (lf 1450121) (lf 981883682867068980) (lf 1450121) (lf 1450121)) (node (lf 8634058124478226456714) (lf 134699301928968) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8120901689) (lf 999873890375893000) (lf 8120901689) (lf 8120901689))) (node (node (lf 663561) (lf 819738699897421848) (lf 663561) (lf 663561)) (node (lf 1466419) (lf 1008911876090232890) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 1130517866014703642) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162407) (lf 891789697939456012) (lf 3162407) (lf 3162407))) (node (node (lf 1253401) (lf 7527091322972686172188) (lf 1253401) (lf 1253401)) (node (lf 11511056563710617616408) (lf 105559962189888) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14832853205) (lf 1130525564072607792) (lf 14832853205) (lf 14832853205)) (node (lf 3391835) (lf 738672808166719510) (lf 3391835) (lf 3391835))) (node (node (lf 10671579287) (lf 954857687056285740) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 116556689244244) (lf 15235326147) (lf 15235326147)) (node (lf 9224444023324234301610) (lf 675614713043927048) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 810733704162213916) (lf 882809985133166624) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 13221568645) (lf 119856096542810) (lf 7674728344649111994430) (lf 13221568645)) (node (lf 1417261) (lf 1008906378532044854) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 1130507969470382092) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523604031) (lf 7453160222693544607756) (lf 8523604031) (lf 8523604031))) (node (node (lf 7748434236364146507923) (lf 8633941001194523066392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112869908) (lf 116556688949306) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 103367511405016791359471638) (lf 138002265882656) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3391797) (lf 7010456383720266088468) (lf 3391797) (lf 3391797))) (node (node (lf 48932092846101) (lf 918820093944234012) (lf 48932092846101) (lf 48932092846101)) (node (lf 1414164371814629402) (lf 116556286296136) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195727) (lf 1130514569895690302) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424615) (lf 7674755344256643710998) (lf 3424615) (lf 3424615))) (node (node (lf 2885984291) (lf 94566456688684) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 119854821326938) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407344681134) (lf 828737101985218568) (lf 131407344681134) (lf 131407344681134)) (node (lf 94567328596012) (lf 7453250307880231714852) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1269899) (lf 9329164408) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 954863182198407222) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 1103490770289606676) (lf 16040714439) (lf 16040714439)) (node (lf 3293443) (lf 909804095509102604) (lf 3293443) (lf 3293443))) (node (node (lf 99516339658901) (lf 954846691940007960) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508519) (lf 8456699962) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 1103496268921569316) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522875) (lf 6493992585651732906004) (lf 3522875) (lf 3522875))) (node (node (lf 1269787) (lf 85769960865820) (lf 1269787) (lf 1269787)) (node (lf 1432213954964701238) (lf 128651317035080) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 123710025212113) (lf 1130517868967493702) (lf 123710025212113) (lf 123710025212113)) (node (lf 3252619) (lf 747682206444732442) (lf 3252619) (lf 3252619))) (node (node (lf 12148056227) (lf 98964502691892) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964805) (lf 8456700004) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 765686709349597192) (lf 2023669) (lf 2023669)) (node (lf 864791193341919286) (lf 828753596807315494) (lf 864791193341919286) (lf 864791193341919286)))) (node (node (node (lf 1302667) (lf 774702707247513624) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 981884782378696758) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 1130517865746268182) (lf 6107586627) (lf 6107586627)) (node (lf 3162395) (lf 7453277316283856453644) (lf 3162395) (lf 3162395))) (node (node (lf 47832447000599) (lf 83570937610264) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 8265096213702441074752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1130512369530224682) (lf 1794139) (lf 1794139)) (node (lf 3375437) (lf 882786896731209748) (lf 3375437) (lf 3375437))) (node (node (lf 18143888187405) (lf 7822284272944942678060) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806208975238511067168) (lf 1053954471044661324) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 195719848542244) (lf 6493884492663606050824) (lf 195719848542244) (lf 195719848542244)) (node (lf 774702707851493400) (lf 909817289648668704) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 11208532105) (lf 98962757976116) (lf 11208532105) (lf 11208532105)) (node (lf 1486237360156401730) (lf 1103473177297993736) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2007253) (lf 855758701897170952) (lf 2007253) (lf 2007253)) (node (lf 9329115194) (lf 8191264189316566958122) (lf 9329115194) (lf 9329115194))))) (node (node (node (node (lf 1597587) (lf 981901276059746388) (lf 7305766438277950718008) (lf 1597587)) (node (lf 58827831877675) (lf 98964100382772) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 1103512759717183496) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 6051198665889813790732) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 819738703118647320) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 105561169854522) (lf 3959840803) (lf 3959840803)) (node (lf 1098999269653364884) (lf 134701180551200) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3309863) (lf 675621310113693716) (lf 3309863) (lf 3309863))) (node (node (lf 48929945346069) (lf 954848888547131420) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639157) (lf 1053947873035337792) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 1103489673193881656) (lf 15101305037) (lf 15101305037)) (node (lf 3539291) (lf 7453277321781414592534) (lf 3539291) (lf 3539291))) (node (node (lf 14966579351) (lf 8634058105779951190060) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 1008923972731666518) (lf 14161633475) (lf 14161633475)) (node (lf 15906726093) (lf 7010438362724686807048) (lf 15906726093) (lf 15906726093)) (node (lf 954848891969896476) (lf 891820483057057824) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 11074183301) (lf 123154362990688) (lf 936853182003937342) (lf 11074183301)) (node (lf 26941055082509) (lf 100063611666486) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 134699570364428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1040481) (lf 6125012663782550487052) (lf 1040481) (lf 1040481))) (node (node (lf 46731190542357) (lf 963853888912949272) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 1053962166686400570) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 138003608223776) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522869) (lf 693635712381304852) (lf 3522869) (lf 3522869))) (node (node (lf 48932092846089) (lf 954848889621086236) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559213) (lf 117655797940296) (lf 12953559213) (lf 12953559213)) (node (lf 122610245099679) (lf 1130534361105285182) (lf 122610245099679) (lf 122610245099679)) (node (lf 3441003) (lf 765696601867157530) (lf 3441003) (lf 3441003))) (node (node (lf 12013838499) (lf 7896026217641687826484) (lf 12013838499) (lf 12013838499)) (node (lf 116561924366468) (lf 119855224127578) (lf 116561924366468) (lf 116561924366468)) (node (lf 1941713) (lf 909801896485847048) (lf 1941713) (lf 1941713)) (node (lf 1008900883859898412) (lf 7453277329477995986980) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 3020005381) (lf 7084252369413516525592) (lf 3020005381) (lf 3020005381)) (node (lf 8707709976289488486564) (lf 7822338321638029361206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448841) (lf 1130488178931875862) (lf 5436448841) (lf 5436448841)) (node (lf 3514795) (lf 7305649320498383061004) (lf 3514795) (lf 3514795))) (node (node (lf 117110136316053) (lf 963853889852588056) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 1008911876090298432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 1130500274633703462) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326271) (lf 6789167512429386874900) (lf 3326271) (lf 3326271))) (node (node (lf 120407194837147) (lf 85770363666460) (lf 120407194837147) (lf 120407194837147)) (node (lf 105565935550638) (lf 954875279644983372) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101313232) (lf 1130525565817438282) (lf 15101313232) (lf 15101313232)) (node (lf 3449251) (lf 792718202718519322) (lf 3449251) (lf 3449251))) (node (node (lf 99517413499013) (lf 7896071253637961613364) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 128651317149802) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007219) (lf 7674638242969750470664) (lf 2007219) (lf 2007219)) (node (lf 1053942377691824182) (lf 7453277332776530870314) (lf 1053942377691824182) (lf 1053942377691824182)))) (node (node (node (lf 1433735) (lf 810731500642664472) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 100063612010550) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 134700509429786) (lf 14295916691) (lf 14295916691)) (node (lf 3375389) (lf 7305739392490930634764) (lf 3375389) (lf 3375389))) (node (node (lf 1252047979033059346) (lf 83571340410904) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 9076653868811560468630) (lf 954868682575216704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 1130525563669954602) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3539277) (lf 909808494495481876) (lf 3539277) (lf 3539277))) (node (node (lf 1279039888305586188) (lf 864785694508711980) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 869299194305118384) (lf 963886876543598676) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400242012121219142) (lf 7453115184498247565320) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 83572212318232) (lf 91265370996768) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 1450151) (lf 918833286741590068) (lf 1450151) (lf 1450151)) (node (lf 113813212455107) (lf 1130500272620437512) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147495) (lf 8191237149027105013768) (lf 8121147495) (lf 8121147495)) (node (lf 981890281211904064) (lf 7231979457584931782704) (lf 981890281211904064) (lf 981890281211904064)))))) (node (node (node (node (node (lf 1204357) (lf 105562176995392) (lf 7453367408067613327408) (lf 1204357)) (node (lf 11879620745) (lf 8265096207105371308084) (lf 11879620745) (lf 11879620745)) (node (lf 129207314784459) (lf 1130511267736879112) (lf 129207314784459) (lf 129207314784459)) (node (lf 8523800631) (lf 8191246156226359771144) (lf 8523800631) (lf 8523800631))) (node (node (lf 927837191354269830) (lf 810731502521712664) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 11879702701) (lf 1053942376416755766) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 1130500273828397082) (lf 14698569875) (lf 14698569875)) (node (lf 3522845) (lf 7231979437793722482700) (lf 3522845) (lf 3522845))) (node (node (lf 118209782161559) (lf 8043591149838238384156) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 963875881829974080) (lf 35737953558553) (lf 35737953558553)) (node (lf 122610245066907) (lf 1103489672657010736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490133) (lf 765694402843901974) (lf 3490133) (lf 3490133))) (node (node (lf 121506572181645) (lf 94566456295468) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 1008922872817385556) (lf 1597507) (lf 1597507)) (node (lf 1630363545429098570) (lf 666607513789169672) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 981868290979348504) (lf 891809487940616224) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 2483101701) (lf 116557293273172) (lf 891813887195267128) (lf 2483101701)) (node (lf 129204227498147) (lf 1053941277307781172) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082885) (lf 1130488178260787212) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007229) (lf 7305577262904345001996) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 83571339903000) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 8053653562) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 134702522892320) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260715) (lf 7453160227091591118868) (lf 3260715) (lf 3260715))) (node (node (lf 48929945346057) (lf 864776897207730204) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 105561572966464) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1103496270263746616) (lf 1826911) (lf 1826911)) (node (lf 3391845) (lf 828744800714293270) (lf 3391845) (lf 3391845))) (node (node (lf 4362346525) (lf 94566053871660) (lf 4362346525) (lf 4362346525)) (node (lf 46734412161093) (lf 1053959968602800214) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 675614716802023432) (lf 1957999) (lf 1957999)) (node (lf 1008892087766876188) (lf 108857557303328) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 1368199) (lf 9329164388) (lf 999906875724726340) (lf 1368199)) (node (lf 103915728511147) (lf 8043645207327418089526) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448519) (lf 137998641659924) (lf 14027448519) (lf 14027448519)) (node (lf 3162371) (lf 7231817308207136849932) (lf 3162371) (lf 3162371))) (node (node (lf 86321931657363) (lf 918817894920978456) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 8053882938) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 1103478676735262756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178809) (lf 828743699054985236) (lf 3178809) (lf 3178809))) (node (node (lf 101715094446217) (lf 963856090620674076) (lf 101715094446217) (lf 101715094446217)) (node (lf 864795044384964764) (lf 123153356161096) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1004422578034032798) (lf 134703328460868) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3482023) (lf 909811792090497050) (lf 3482023) (lf 3482023))) (node (node (lf 8338730055520019054755) (lf 8633895980591412068404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468229559387742274) (lf 1053965466160939104) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 974947) (lf 6789140484234552836104) (lf 974947) (lf 974947)) (node (lf 98965375107124) (lf 7674674287159932289060) (lf 98965375107124) (lf 98965375107124)))) (node (node (node (lf 112711552835717) (lf 702645111598841880) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 8265096208204882935862) (lf 11879702699) (lf 11879702699)) (node (lf 123159329751244) (lf 1103483073842315286) (lf 123159329751244) (lf 123159329751244)) (node (lf 3195157) (lf 747674509863337996) (lf 3195157) (lf 3195157))) (node (node (lf 6641530511650192507012) (lf 8634058094784834912280) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 7896125303430559924288) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 134701315194918) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408201) (lf 792714904183635988) (lf 3408201) (lf 3408201))) (node (node (lf 981871590655615114) (lf 8633895976193365557292) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1581121) (lf 1008918473562914892) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 1130534363252768862) (lf 6778806339) (lf 6778806339)) (node (lf 3219847) (lf 7674674281662374150170) (lf 3219847) (lf 3219847))) (node (node (lf 161635054706722) (lf 8633941016587685855284) (lf 161635054706722) (lf 161635054706722)) (node (lf 12101460473106039095364) (lf 1103464381204840456) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2056419) (lf 7453313342881852227592) (lf 2056419) (lf 2056419)) (node (lf 116557292929082) (lf 7231979454286396899370) (lf 116557292929082) (lf 116557292929082))))) (node (node (node (node (lf 1204359) (lf 9060679752) (lf 7674737344151785357360) (lf 1204359)) (node (lf 1351817) (lf 954862085505450036) (lf 1351817) (lf 1351817)) (node (lf 129207314768067) (lf 1130514566271811592) (lf 129207314768067) (lf 129207314768067)) (node (lf 16577650871) (lf 8781559980984648679432) (lf 16577650871) (lf 16577650871))) (node (node (lf 663565) (lf 810731504266543128) (lf 663565) (lf 663565)) (node (lf 1450157) (lf 954868679756480570) (lf 1450157) (lf 1450157)) (node (lf 1531272257522516036) (lf 1130511268944838682) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293473) (lf 882782498684698636) (lf 3293473) (lf 3293473))) (node (node (lf 7895918115861830975622) (lf 810733702887145500) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 66524816023605) (lf 1008911876493148224) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224362949183415074970) (lf 1103496269726875696) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424599) (lf 82469277925398) (lf 3424599) (lf 3424599))) (node (node (lf 990895282651873420) (lf 8265096202707324796972) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13356277955) (lf 116556286443604) (lf 13356277955) (lf 13356277955)) (node (lf 131407411765419) (lf 7453151213295266594824) (lf 131407411765419) (lf 131407411765419)) (node (lf 83571944390680) (lf 891813885987192864) (lf 83571944390680) (lf 83571944390680)))) (node (node (node (lf 9463472261) (lf 117656804704342) (lf 8191264197013148352568) (lf 9463472261)) (node (lf 1053937981860438154) (lf 954863182198292534) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130306155323589) (lf 1130496974353940492) (lf 130306155323589) (lf 130306155323589)) (node (lf 1126034063100707004) (lf 6051207673089068548108) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 12013723795) (lf 8265006119719660945432) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579237) (lf 112158239719482) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232641372183) (lf 138001863180320) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522861) (lf 6272586620770541846548) (lf 3522861) (lf 3522861))) (node (node (lf 48930482233365) (lf 85769960620060) (lf 48930482233365) (lf 48930482233365)) (node (lf 864792845495992472) (lf 1008922871206674504) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 69825364451415) (lf 1103489673596534846) (lf 69825364451415) (lf 69825364451415)) (node (lf 3539301) (lf 882787996242837526) (lf 3539301) (lf 3539301))) (node (node (lf 10625756967207516209176) (lf 94566456541228) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 117111747289283) (lf 119854821310554) (lf 117111747289283) (lf 117111747289283)) (node (lf 1648386740300103782) (lf 7453178234893030866952) (lf 1648386740300103782) (lf 1648386740300103782)) (node (lf 85771236130844) (lf 114355115524128) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 10268778629) (lf 128651921178730) (lf 10268778629) (lf 10268778629)) (node (lf 103915460059277) (lf 8633941017687197483062) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 1103483073708097556) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 828739301008474124) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670547) (lf 8265096191712208519192) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638441930791) (lf 8456552506) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106603593) (lf 1103489671851704356) (lf 48934106603593) (lf 48934106603593)) (node (lf 3440955) (lf 909808493555613716) (lf 3440955) (lf 3440955))) (node (node (lf 828746454143238280) (lf 1008892086894460956) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823350956087) (lf 8053899336) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332689952801) (lf 1130534361507938372) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473779) (lf 6789140494130157486106) (lf 3473779) (lf 3473779))) (node (node (lf 55528894275589) (lf 954862082686664756) (lf 55528894275589) (lf 55528894275589)) (node (lf 117661570228358) (lf 8456552548) (lf 117661570228358) (lf 117661570228358)) (node (lf 811059) (lf 747672310840082440) (lf 811059) (lf 811059)) (node (lf 98965375451188) (lf 765703202024013862) (lf 98965375451188) (lf 98965375451188)))) (node (node (node (lf 918828891447050372) (lf 7822194189957278826520) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745452199) (lf 963870383869182006) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1130512368188047382) (lf 6107619411) (lf 6107619411)) (node (lf 3277079) (lf 765688908372852748) (lf 3277079) (lf 3277079))) (node (node (lf 7822230220957683957892) (lf 1008889887871205400) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 918839885153534016) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287234073) (lf 1103483075184492586) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244363) (lf 828743701202665492) (lf 3244363) (lf 3244363))) (node (node (lf 18143888236565) (lf 94566053527596) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592305) (lf 112158642569292) (lf 4362592305) (lf 4362592305)) (node (lf 15772442787) (lf 630578716770140168) (lf 15772442787) (lf 15772442787)) (node (lf 3473791) (lf 855768597501820954) (lf 3473791) (lf 3473791))) (node (node (lf 819750800901554310) (lf 954862082686779444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 137997836353544) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 7305766411889671651336) (lf 1859763) (lf 1859763)) (node (lf 119856096297018) (lf 882798991359115306) (lf 119856096297018) (lf 119856096297018))))) (node (node (node (node (lf 1335435) (lf 112159515148364) (lf 936845485422542896) (lf 1335435)) (node (lf 1515657) (lf 981883683269722164) (lf 1515657) (lf 1515657)) (node (lf 8634058123378647646346) (lf 137997836812296) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1693419988264353848) (lf 1071931485487562760) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 401441) (lf 7822239225953552613400) (lf 401441) (lf 401441)) (node (lf 3691421747) (lf 105559827677242) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 137999044771866) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211559) (lf 8191264172823892541452) (lf 3211559) (lf 3211559))) (node (node (lf 18143619768341) (lf 819740902141902876) (lf 18143619768341) (lf 18143619768341)) (node (lf 11511308769138242404376) (lf 1053947873035321408) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 14832853197) (lf 1130534360165761072) (lf 14832853197) (lf 14832853197)) (node (lf 3440987) (lf 747680007421476886) (lf 3440987) (lf 3440987))) (node (node (lf 12819095707) (lf 954857687458938924) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 981902374564741206) (lf 13624729795) (lf 13624729795)) (node (lf 9224435015574619766954) (lf 6051207670890045292552) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 819740903416971292) (lf 891817184522125344) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 10000375941) (lf 119856096591962) (lf 882809986475393086) (lf 10000375941)) (node (lf 26941055131685) (lf 100062269489206) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 1103489670241091596) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438225983) (lf 675616915825278988) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 864774699392434200) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 117655797940282) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215052822) (lf 138002668584992) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3424565) (lf 7231817312605183361044) (lf 3424565) (lf 3424565))) (node (node (lf 31338296188937) (lf 918820094346887196) (lf 31338296188937) (lf 31338296188937)) (node (lf 1414164371814563866) (lf 116556688949320) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195679) (lf 1130517868430622782) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457383) (lf 909809594007109654) (lf 3457383) (lf 3457383))) (node (node (lf 2886000675) (lf 7084369478396991160372) (lf 2886000675) (lf 2886000675)) (node (lf 112163408068740) (lf 119855223980122) (lf 112163408068740) (lf 112163408068740)) (node (lf 1958097) (lf 855758700152094728) (lf 1958097) (lf 1958097)) (node (lf 954857688331354156) (lf 7674611236765148987428) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 1400971) (lf 6641530511643681980440) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 1008906378532159542) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 134700107235348) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 76971719786508) (lf 3318163) (lf 3318163))) (node (node (lf 117108525703317) (lf 954846692342661144) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508503) (lf 918839882200711232) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526963769431) (lf 134701180977188) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211583) (lf 6789140490831622602772) (lf 3211583) (lf 3211583))) (node (node (lf 50031738724379) (lf 85770363519004) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 8456699976) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709958095056) (lf 134703462678598) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375481) (lf 7453250302382673575962) (lf 3375481) (lf 3375481))) (node (node (lf 12148121765) (lf 864790089333997620) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 128650914381926) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056437) (lf 7231916385199915925512) (lf 2056437) (lf 2056437)) (node (lf 954863185889493046) (lf 855775194571587622) (lf 954863185889493046) (lf 954863185889493046)))) (node (node (node (lf 1433739) (lf 6715425574329711493144) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 981884782781349942) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 137998776336406) (lf 14430150867) (lf 14430150867)) (node (lf 3195163) (lf 792710506137124876) (lf 3195163) (lf 3195163))) (node (node (lf 1252030384833749010) (lf 83571340263448) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 9076653869361651925142) (lf 954868680830386240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 1103492970789290026) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440973) (lf 7674737328758622568468) (lf 3440973) (lf 3440973))) (node (node (lf 1279039888305635348) (lf 7896071249239915102252) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691421881) (lf 112158642733132) (lf 106115691421881) (lf 106115691421881)) (node (lf 1603336999258325028) (lf 6789032397843495747592) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 774702708119928856) (lf 90165859352608) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 1368229) (lf 98964100153396) (lf 1368229) (lf 1368229)) (node (lf 1486246156249423938) (lf 1130494775062216712) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2007221) (lf 7305793433487435923464) (lf 2007221) (lf 2007221)) (node (lf 9329164346) (lf 7305739412282139934768) (lf 9329164346) (lf 9329164346))))) (node (node (node (node (lf 1597603) (lf 1008922873824018516) (lf 855785090176237624) (lf 1597603)) (node (lf 1342104577746755618) (lf 98964503035956) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1495239061920104516) (lf 1130534357481406472) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056413) (lf 6272559594774731063308) (lf 2056413) (lf 2056413))) (node (node (lf 1543675923) (lf 819738703521300504) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 105561572507706) (lf 3959840787) (lf 3959840787)) (node (lf 1098995421161226388) (lf 137999715434528) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326247) (lf 6272568606372032331796) (lf 3326247) (lf 3326247))) (node (node (lf 18143619768329) (lf 85769960505372) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107974297) (lf 105561170165824) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304989) (lf 1103490772705525816) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 792716003695263766) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 981879284820557868) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 117655798054998) (lf 15235375299) (lf 15235375299)) (node (lf 15906726061) (lf 7231799291609604079624) (lf 15906726061) (lf 15906726061)) (node (lf 954848892238331932) (lf 909834881834975264) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 13221666949) (lf 123154631426144) (lf 7674737355146901635140) (lf 13221666949)) (node (lf 1351106279510458404) (lf 100064014319670) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854109071898132620) (lf 1130525561656688652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1040449) (lf 6272586616372495335436) (lf 1040449) (lf 1040449))) (node (node (lf 46732801155093) (lf 1008889885857742872) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447573) (lf 119854821228602) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 138004682096672) (lf 135804653068439) (lf 135804653068439)) (node (lf 3359031) (lf 8781343814799604269076) (lf 3359031) (lf 3359031))) (node (node (lf 84628054252200188107210760) (lf 954848889755303964) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953559197) (lf 117656200593480) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708973774) (lf 1103490773510832196) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3457387) (lf 792718200034033690) (lf 3457387) (lf 3457387))) (node (node (lf 15235063971) (lf 8043600170231632674868) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 123153356193888) (lf 1630279) (lf 1630279)) (node (lf 1941681) (lf 936823494652723208) (lf 1941681) (lf 1941681)) (node (lf 1053936880133685292) (lf 7674638258362913259556) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 5167620109) (lf 702645109585575960) (lf 5167620109) (lf 5167620109)) (node (lf 8707655931444491223180) (lf 8265060179407863906358) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 137998775877654) (lf 123709085573325) (lf 123709085573325)) (node (lf 3547567) (lf 7453223273088327909388) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626117) (lf 963853889986805784) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 105559827742784) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526426882073) (lf 1130507971215212582) (lf 66526426882073) (lf 66526426882073)) (node (lf 3350935) (lf 7453250299084138692628) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 7896017206044386557996) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935550622) (lf 963882478497087564) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101296848) (lf 1130534361910591562) (lf 15101296848) (lf 15101296848)) (node (lf 3473785) (lf 7010591495007622332442) (lf 3473785) (lf 3473785))) (node (node (lf 810742502000967812) (lf 8043645206227906461748) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852101) (lf 1103458883646619656) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056439) (lf 792708307113869320) (lf 2056439) (lf 2056439)) (node (lf 100064887242806) (lf 792726998811541546) (lf 100064887242806) (lf 100064887242806)))) (node (node (node (lf 1695879) (lf 7527082313574408159256) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 100064014663734) (lf 4362477613) (lf 4362477613)) (node (lf 14698602707) (lf 137999044313114) (lf 14698602707) (lf 14698602707)) (node (lf 3391773) (lf 7453313345080875483148) (lf 3391773) (lf 3391773))) (node (node (lf 100615582834835) (lf 774704901707366428) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 8265105220901695832128) (lf 1515577) (lf 1515577)) (node (lf 1558297154224275482) (lf 1130534359763107882) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375445) (lf 936830092259754004) (lf 3375445) (lf 3375445))) (node (node (lf 86322065875085) (lf 864785694911365164) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624304824) (lf 963886876946251860) (lf 106115624304824) (lf 106115624304824)) (node (lf 13208400242012121219110) (lf 630578720528236552) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 864774700667502616) (lf 828755793682972704) (lf 864774700667502616) (lf 864774700667502616))) (node (node (lf 12416508041) (lf 918833288083767348) (lf 12416508041) (lf 12416508041)) (node (lf 120410416455883) (lf 1103483072902791176) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147479) (lf 8781532959386884407304) (lf 8121147479) (lf 8121147479)) (node (lf 1008911878976176192) (lf 7305766433879904206896) (lf 1008911878976176192) (lf 1008911878976176192)))))))
set_option maxRecDepth 524288 in
private def p33933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43b4392511b87ea43842c2861b0c3213e4889c6311775438687083f8a1a300e403549ab87f226744d590d121c1444687f9116a1a3186402b8271045e44440cd86210c3a083c10b825d04e24342674c1b70dda2ece11086970ece1a8a4d5c3f5133a0fe44d5819b1a86435466985850b561d04328869917661bb46744bb38c3618645d986ed09f2320a6a1c4532225334e30c861b212e449a4d5c3f507f2187488d912500a626ac11a82370b8a43948958585043a35446698aa50072083c0378c0f08620f5c6a1512b8c3244aa894d0e50b8926ae30e85c5223626ac89283f507f24394310861d0436097430c820f22521614895cbd90c762f5a894c093181d26ae892911b07f20fd430e8619135616142e290e5224f025c65a5125a2120fe288dc99d07f2446c888809317f1444630c805704e208bc8888d4ea237066c310911b224709c41b0836505ca0e1288dc19b21aa0fe4310861d21fe083c12e9117011a30ba88bc053005e01aa87fc0450c42187c87f86210c3e00bc0188190a1cb11148725103812e440a88ac61d0b894446029819b0c3209c41178365049a0b9410c5105836208ca376c1b703cd0fe64ce83f519ba441488b819b223633b4886821707f2344432bc09919490fe601781b70336435464380530dda1a5c34e864d0cae0fe43728d1521f3112430d90e51a1a151c88984a51a1615ec1c683c68ddb066c88a82cd21f10fe602986a30dda44448728d0d0b0a13e411083f9046a106c03750e580a6186c30c90e4a24302446525117933a445c88fc6210bd6177c17c838506b944761c383caa227186c889511b8c4209c48745119803608ca88bc2172219445630c81e521ae06c467682710465444e25e8546a22311142238d0d1a1616141c684f907f5435602a90d4a21f0e341fb499d933a4424882d105186144260469108a21b32940488bfca21730bc0468ceca213025c615510780b21114043510581163292881c09317dd43f63aa866c933b07dc13a8621133a43f287dc7650cd526764ce8cc9012e327a4cec99d194a02441018bfc933b0fd413a805321a643cc0cb819f0106188430e825d046e014c30d8619012e026c4ce8cb721ca32d2879cced21c3025c651467b8e8619ea4cec61b0c3216144ce809718fe13e465e50d38c32440a1fac6210c3a18641fa90d300a643cc870827521f60974881c1c1046543ee87090fb197d0b8e1bd82e306b943861fa90e11a2e32fc0488c1f2206066c882828d06b944162f585df04220be2881c26b051a0d82880c2cd06b943f61b2836105c60e12879d0d307ea094c68b820f21e543de3b28694a1d30d948748360a1a732fc0458c408cef1d9c33b4d4f8c42187430c86f184c2099402b8271037608ca1faccbf21ee01d40cf819b032e359c63d8c9b21a6028c04580910132310460f8d65005e01bc20d84290862357c6a784f90716056c1fa867b0e861bc287bd0fd197e43dc03e86210c3e022c0488c41183e014c01790d500d643fe0c6814100a143f687b90f9197e18842f585df05f209d41b0838521f702440fd8c1e82cf01540b350d3a1a605c40298c40a1f318841ae836504d60e1203ec5eb0bbe011402382f900f943de65f90e11a2e08440488c1ea1eb065c86750f38126307a878c1e521df19bc3a1869a8ccf1d9c33350ed8eda1d22875c36521d30c841c250e78c32436e02b90daa1cb10a420a508980b24222871c2b100560742870c097197d437e33881b703ca195c34e50dd888a156a39dc7690e75435630d90d4a1b709c411750d980aa435286bc1b703c94356056816aa1a705b40b7817118b6310401b806a80fb01ec03e8364a1a30e141b050cf8c36433602a816a86bf114c2ab435d86be02041ae50cb8c3209e42da86c581060d8232fc65f0d8942ee85d86caa193041c17c50c782ae05da862c2b50eb21ad63b486b4a18317dc86050c38c120f0c25850c185420b1285fc1bf00411afe3b686bea17b17d423b852301ae127285dc76d0d6542e623684908e9b03d416e47138e9a174a381c6810ce71d74381465d8cba19ca330c6610e2613f285bc4ff066a1c6e38d87230da542d637f870f8eda1c4a32dc4b107e21c3c27e865b0e2d1c2e3b6870aa1670ad4858c6810d6f1d7435b50af8516021a856c46f09fd42ae00d801d0ae142a619f862ea14f09c411550a584de08b2851c59d0a2e101c21c50a1899e427e235848ea13b001c00e83b4a13706ec125822aa1330af405480e6a0f70e5c83d509780b211341cb8418a12b17dc193833b0585424e05280e6a1230cf4317508f80920f2a846c7430cdd422e03c807f004106fe0de81bf0be5130e2618049089a0f2a1e4c049089a0f22844c44f0831421e22b8086a10b147421f50838bc217b42625081814a03a283fc51d088541f630c8ad2a0f701642268410899313242f184c2a0f315543175077981e13e460d507180b20e448385075888e1506024838f079514fe2a080830a7d41ce0218050a0e3109c2228410a0df111c1e4506d8a4a0d14317506b8bd2176c19f90698a4a18ba833c273045d41960e0822aa0c71d64393c7690e4d41862f485db0b4a417e28e862ea0bb17c42f18195032e0bda82dc3f10a051dae3b6876aa0b302cc0b2505788f611f4010505585360d2c1995053838209bc0f7505188de13f2827c3c307cd) (ReplayFast.packedGroup 6 0x19440cb8c7f190a19ac16bc09117d50a7e14c82b2853b0a7c14e8d0504260a7c0fc8c8b21aa0cdc31f9150853b07e414f8c8b21aa31a411a8c8f19e60a74365876d0d6608dc11c8c352296314404f831505320acc17f915106e632aa0fcc29f053a1b3c3ae86c3046a0b3414d83f721aa42546348c8f19e6451c66f81f91a360b5c44541f983e607e466682371a09451e1669095046a323c67990d518d20b4c68d9147046e34141089149a29e300a647c0550c32323a8a3cd1b199a082c1028c0301263412445c2cd212a337c16d888b03ee3332445c2ff21aa0b3484a8c6900aa08d431085d70bd618640e482c3228e433c040822f195633cc09082370476341461a81fb2296052462882b11115451e166909500aa08d430c801b046233cc11b81fd1a0943ae31d8a24a12b45144d5c19706c90fde14d82cd053e0a74367875d0d861b2c3b686b3046a186464590e7228a0d741b28c850336317463f83f70c0e42541698c8913560c9c1bd866b190e2fac11b811f0566222a84acc8b059a0d7431082db18430bfc427c29307090fde310915503920fdc17f82d3070a07c464143f78c3232241598327144d0a7e11a86210c320d24610829f059a0d441a58851109e2c941fb8c85046208bc00d81c10102099c641837d05b20cb40868c5c87ef1864428823521aa0fdc647c231045e006c04090ce87ef318c16c82d119b60804678429f98420d2431085eb0bbe186484a834d053e0fdc86a914c87ef08d430c8c8507ee015c647509598420d2411a861910a20cdc86a8c8507ee323e0d88230853f186414f832118590a7e30c90eb15110a762f585df0c320a7c1a48c2106720a7414d829907ee435419b834d191e45440f9914705fa293a647c5eb0bbe18646479147212a0bdc4e34c8f8c42175c2f5861913ce293c18e82c287ef08d430d861d0c32321402b8231045e002400f81bb038202141338273083232046418c87192608f40f28c270d3a01bc38f841b0de60fdc1c58c8f08621712610c3491842455c8ac834d229208348a48209229218842f585df0c320df452781f705e945262f585df190208dc643821322b6188430c9148a2b30d2430c8a8922b2320411b8c87042617ac2ef915b83fa0bd28acc3490c4217ac2ef8619041a0bd464481f1190e0df41b48b24a2af308430c835106962c948aa820d069218841be8c8903e20b3c64151558bd618646409095144e07345e94c2186921864610835106962c948aa862104260e028aac62106fd454e1028380979319045e44c21a1aa0d2419b834d1841454686a86210bd6177c30c914c9843435431085eb0bbe1864610914d85ee4526527912f85260df2610d0d5066e186461090eb8c762a1a610c619064218ec59143378bd6177c30c8a8905ee0c848978b24853f0cd419b829f05360a6418a490da19607c44ce4315a29245348758beb062a4544613823b047232041038c86862b19ac11a86210c3e175c2f58619062a0634162911718422432335c2110416321c11b8c80862b31fc64491530336317407b866b0cde1d943a186c70d360c5486b8373190607ec6435153a28a18842eb85eb0bbe18641b28361070a07ec10382f9058605044455151805e010c08a8050a29b08d46458c0321aa31a48a88c3522963144655811721aa31a48a58c5101ee19ac33787650e86199434d914d21ae00ac66f81f51999454611d8239199a081c6825149a292453e0488caaa1ab065486a514d80aa186c8a58c51018605b40b4800700d5452e02a861b014e05fc0b45149a1d6024463f514786420c9c4e350eba28a065c8a190eb06c1451613c826b050143ae14983f9832e18841fc827921d5450e0cb862104fa0a0413c90e8a2830a6c1a88334a27f32142c28c92a0ef41dc5f55137933e14bc4cc512ba25644da89ec6190b6944ee2258086a273115c2a1513784fa44d61408621070a432a899c0a721e930868999135184205bc613513582ea05c46225133988e31fc0b98c2aa25b055c61f512ba23e09e430c86512247020c2da511b808a066c88d511f84fa0a0288dc2e5021930fe14c8c3ea22b03dc051809f188943fe321897ea1c3186c30c8cf9212e33d2669c7550d31330e08c80f68cc71d543314c3f856642ec19a47418eda1b2a328c36106420d922d5c6990ca21d042d54c3981060d92358c61b0c32016484b8415187210a46aa428187f21ac41404c2d964618ec59249ab865a0c941ae46b1812e024c350c21717dd0a06140899d223d0a06310819b22460a02326cce30af63542140c3f9133a0a043268ce30136023467290e5185919364d5828107f2334c1fa857b1aa20fd42bd83f9222a43940468c388c93186c30c8c83192615ec84b8c90850343840cd90d507f226741fa85850502320c32482371902083c0498bea8c9306dc326428187ea43840cd83f9133a30fc2c290d50c361864896858522361a8432486b10502025c049863f21fd1a863508221036a330a88dc2371987330c107809317ed30fe1fa90e1033626ac1fc857b223630fc89551318c7e44be3218bdca22318ec5684c3f846a435404b8093011a444461f512d977618ec5dc5111a2222fba61fcc391a8630fa87fc61920fa055c4ad90ff17dd44ae0db85850c9b088435086a30c921934358869721ae0b341ae8367050144962ba90ed8ba6)) (q (ReplayFast.packedGroup 6 0x24c6884c6d8026021a61acc2f08a244f2617c4f911cd308e04a8d62955b015c30c82730466007c30d84510831239e0488cb485c744540498089012a0b8c6438c27192a43942dd91128d5331048728d6487df34ec69b8c3509f231b21e2ccfd185e33ec27c90e519f10b8e04a8089012602441e2897b0096186c30c8ca5194630ac65b90e5196a453465f858507de0d24171819b18f232a462f84f9024a054447343ef812202246158095196e439465a83c512f6328c8a68cbf0b0a186c30c8cab0d520cc41c58abd195e0fbc2188aac8d5302440448c2b012a32dc8728cb5078a25ec651914d197e16140498ca51956308c1988cbd033a317c05186a903e2327a354c027036a1aa41114c6f8662186463751358c3618646998d3b212e13e469a50e1a1c213e467e43558c6e0d52889c3c512f64454666c1f9227e326a1fdc58507f5252e30d863709f2252a63cd16b197931be2c2863315a531b68728d3498c3020403a8619036206dc8b743c58106020430c85b50789317614983809847186c30c8c2319550f161e2819b226a4454040861b0c3202440498089012a31fc6558cbd197e32946158cb7049243946518c23996a0cc42c284f915790f166668081078a318c0498089184631921e2cccd0106020430c83c50b6a31ea1e2cccd18c244d463c911518ba186c30c83c518e613e42c29112878b453c04180750c36186484b841918de0e1c1c8857b18da0f5c1e291658dca458e38f869d03cd44d6666819d2269453e04080750c3206c40db823318c533360488ccd22ca453c0488ccd222a31fc8b3911518fe020c040861922c60b4c654837b22da16d465f516f8466328a8b6c5a7050145ae0cf8caa8e971da43a585d2a2d30a3c1175167999a02441ae82cd22c5459688a8c7f05b2458e079804b0eb632ec33787430d3644128a3c61b228e0d2c1a78ac0a2c3186c5238b0b06a22a4a1a9c33106a5457e54f91598c762a7288ad115199a25ec8aa804b0122440c044915919494576615914b188d45660aa81f90122025465b8c2b21ca456465a515b812232f28acc5850b7632fa8abc58522ab02446515151812232fa8a6c083010244f288ad0d5226a012c88a809122063292882c08100ea186486b81e5220a328a88ad115010202440448c2b229609246238ca30232027c86b90ef01ed451e30d8a77069a28ca36dc7430db5450e65187bf193d445688a90d5226b024462f4c238492308a88ac19705b2453a682cd0505b23192888c26b1355443e051833105b2056465d90e9a1fa19e2869c19b05e91c5617287148f7f06ec3df50d1814a446a124c0530c3209241174ccd812232824bdc05712f51efe30c8057048a08c23adc7bf0eb532ee05180f6992f0cc410f4c8f8c822d2263bc46f0a5213fa628c197176709ac1b04a89a19e029c0c949c784ce08ca4bdc61912f51b363b486cc84a7014c12990d092f7070413782328d531aa400089678e3e1952445cbc917b91efe3df8c5f02722fa23dfc12702462fba3adcc771976047c60b471586f60d72380c7690e291a3e3ae875a87ef1da438042d785320ad214ec299066907e60fc82d7053a1a3c1fb86cb9956025c68245d7842e300a1fbd0d50c420fdc44587bf0c4217ac2ef861d05fa0bdc0f690d303e60c8412e896687ef1efc31085eb0bbe18741b3896707ee0bf417b81ed21a6175a1fbc3670c321b2c1fb907c91170e0430c888a92db321c04b8c7e92cf18644b689b3069a25ea486c1b71766435a445c6cb15351efe310861d0c32015c02982610f7d1a3e63f82d7012e321a14ec2d7053a44ac64345d783e6097216bc1f90bae451434781f90bae0b5c149835c8de707ec0a842d7852607e42eb91450bd6177c1b0819b05ae084c17c42d785ae31fa34ac1fd05f1175e34a85eb0bbe175c64586f3051a1b2c109915a8de7175c64586950bd6177c30c89b3069a0d444bd89670642456a365c6190d960d2c1a88b248d971864544834d149d175e10990d50c420dfc2f585df05ee1a5430c85d7149e2c941a886cb18d1175e2f585df05ee1a5430c85d7069a0d2c54445d78bd6177c17b8c690d96082430c8d1b0c42175c2f582c3138e0c3c54346cb9a360b4c0fe8cde8d2b1864147896c8d1f065c149836087f31d5434c90d687ef0d3c51d41f983f21864888907c866f11942e2431583360be214ed1450c42065c87441f98bd6177c14e9145062a07e486a9095032e450c17c836103fa0fe20fcc619066e07e4544829d062a451431085eb0bbe0fdc17c819b109e0d821fbc1fd22690cde11a829d21ce321418a8c89228a07e419b82370476321c6138c7f07ee1a3c38f869d21ae320c16bc1fb05ad1a3e6448c7f18ba048402985eb0bbe19c43479115006e01ac0b6863d035e0d9c048835d17d607ec17c43f7a1ce32140cd836506c20bac1b38c8321ae1a543b286c707ee04ec64b43f78c760c5a19bc235053a439c6428315228a07e4640833703360d941758c8321ae1a7438f86f307ee081c335c2d718fd0fde11a90e7190a01f48a28281190e08e46138053007201bc043841b08a21154649910f19210cde8a285eb0bbe0cdc1b281f705f10cde62e8c890c3617ac2ef8619033e326463f8121066e29cc17c835912190cde29780fb0cde1d0c34d90d70122320c0fa8bea862b0a748a2823521ce) (ReplayFast.packedGroup 6 0x151c34e84a50e3e19c407e40238bd6177c17e83bf0046192416c8c6f18f5008e198861b0c321f4c5198a3b09f20e342c283f3014633ac6b38d3b036e151c25280fd0cde19b43a187550ca61a9c33c8001043e0564011805d046a05b40358c408c9b0fd42dc85eb0bbe0b8c17e807d0c3219346018d3519be34cc63c8c690af616141e58a808c9b177c2dc83f5199a17ac17182fd06621a6c6718c731abe193416c8a388d370fd42dc8ccd0bd6177c17182fd0d351ac630d85df0bd2450a34dc331042a0fea324cc6f19d50fee03e861917ee2fa46a48c1e87eb16e466685eb0bbe0b8c17e807d0c362fe46798cdb18c633fc05182d907ea0efc1fd84530a8e129407e866f0e861a6c1038cc5083306cc0f243fb8c3633f4870863714ed0fd667f8cf5185618cc54243cb85a6084468d42e385c616e41e58ccc87df0a2404343cb842a01f430d861917ee300c6078c1f0662161455e90771a860fbc60543c787f21b62171c07d042a2fe2134c215180501f603e826905c6024404a8d3d1a5101f6134807d03f20f1c4bd83fb11ce34a42dd91550b0a0fd21e3c2690bd6177c1e390d51a523144888837b05f10f1e048807d18fd0f1622b8c22871b32ac63d42699a5201f40fc82e30c3618642dc8269191631e402a816b003a0e342c28d35083211141fd438d84d20f141338cf284d316e41718c5b071a25ec13486ef18da01648ad438d98b601f4171861b0c320e341e38059212e1064648801d02d50f1e1c685b918b601f40fc82e30c360f1c02a90d502d61bbc007801d013a029c13386b10c9216141e58d508c93192467c46b198f633fc67582d921be30ea324c07d22ae07e21e3c07d05c6324463680490d610e362dc8c5b00fa0b8c30d86191096151c252838d07da016420c801f003a0e1c8678c9b190619241e386e50e3e1a744e3807d0dda32121c6cc5b0c360b8c4258547094a0efc2dc85df0bd20e3486a84c6871b01f464d8c83192631b42bd838d0f7e0f1c64086e50366458a425cc5b00fa0b8c30d86191096016420c801d219e02241fd90e5184d212e2ef85b9077e316c03e81f905c617ac2f4884b21aa1bbc17e84cb04ce2aec8a885850c9a35746398637195d212e03e82e31936320c64c8c6d0c6e15ec02b82671096021a377c61b0ddd31b603e8ccc98b707f403e809518ea021403c81f905c6186c30c8c5b1ab2321c0b5801b046645b42c28c95212e31b46aa4c9587f6111c6a84c87992a111c6484c75810a01e403e81f905c6186c30c8449190e113c64a8d5b02d6161400d823319f5316e2ef85b9077e0254042807d05c617a462d8c6d1aca32546728d630af6435431b8c75099632be2578ba498b701f42dc808500f207e4171861b0bd6177c30c8c5b21aa05ac17e801b0466024455d8cbf0b0a32d255dccfd18562aea62dc07d03f2326c89f82490112309a61dcc7b18b630ec6754cab8b0a318a61dc2d9198530ae67f857b19b52aee67f8cdb18c618dc16c8a848ddf01540b5800f010d0fee0488095196d0f1603e82e30c3618646458cf300aa44640b5407d8122024c6528abb012a022404883c505c609ac69e836106ca32dc65a8c2b06f60b34029824900fa32a40438ca3088e112c65883f507f61bbc3aa866d0d32447465082eb195e317a55dc093012232940fe809119560f1469b83311876186c5608619157a17ac2ef8abb0b5233ac10982f522e634b269bc09322420224048913c987730ec2dd8d298126448261dc0950112024c1e28d111a6e30ec19881fd1a6e186c2f585df19ca084c17a8d2922e70b3c519516186da2a4a8a3d14722c145c62be874b0e6545be31b857b176d45ae30d83310c6e2b026acd16b1aca111c6ac516d99f6111c67a516b889611546aa5143898e151a1fdc38d07f54476171826b06ca0b340f290d70366450a4a5c17112951ac602b8267010d105602c84148d53012488e43c585c60f1435480910126022404a8cab194a30ac135836100a632dc1bd84490d61459e13c85b4a29f0bac1b24d3d84d634f288ac61b0c322a9602c84188d6301f404346a9878a0b8c2f585df0c320d24048809301120254652913d066230ac02986a9154a456c3588cb5196232846a185b905fa317c65f8d4985b2161451d4aa58892114c6aa46a98122022404a8c2b00a6024c652913d06620b8c30d8619222a456c2dc914f0d52439420a8ce5085615ec6a48aa4a2b7011c1348086a22b0f142279114a29f18642dc8cb5197e32842c283eea27b328c1248c2a987730ec1248cfaa22b02540448093078a11246438d5b1a2230ec1248c6f19f535261ee83d71a91444e1b68a9a984718646114d3b88a6115c6ac4c878892115c6b24c2f8892151a611c2770b692b2e13985b4878b0f148ad43ef8af62b2a124c26704910f1661783c507de09a469d43ef808e01641718093012a021c22281fd1a210f161e28c2f1846444c88a8093011202541f7826b190d445610d8349051209ea889cc2f05c6024404a8d3d996e31b602c861b0c321114636841898f30fd469e43c5985e0f1463c82671a77024c04a8c87990e43946884c79812a31e21e2cc2f00b20b8c30c8093011202541e282330022021c2228d11049230ea657c0a3024a03da61ac1fd0b89308e2db8c230b6e30d2643c093011230c263cc089078930d661a826d012a))) (q (q (ReplayFast.packedGroup 6 0x14c036406b80a601aa038c05300e104460228110821f011408744a38bea128a24fc5f5093d126e2fa849a894317d425045958c3216522ccc6190b31164630c8590858b17dc16242cb8bee0b2a161c5f705851d0e02a905882cb01540b2416380aa058a0b4c05502d1144630d8510879b01241e643cf80920f3a377c14321a10f261cb83c88dcb011c82946d980fa305a36bc07d18251b2e03e8c0e8d5b01f460346a380fa3002350c07d17e51a7603e8bee8d3701f45f443f380fa2f921e8c2792275023e1f9808f07a21a666ed80911f1119e6050816f02b119d62b680208ce304e47f9466f8b3a18ba336c7470d590f4604783d08caf024c6d7464d82723dc21e8c093012e36f20c5c33d04b9023e0c58f5b1fa63f740db833104461a8c3b386d7042e3fe4167808f06a5062e1e283d10c9906260c5862d0311193604b8f808c9304ec7f945d78b4a09721fdc3fb02e205bc71443fb9caa05cc76743f9811a39521e8c3d1036e0cc411182170d4a1d5434c90d7059e025c7c843f3a002025c7cc43d1812e3d1a1e3c2d919750f1604b8f7a877f007c0ef438d80920f4213fc22307f21a92124c0931ba505ae1e38352811f0da41b58f8880a31d9433a4023804632d40118051012e3432011c0510d96008c028824904d205542f585df21aa0bdc0fc862106fa18740b5897b03ea09741c6808f012e32a464f8ca306d20b4411b8964811f32946818ced05a2023a0b5c02300a209a4107816a8493014410b826882d718841c090d50bd6177c17e815503f2451c1f9838d02d609fc6528ca1193e0b6463091050d3a1c7c32a808d22ba027c124427fa1aa09fc8a583be82d70e3402a861b02d6027405383c51942327c62383f585b206cc01581e5079700044b3869c878b186c02a816b014e43541dfc09719ba31346648d05036643c407b438da1aa317c04b8c6484d301f48818bfc81ef027c08b80f6849300ac000405180460854028408f86d628ac10e896480a305540fc807d181e2fbc2dc8c1f0b0a2fe4124808e804701f4011805104062faa0d3c01f07750146011805100fa080c60140518c4201441c0802312f618641348d0d196a33e41b68331153e2a6c0d383c51abe16a454c437181fe02d213fc09704fd09a601180510c420e04101897b00fa2ff41fa83c504d10146011807d06e2008c03e80510b72008c0fd897b00fa307c6378bf886e307ec601405183f6303a011c051004625b20d8c19d1a8506ae02b906681fb00d4839405180a2008c365405d80fa175a028c023043e017431080230702014403e85eb0bbe03f40ce82fd035632846528bef197e317c16c83bf06d2085c65441ab812e17ac2ef82fd19ba345c6828371077d03f631080230702014403e81b117fa329468b81ab1a290176011821f0c42008c1c0805100ba03f40d88097071a0da4654807d0d410e3665f8ca10bd6177c1c68d4305fa317c16c83bf8c66294a1c6ccbf19420e3465841b18c42008c1c08051077e06c21c6c57b0c662c820d8c07d0c36307c5f7907718360db431b8b0a81fb18841c0807d0c3e186c5fe8cdd194a345c0d58d1504fe0e342a18547094a157c0d883cb1a86319468280a321e203f21e5c5df0bd2342c263857b22ca43e20d8c0570c3206c40d98231049a33221c6cca508920264688427f811630c20d5c61b0bd6177c27c8637071a451c58582fd028a06ac475405d8c42008c1c080510c3a09ec02e83cb04d2010c13f8053010e11242e2427f8c42008c1c083fa84d301f430c8c1f17f22fbc2c28331222501766768c6f1a2d0146011861900a209cc891861900ae09cc1198011010e112c02e4051a29a008c028821fa24e34320d3c61b15262a7c30f8d5d0a56156454a40518046014466e8097194101463108023070209a4225861b0c3a0f2c2a1854707f643cc19881b700a2440c32481a70cae0da413f8ca9043e1a943aa869903ca0d3c4b8820b04b9069e30c836d0c9901460118269079618841c0844b0c36151c2a183fb21e60cc403e8bfd194a010c01786490cae0dac0d581a71a06443c0288c648caf1864326ca9b07e211945464649805e17ac2ef914705fa041c83943fb8c42187c30e8261031e442c884833100fa2ff46528c3102e223fc48d823b06d633241058d0287971884011838107ea0f2c1dfc3bf09f2025c65e43cb87963452028c14500a10fd603e861b17f22ff45f79077066245821e5c4f9077f085c1c6c6210bd6177c17a837d228d09a6011805d80ba344404b8cb680bb026c32b40238c32008c03a808100ba16e48b48ccc80bb017403e826880bb01f402e8215181d017602e8249042a01f45f7808f81162f8202ec5eb0bbe023c17e85b900b9023e2dc8023033a085403e86210c3e307c83b8c1b17de45ac5fc8249031e252c5f0405d842a01f45fc833107f5008e03e82690046186402b826704660044124808f05c6085402e42e3888e021a047c0230c32015c1338233002209242dc821500ba023c0f4c449010d023e03e861b17ee307c605907722de306a02ec07d1826023c5f0402380fa17ac2ef82e305fa16e466683f50c9a008c6018d3519be31e463485850796028c1df861b0c3229cc89a84530a8e129486f80fc804717ac2ef82fd0c361864198802319c631cc6af81b701460b6451f8a3b0c6e16a46ae81e908a6) (ReplayFast.packedGroup 6 0x940e880c304a6088a061c08f004a301c07b82491f32030c1098f9084af15bc33a4249826e084c124422384461bbc1244253826e29ca124cf91027240b2111cbe1147507460e8812b0ecd074655e8ece830b15c42f940f7804a023c12480f71b79056e291862e81ef084c5f78de6818706dc13f405187360e642f9404d86860b0a013c51d0871009601280271ba602447c04027804a301c0478f81004e02647f8808b1cda061467b802f04ae33e460d40279f023d5c76f8207014205bc7da81b3005608447f180c30cca014487b86470cf2056c23a81b303ca079c2b5829b059e0b545498332804b03dc0488f4701ee02240488e5501ee0254048807d180e023c0298025006e009c1358cb31f52061c12b82130ed2066c1e882e31f5a16bc7d14027804a00dc07b8095012201f460381b7011e3e646598fa90662061c12b82230d4a43f43498cd3078e435c78682cf014a3e440a18433006e094c03580e71eea08d4156802703a1009607b8c07011e01341358053012a02440db8ecf1f52028401282130ed2066c1e882e31f5a3e8c2bd86ed19d21a5c11a864b07123e7c172c03b0ea5013607b80950122301c0db8f991d9e3ea419880a1004a088c352866319a6193c1c3804d0dda0f047d1825f888e423a07bc08f1826301c047835301ee0b941fd82110062303c12f466781da148c0c7431988ee126a172c0f706320b946f38c0d0d9600dc029826b0eba368c0cd8dbd013238240c3825707a20b8c7078e010b5f15ec6748235086601aa172c37b05ca0d7218cc037181e061410880370ed202644b6818704ae1d9418c418584aa061488b4319842200dc0c382570086014c60081b71e4a40bc05183190d4a088411a9117030a271a18cd0fd182e03e212bc257146503de07b831907f735f40458dbc863309ac10883fb1876097c0cd82070b5e022c73f8e5f0562030c33286690cce2a04364868b06ce0c640d745af9caa3e443548f7484bf097c045876881ef09ac02982151b1e36f404c8e0901ee379c3ae8da3008a066c1e88c0105c6383c7068e010af61bb434f86df0c6216ba07bcdbd06f61c546d1910101ed0d4e60381b7011e08546f88dbd0662088c35386db0426379c1b582cf06a530ee767808b1c5109fe19882cf04fd30c623684fc98570a8416140c38142030a18cc6410631309e022819b010d308e0ce810c983f16742cb4c1b830e18ba60bc4a92059304e10a8dae81ef437c07b4c0f828241ca0b5c2cf02d517062e0862e9817158c2bb4c07849237340488f7a98070cc40ac4c0184d62fe60cf81e88e6b067c5fc46a98052300a34cc5b1010d092610a808f8492023c34c8ff91f1204ec80a4699811e1aa434c43d1833601141e846a9811e3e247e98fdd036e3d6c1248ff90eba3c7404580991cea404c017907302823b94050816f0d524034600802b0e6a030c11a866500de191c2188389200d1aa67ad8f891dca05bc0508fdd1ff2111c60081b70056030c33286a90c8d300e11d87349803083c7de40c380560ac40614bfd87260ee25fcc279210d2fde22984bd079d2fce2cd859697df04ec705408f812e023a5f5c29906652fa6290849c811f3d1c0478f808493085c124869897cb423432946578b7a18ba124c2170cae0922219c1850c5d061e0c3843300d92f8609c811f1e6d1d5600f83b68caf085c3aa8656957b04e477e4abb81f243ec3324a938daa174a3aac097011d0b9616682e50eaa368a546c5970ade077a047c093011d2a060db90f703ca0b341ad4a73827a3eaa51dcf0d024e3eaa3b3c1331f551cfe290862e87f306fc0ef408f87f2023c08a8dbd078b00bc839408f878a023c6de8767036e08dc11086a519a6079416682171f221d7439f8f0d1d9e066c0a0876c946710d403747658eba1d924e3cd251a4618ba4b6d02b0eba3cd24b3c59f04b925960cd876d814a043212fce7f0eba38d212dc25f0c56096a3b4cf910eba3c323b3c20f1ee91d966398c710c5d1d761698755a1ae43bc65d47118e221d3a3a9c43100dd1d461c783b88e8f167c1304393872a0e4c2f947458d7e1aca39fc23700561cd60da82b10442074434986a485f7043c30782f485e70bcc2f282fa877f002c1df42e380920b8a394c07d20ed1c4e3ae87128e471d7439a46c38eba1b0a371c75d0e5119fe3b4867e8c9f1d5432746938eaa1a4a323c7650c8d1b8637186e08dab1b8c36a46bd8dc61af2357c6e30d5d1a1e37186868e231c8c38847078e461c1a37dc7230df51bae39186ea8d0b1c8c34247398e8e1cfa39bc7470e6d1be63a386f88dd31d1c374472b8e8e1caa32cc76d0cb11cc63b687388e431db439846df8dbe1d1238fc6df0e411b2638f86c88c971d9c32545d38ea6174a3a7c7510ba51d263a785d28cb31d242e940018cb2000232ac6550001194e32980008c9f193c000464b8c960002323c647000119468a286509297015c852491b80ae429a47fc03d2131239e02b909a90970124837441180b21042039c05300e501be029806e858f17dc16342c98bee0b22209c0590825105e02c84168b2718642c941ef808e07ba119c057046508ae02b822a845b015c116422f80ae08ba3dfc05720c908c602b8230893b17d424e450b8c36142a2cbc6190b2d143630d850c8a1f186c28745098c361422086c0450219044e022811280db)) (q (ReplayFast.packedGroup 6 0x20d407b87f9907e18f442a47e1900a18fc42a471d993e0d6c38e47dd8b4609823eac7390da11c763ef835110a90d6e64f871d0faa0d6a3ecc72b0ae51f561a4862d002a01d408687d5065a0dfa3ebc05300ae015471f8f3d02ea3aba3eac7d70fc20d343ea47c58fba0d44428435b8fb61ebc1ad871d00ea01dc1b287c48f9b01643dd80f70f791f1600a8075021a1e7c316814306fd1e6e32087bc86b7334c3ed879b00ea01dc1ad871d0fb6327c00a810d0226016402987c50ffa03dc28a879f02861f346508309196d1f3602a8f6f1ebe0c2466147cb90121f323e2c6010536005403a810d01e60164029805502ae39147b683350d9e1b0c33982dd06121f143ec851b0a3a1f2c3fd87f9016e11b420e84928fb3014c02a8e450ffe3d0c0ba8eb501ba338c3fd471d80ea00540898cb10fb6327c03b8c9b0e3a1e941b28075002a044c65887d919ba1e7e029879f101332a476481731ca11ff632187fc8e3b01d464d87db193e01dc02980550e3a0d6c3e587970faa055c3f0834d0f991f2e3e587d786960d4440447cb8f36055c3cfc05300aa1f3238ec075002a044c64d86db0fb6327c03b879f0ab2149c1b287c90f5e055c38e87ca8f5f18ec3d7471d80a601540ab871d10520d443e6ccab1e851c760ab846d09ce13fc38e86d5228220523cfc075002a044c64d86db0fb6327c3cf87970fae055c3e5479f80ea005408986db021a03cc02980550f3e05141948cdb02ae190441087cd01822a3670c80891b091f2e029805519be3af23cfc15319ca0d241c1837f067633ac3e5879f19d22a323e5c05502ae33b418282cf0f96138c0fd8f5499db014c02a8f411c8605d47594ceb80aa1e9c41087cd02ae03041828eb299cb054c300829b0c821e9c0ab83350d9e1b0c16e830519ca1f3232fc65f0ec533a6182879519cb0cec16582070709338e029805508da138c2488cdf9e9205d47244c9b80ea01dc1b28c9a99bb0d4441b4c9b993601d400a810d028632ca66dc6410f4d326e03a8015021a050c3ed8c9b19a7190c3ea4c9b99361e6e321879a9937326c65b4ccd802a00142fb85f501dd33267b78f9b02e23a22658c05900aa329623f850e951b138c65247db802a01d40868cb1151a3324546801500ea043464f80f300ee014c02a834906b60cfc65f8189016e035466686410fb533363a286410f991d16300829b060a0ad43a282dc999332f4662c33f06fd1f5e3eb84e30fb5330e3fd84e30ffd32fe02980550a3e063a65ec643196f18ec40447c98c761f823e2c7c90faa0c3c3e247c986120c143e44ca580ae01547b48fe50662407a546c01500ea04346588c9f00ee32943158345067e0d0c1ad8a8c9963014c02a814303112a3602c8053000a015c3ef88050f821f441a583011fc239ec10e823b109a2a347e14ca5993e005403a810d022642f402980550312063c05b80d50286149428c8817106a1f7c41287d1194a0c044278804994b11b416b86bb0e0e124c1d68844993f1fd464f879900a60154652818f0a3e32c2652cc9f0f320cfc6524c9f80ea01dc1b28c9e996b18b41c24caf9d0605c47c94c9f995e327c659c293070532c632087f0995f1fd400a8075021a0cb46524cab9d6a05d47224ca982de05c47124ca58c861f92651c1731cad327e3fa87e50fa601d403b835b1937014c1848c9f1936328673d81711f19327e02a8f5f19370d2c1a787f69933041c23b849b098a131c64ac4530a81070e0e181c50be53246037834500d9322e0d98646990f3e540b88f6a990b023404b8d6e8aa315342a88e12990703641654c81a0460f848184c7f88aa0f3a63dc1bb045531e6019907298eb18ec3218b2098e718ec46b4c69808a31a2638c51f078f11dc1e34c6f8aca15da636c6730e7931a602484c898cb00f40764c6380ae09c40434c618b3a164a1b1c26b06c505660ac90e901f1317e0208020844306d411b822098b7065405681129477114c1e7444d889a28ea628c2a106860b12626c19704e20d6a1e0c061084a0f040bd4c478a4a01a40c94c4184d60d9261dc3851802157a60dcfd505a23c5a60bc5630ae9304e3908724981f158c8924c0d8a3e1562603c0d505892fbe28d862e97c3146c24d4abd88fe142a078c0a702c503ae078800701d52a4e381817a950311e424d4a738b3618ba51dc397211d28ce2b986798dc61cf21dec67908450ece1d9800b0779271e01d842b07220ed24b6c6bd0565239e29985588ed31c6437c84228ecf145423c849c8ecb101c07b475d87ee1c9c2b985cd091d1d4e23c84a08e8716dc2c847158c1e132a377c60f05ed1bb623b849e8db711dc24e46c985420b1a354d0bb05ad1a7e307810705ed1a5e22c85568d2719cc36746838a2e101c28446798e621bd233ac60f020e1312338c27106c119a623c85088ccb038c164466381ae1272326c2910701192e3a0867c8c9309c447345af8df21c622b5c2910b8910ce14c833887f70a341be43d18aca162a1e3c0e309390f0637c8682870f18ac316843886a7145c28742e3807601b216ac415154a0e4483f427f8a3e064a129c02f00d909260ca80ad02c5088e2d2844083a3141c3a140f788fe144c29985088187054c086408f82c6059c0598508804b023c01280c301ee374c3388f8081ef3e0410886491fc5030e01280f7018619347a340c381ee) (q (ReplayFast.packedGroup 6 0x340e6c683d31b1533fe0098003077133f63838cfb817e1252406c049008a0f6c799811f1f4d202e40684cd09c2202a406c80d099e20b267cc7a30ae51ed63da8c1699ef01240218e170af638123c0c78119ee20b4277880a99ef136426e880c8f031e243c084d50f0933d623b84c6825336540948db499e736240908d8299db045c6cd4ceb99d604dc08f812b1d4133ae6758ec7024a3a72675c11902623c22623c345188d33a61a1906899cb14643174ce3817e0b5c35d8707193533763fd82d68f1b1e343c083c30f091c4630487112185336e307805099a703b40738ca18a46126a519c00b0026006400f9057093d25b6845908e927b1154847490984ea453a432c3910821141e28390cc8b5712040f3c39f0be506de2bd8585036e16ac0f34855868a063c13f8843814e433240cc7390e31205639886b290131af43b186168fff1ffc4048865017e24f2404c0bb018223423ffc887121202f450447f98026000c3fbc55f08ca0eda381c0610e051fc623b87ef8c1e17ca3f6c47b076d1fa61d587df8aca15ca3eec60f098917262e485cb0ffd1f5e28f855a8fa70c7c62847cd875215ca3e4c3ab0eb91f1e2b18573083e1ef637d872c8f77183c26047b98aca28cc2c3470382fa1c0c24947b78aca15d43dac96d0e5d1e7e1d1849e80bf017c27cc4f90fe9017e3da84fb0f3e017c01287c10f5a1ddc1ad807700ea014c02a881700c21ee43db88348f73211440b807700ea014c00c80050e3a20941dd836510aa0eb41a88e868f6f055c7168e4305a20d9472247b580be1fe23d9c59b0b691eae13e82428f3f1f7c02fc05f0f911dde28e87aa80bf0d6c01287c30c82017c3d387af0c761c743bb851b10851dde31d88430c7601dc029801700aa1eac40c80610f661ed202fc0250f8619043d387770f5e18ec421802506b601dc03a8059002a001402b805500be143c1b285ed06fe18ac19d859701de1e7a02fc63b0f5620dc40c815700ee014c00b805500bd1ed60f787b48f5301640298019000a16743d447b59c8638b41698e3c8f67055c41b405f80c2017c71682d303de38f23d8c63b10851dde31687768f4f0cfc427474f8e9e1e6e383848e8f331c1c3a747938a4a10fa3bbc02500ee01d4149836506f90b6e7638eb302e2388a02fc05900a6006400280551c863d9420e83b51ec100961ad82ff00be00943cc87970f660cb419387930eee148c16d47778f621ddc14d8015000a015c02a87b701da13ac05f82b50d661aec35f870719421e9c2484793864e1ec4196877705360bfc3c987b70f6a13ac40a47938f360b6e38e87bb064e1ec4196877700aa1e4c16d80bb02ae3a6c07a87b90c82199c3de47c38c761f0a3dac05900aa11a4236850f0f751eae2d08cd28f530ee422047a788da1ee432087cc8f3713ec3cd47a58aea1e8e39586b88f3300943da8797867a014c02b82910fb91e5614b80bb05691de614b82b485b70054002832d064e039a012c05f06b6009416d87d289f70cfc65f44f98c761fda16dc60105fe016400a800500ae0cb4193877d0f8e0a5c16d80e70f3202ec15a86b30d761c2c38386410fe213ec3f4871d0fde199c3f684df01ea11bc2598e9f1d4e13e466d46678a361b6a27dc05909d6124464d846d0fda03dc3f74025865a0c9c01282db867e199a012c015065a001419380e700be0bfc1ad805900ae01543bc87970f2a1dcc300829b0fae202410e83310f561ea40e6829f0d661afc16e82db0c8203d40f087a70f46009407b87a509f619642b08bf290131dcc00a800501ce015c4048ec31d3e048c77048098ee6015c4048f07023a3e0a404c117025e3c6a3ebc795046a001400b805503be1ea40e68eab1e76045c7814779802a0cb4002832701ce08d41ad8053002e01543eb880919b633747168e39022e1de40ef878b039a38ea404c32d064e005400280e70fae01dc03a80531011337e76081711c39202619883651011337611c823b02ea3cfc1028f3a99b7014c02a8e19047208ec75882051d55334e02c805308ca10fa3e2c5650ae91e7e3eb821d00ee01d41b287c50f3d1f5e02b87d719a605c40b98ec299a71f5c02980571c3e05bc7264cc380ee01d402c8365004532de029805700aa055c03087db1c8208dc71f4cab8aca08742c44ca987e213f2650c29b19411c7602c80550a2a1c72650c60d01ea0b7474f83311d35327e306874c993711ac269849080bf1fd402f8c9b0f5a055c41a8c9f0a261fe264fc7f500be326c3d68157106a1f7c03b807500b2014c02a850f08f2327c1b2885506a2202264fc015000a03bc19480e899370cfc19683270ccd21462b2821d10530fc42c5482188da139440ac0bf0fff12443fec2b50ff71af4384466780a6005400280550ccd017e0298015000a015402f87ad067e0cb419386678cce06223edc05300ae015471d8f4b04723d3238ec4790a1d017e02f871d02da014c00a800500ae015419683270f22039c3e880bb1c323aac11d8eae8e3b05b40298015000a015c02a832d040a0c9c3c880e70fa202ec70c8eb104723aba02fc32d0f82014c02b87fd0f221f0419e816d00a60054002805700aa08140eb826101ce1f442d280bb102e017c70c435b80ee01d464f87db06b61c741b287fa8ffb0a3412d47fb80a601543d687fb1c8a022c7a147fb802a01d4089805902ae) (ReplayFast.packedGroup 6 0x380c109809b1bb1003e0218049008a368408e80b700f6003c40d80291af61e746d681650306052c3c186db0f091e760218049008a368408e80b7103600a46bd8003104601b43ce87a11056055c3f547a19aa220740ab87e68f3b1e846a8879c9047010c02480451b42047405b814b0f061e1404fc5230db500a60218049008a368404f8d291b5a2aec014481b809201143b3881b099214cc40fc81f09da208a062c82d0abd00a60148173018920b600980030a36350a406c3e7008601240228da11b76045c05b804300920114702814b09b61e3a405c6171ab60fa23fccdb91b7e0f4c6dd478187a636922a8cea3023e3b2a2a5c21d20a9129e38486bd05710fce6c48eeb07b63bb21f3c07f0026000c2a583f307ce129c2a8842d076a146c23345518092010c257c4a91bca0f8c81044a987ba0f546f144a787ce0fcc2a5804900863bbc6f5902710760f5c81143e78a960f9c2938c690026003c00184a70a3a147c28d83b5095e12a4077832b01d112be6d1881b09ce20c2253c3f30a960f9c2938c6900fe01140218467085a129c3c084a98092010c6c98ef907ae3bd2253c54b0c3e18a41f9807f08ce1494290842d07ce149c63480450086003c0018d5f01de0ca425484a70aa212bc6d383d71e5d1546691882c8953202c6d1881a894f01240218da91c090fce2a583e70a4e31a40248013001e000c42083f30aba129c2a884a920923e9c1f0880d0a9e41043c48499076a14946aa44a98092011440583e307ca40fc79884990952206a253c5270aba31a402187f910160f741ec84a707aa206c24c8df88ff31fe41ed80930426405a2a5c3e70a4e34d44178d3d0a96359c2ab87f89acf152c2938c6900860f6425385571ace20b22a5c0490086149c63480451c0638146d0854b0952155c4164d3d8a4e31a402480451a7a36341f28f31095220c42ae84ed105936360248da89a7b0f741ed8093202d20be41783e71a6a35bc2938c6919ee024c0488f8a99ef359426a84db107920be1f3852718d236344178cf7094e359267bc049008a010c69e482f8a4e31a40248045008638146d384af0086011c6e785b719ee20ba6c6cd6f07cd35f688f910c9adf149c2ac4d65905a13b4418478182961e021f9c0491aca35f41f94d658092010c6b28d8c9acf15346df4d3d9b4236ec254854d105934d61f3852718d201240228043042634d46f28d9b1bd605446b38db49a6b149c6348049008a010c69a90271e4612a409381510f0934d62938c69008a010c1ee8f27095e054469e87849083012469a884107ba32161ed90309083409c41cc3e520491fe62938c69008a010c6e08e111b4e153c257882c8aa3149c6348049008a010c6dd8e050aa23684254882c87cf0f9c41c8c8510820f6c1eb83dd0ff235bc823855520891fe6642884107ba0f5c3fc8dcd81223e823fcc7f9107136f60e682b91b5f1e8c2bc4d859ab2351a420c3e71072321402488411b5e0f8c1f28d85207d36be024904907c236148204841990a01244208da981223e9a420cc8507c620e41f388410aaa1fe46d44c998c1e32626d4c04901223e726d1c4db099e208a420c049209a0f8c1f290431082412a642c83907ce01240218c851b46381470183df1b0a37da6d1c0431b4638441e98d851bf5368e02183d907aa37e46c2c55f1adf004c00184991a8714741da4d358092010c6f28deb07b237a2642c83907ce350c6b78da90aaa1ac40248043190a368c6c28d351af60f546bc4c859b52368c02480430b8632146eb83d51bb13216021805b190936a62aa86b1008630546e08d35011635fa6d1c01300060eda69ac0031a69363e2d1862e9b0b01240218c1518120f5460246b180fe01ec02480450d6135be23288389ab3004c00185f50771350e02480431c2a381c1ec83d51c2637f4420c5591077004c001842d09320ed241ccd590f1b20f431d884087cf1e3402480431b1a0f9c1f9cef707ca3be21f3c04300921e346c68c551df6011475283f300060f9c2aa8ef90296049c1f18ef310761e1426787830ece34a441c84311a6b324432b483980923ae441c8ecc9077010c0248d8d008a3a9477c812702963b3400980030cce14cc1da8d2908623ae441cc1891ade389a1f3cd590f1a116402180491b1a01fc41e8467107220ec1f383e309ce136c779881f105a10b436d43e7907a17f430b875f0eae1ba438583e707460eac40f8521094211a423b90c310591e3669a83d70f1a350c6bec3dd19ff0f6c77f478d9a6a0f5c1ee8cff008a010c7548ed10296047c3c64cff8cce33fc77a4d6f82e21dc269acd591ade34d40218d7d07aa362c6c2878909e620f26c2c66719fd35f60218d929adf34d402180451b06361c6b38d929adb185c32c87569acf048c25587849acb364c1ec8d909ac717b42f084c69abf003c00180ed01d233a62fb8ce89abb0cb46914d5b8dd61d826acc6410c7a214a6aac32b01dd354629086da9a9316948484d4380fe119c6a185c301263b8a6a1c5c30862024c762808b1c4134f6793811f1f2534ee2e885cb096134de08f8ea89a6b0114021814a9a5b101c2c84d2980f6003c8664d238c8219144014d1b9a3635bc0b98da89a3705d40b78d6c9a2f07342bc4d158026000c2d083b69a0b34146f24d118ac615ca686c46b2185342e19e8291070934161ed83e12041))))) (q (q (q (ReplayFast.packedGroup 6 0xee27bac3ad0eb92f1e3218af09117222c31d8bc69ee3119420a4f6f82e6108a7b6c96b133603d443a4f6b8aae38727b4c3ab1eb53d9605e888e8ffb1ff424a4937926e18ec49a4f5b81823b146374eb19d621cb27abc2931eab0cb41c24f4d940218ec4ff4f4b852e182c32c4d858ad216a46c24f47852e0aca7a1c7a305713cfe23f87ba9cf7345473d4f3d8aca1e92415c7fd10553ce63f489d69d6b3ad44f54f3588461ef42bb4f2588461ef43ef4f2388b2169c2e24f1d807201ca78dc2930b893c36488863b121d3c1e235849083cf0e740f34f03936a18f44d14eff8ad216a42c34efd80c2108a651c64119453bee31d8a1e9def073403082409a2b190468a4ef38d7a0ada776c3ad0fbd3bae14b82b69dcb2da431e8b769dc72f5431e8bbe9dbf00e4036442188b21082767c7a3056d3b1e74d8dcd8c863732762c72d0e5e1af43838eb39d660ada761c28f04b93ad62d489e49d6717442494eb18e0e1252753c5ff160d346e68d863d0c822e52750c3ad0ae53a7e1cf8570978f18f45e34e9b92ba18fc49446978d2e107a73fcaef0c7e2dda73dc95d0c7a253273aca290c7a28626d4c4451b51395622284129ca30eb484f4e4da07a40ec1e990369c9309e42e24e458a42109c222849b08f611e45524e41851e1712703c33d1c0d38f63718c6e9c732a942228442907b016401080e7107938d61c8849a9c5b0c841794e298e7a389e37187de9c4b158c6c24bbb977618fc31d8b0897772c2c3218bbc83f32eec0ab81f89c47055c2194d559c4618fc6aa4e2395fa190c5ca4d5f8a3a357a616d1311859387670e8e1f8c82190c31d8b129c3b387431f864517953876593863d1621384e7098e198c862aea709ca290c7e27a26edc0810106376a707c19706c1383600e800b01d9382605b82b49c0f0a341324e01890200826fed0bb17d537c62498de78e0e1cb26f1c45104e6376e119801f154937663ac86b507ee0ad42e884909baf030405f886a9a5313946944dd389ae13b45964dcf890617ca33cc5650cf21fa26e6c63b125532066408dea9b7317543174dad88c236a622885c49b4b00f41324da39b4618fc3228bc09b472c6c31e8b0c9b3318fc3218ad49b1f10cc85d829e8cf319e42c54d8d9b1a18fc3228b889b1b2bd431e8afc9b0b0f0c2be4d7b869a2b1a603cc07143618fc4f04d6b8ce6124a6b3c3ab2141359618287789abf11942ad4a27a1d6289a6aecac50c762b0a6adc4e109c62d2a6acc6bd05ad129e25384949aab18ec57d4d4b941e18ec5064d438c762c6a69ec2911a7907060e0826f046534f619e83809a6b029c07744cd89c2138c2668b3c9a53138426688bc9a47250c31d89409a372e1c31d8b889a2b18ec4a74cf79432328e31d8a1a98d318ec4474c078c8a2d425f3c4e109c627da2a7ccad0a9e352a5a8c9e9157718ec4f548558a3e2152061c19d0185252e1d487c68fe317d43f8415981460562484c343180d1ea628e87a89153066c484485f8c3605a400e861902ce020c5528197004502ce0cc80b28fa703543e941d1833207420c3c037030d1efe13787be909700e40ef4841882a104c23c883d8722128241dc3b7093520c622b882f84e6021a416c1cd048120ae05f8c9a904f17c417c482388ae207e0cf8542903b00f4077481b86260c3c43c480d8fa221143d6881701820eb462947eb818221f4273888c8fcf218442f84e710d112a62548ca31e911e8628d849c8f3b18242ff860517b51e363c689d7062222a23c6c30f062621f23c4cb5107522dca283cb8f075a2dc2059c0b30a0d03ee87780fa8f0b00c4052814101d11e0e23c850a8eeb06640784771871e212a34dc89f111e0c1447e43e78382252a0c1c59d0ada10142c8407f8a3e0d146c7407b80160e442d582a119a5004e01d806a801f011403d800f07ce060c00983dd00861a6c1ed8f3907ae3cbc03f80891c6d004e02280430d3602dc6d383d907aa36946cf8d1500fe084c6b58d99002620b42ac80450086369c5f3869b016e41e40a58d95041a04bc0ba8d970ee208f41a287748027004c67b46b18a4a064a255c52109410316236848e80ff35643ce407b80fe003c03d83db07ba0f5c25580c5208912ae03d800f07ae0f746e6800f00f60f741eb8d8500fa1e7404880891cad12a60ba816f1c9101fe03f883d00f60f9c08c81831aba1e3a03fc6410f1901ee00783e7016e010c25483d907aa12ac3588df90f0a3594009c07f00f601240228013000613243c183b50ece150a3c2c4a907ce04743c28043016e01140a5878e8f0b003c25483e7023a12ac05b84e70f0a199c31d88268f0b02dc022804302961e12358c3e709521ac400747839aa2207c27084e710791ac608e84ab016e0124022804302961e1426486b10f1214cc3c18d590f3a34a43d047898f1213b43c747a1816e010c68d81890ee11e0e3c280b70dda1e0c273878e8953010c6e081830086025c1098dde830721040218183001e1e842548dea8f43010c0c186a317fe1e746bb808b1b691e7668a807f000610c42338c91105a18ba0c1c09101263e142e1884082cb077c10c400f809205947c7800f04263e1a007c093001d0596048800e8053145c21f400f8092010c1f38de5101a381400784890092010c2468df70052010c0248d7b011636ea014c01300060ed402480430862) (ReplayFast.packedGroup 6 0x467483451c1871e25b283cca9f043a2c9226bc4d720f146fe17c91bd816217ca512c9d3043a28928ddcbdd043a2b526e7c60f1b9d46e62cb85b3045546de0668020a36b260c2718980a3670a8c1528020a1ef0a9c87b51b1930a268c2708994a1ef0aa401050cb8892119a45fd0cb004513c645f88bb09e22cba45fc4eb09c622fa834ca9d06a2294275ac2f91d6a0bd25cbc52d172d1396272906921ee2e1a75ac27103360d824f3ceb513cd46be56885a9159946b607f82f2a347038c16551a18c1e120c15485f2a18711bc29790c29713468c8d08b88a35718bc28f8e1ca353183c864479380d21e4a8d3c10705e5469606a82caa28f17c417a49b7a34a26dc8a38a28a34b22e4593831113d526de18789b694630d341a78a3095eb2bd45354a07940e2b8457d84e11621281e50384e709c62b728d1cb57172a13845e551a189ce138c5a44d29a03e3fec1b68f9291cb0da41b58f8a91b70d2c45348d991b2239429788da965b34a4596519f91d614a44714a43951e0d44521519d869e0d3451e471582161c52054c0a9015617ca8cdc59f0c3218ba111c5250445466628c8508946b0a6414b8a34a32f14ec08584caa32b17f45d251938b3e0d1430c91918a3e18ba8c5c59f0c32147c84844d3a316134c27484cf11c5462e5bf88d709ba2cda269cb3f09a6230a84ccae309b62c1a796d18b1e5a13a42698b3c96f711942af4b3ba1320c144dd486d9676139c275886c96772604279886e96672ccc27384d116752cce59984db16f5463e56c84db15e5463647e84e916ad462e5be88d509ba2cd2796c8c1099e23826d7cdaf05653cae4e5830b111d367e7968d9f07b63caa8c4c4c7184613028c3d16b12fd46162b287cc936f27ac189888e90ef21dc189830b136d45f610d917ca307118c2a35109a212416a8c0c603174545fe31f8a28a2fb0fb42c5517b935a07345105179871e0f328bad06522e945de2b28586a2eb21dc4f483071391203e007880ea2e71d6430b516f864e0dfa8b6c327109d45ae14b910ea2d344f4161500d875a40328b2c97d0c7e26d28b0cb5722bb18fc57051578a3e157a806c3ab1651270e236846f16f9117e22f80869033206482d4887a01a270c18588868f331e641595155839a3b3c6375153a15e0e128a8c587103214028a7c3af094145362e884fea2970c848975147964e0c3447e514396120c0453a513f98de0fc4392870f0a0144f60ea81db0041154e2a98cd4a26b183c19290c8a26316842214de79bce0312714ce292225449e0e6899892130cac484512587da0f42891c7fb092544268848c6ea24343a43594fdd88d23f723ccc7a318dd198633087248d631e64249406580ca1ac288fc297060602fc15a511d82aa063288cc52306312366295852d11b1444e2b28588a223073468b82410d5e1cba887c1cd0f6d442e2498de70fbd208614b83031041107e1f8841e8e3f07347a340018e3e0002884c70f0e490e36028838ca20b0eb406291039bce15e2880cbad0c7640b22a1c4c5098e114c2a150df8012006c86f50f9806e03b2872c60921c311ac3a74b2da1c22cb426c88ba9673439459c84d3117d43de2778b34a1e7020c23350f181620442877c4810be543ae1f683a3087143a638784fea1cb133c27488daa1c3135427788caa1bf03b40c650d78ce60312415c0bf105543562278412a1a30e9c850422d837608b285dc3230d3d42ce20f90a78df21c1233dc67b0ca54296236905aa1372dac1d38b48a1330c3c52144e589ca41a24f0c4e309ce13ac45f49c193c20c244e04be7a12e1302272c4e509d22d1a5c4cb8909da2cda57aca7909c22962503d09915e927ce4f989f71432138450649f393e62f9c27689ee93e727cc2738a06a13313b456c4a6794ce139c52b478d8f1a27dc460830d15c141a6476887b9182138446a4877a0ca21dc43d83091119418e5838ae321862c82829c44f0a8926ee50689db061226ea6e9d05320c5133683484cd1ba64262834d0a520d2426a852cb79170e136c597506989a2139c59c5067918618ec4605065a0ca41a4833509b968e133c5cd509996fa135459a50878bf618042fe8a84917b454c1bf44d789e2135c27688bca0f341e426f84f3167141e645f84db11b541de02a8053032141be30085ff148941a61878301061a2272833ca51060622da832c30506220c3c4494e399c721102831ca7906022c42116c267045941661c884128d370c4434d505581ae064a704c4690ba238242505053860a0c3c524504d88aa0e32825c391082d410e0d28176a07b1e8c60b503185120862540c515150140be2e782b6a05b2eac31e8bbca04307348005017806e01aa809c52f0a562e6a806c3050622226a803c29706060aca800c6b70dc60adc7e985769ff30a5c05d8303216605ea7f9c63b12213fc683186169fcb145423c849b0ece3f8e1c8803f076d3f86578806112fd3f761d1849a9fab0c044b44f439e8631ba7e9c3a3016e12827e1c0b70ecd1c8e39e87230afd3ef628a84791f6b010401e84a095f3190c57c456b8b4615aa7d6c28f04c93ea6235879b87561fa43cd872c9eb70eb47ad4fa388da3e7e2358b969f330c344394b0d8c82190c5864bc18c822f027cac0bf09213e465ab8f898c7a2d1a73acca31ce93e163eb8ec69f032f5431f8b189ee311147b84f7b8082)) (q (ReplayFast.packedGroup 6 0x235405d89408093250405f890e808b17542ed80450092131a94cc63f1751232e31e8bda90c717d42fb888310c60304465519f8bea17dc57989dd0182248a46cc8d9233e23ba8a8c3f122a14a5e14c821d0671056e2fa834502b54a562fa82f505f2066c8df87f1021d4a4e1a992918eea1422947c34906651d560048754a51b00dc0394a47948e0082945c47f23892a664bc8b1d043a2a62944c477250f183c08384c6a50b17d430d85150c5d48f6291923c805f00bc0375283807201ba940d1c70722008a33ac4770ce919862368565075a15cc1f88660a4ff199c28d8f41807e126a721c35105360cca42ec85d1c8605cc7a0527d885200dc037527b8a461282615c31d1855009e232802690bb05d4721485990ba21a41848858a45317dc16286210be5451e31d88b89e8b178c8a34aa396422a641a88a4c9543087455083f1154531f613982329853111c1e74c25985231f40ba8c24985305cc0b78c289d6f3adc0b9816f1ca53ade72381751e8938ae7158ebd02e23b42727ceb702e23b2a721ce4f02de390a6cdc8450f8207343e8413ba45204ec09181211bd504ee9148d9b0276369a914c139026e047c7934d979b2e04e49144d979b92048c6cb52798036039a93bc019076d16f62de855ea4eb18ec47947af8f5e1eb207cc0a301f149ce19f818ea4e3070c1154865889e2192937c6670a36067424e847d021d49b628d8558a4d70e541db52698386246a933c85f0cd502c6333851b02a615640a5849d064606740588112a0b3111482c526580c221ca931c16324bb001c92e526185360cd292fc19902c533ce0968ceb19e50b9e17582e70705497600e83b6a4b7146c5bd51dd815a4772849c0312125496601880ec929f253c58988b9034a24aa4a7d259129e068c4775259835a06a443550d5872243521fdc33d07f5495e1e282188317168c0c55255880e0d4a929c14324a3029408850dd8a6a437428449b9a4a2290418789b8a4a30c2418289d8a49f03043bc524d820e0542415c297060a20aa920d2411315069e02081a703bd492e19f8f56a49301040ef5247a366008406482c4a48b02dc3d0524381c63142920c63b13190e7e2f6850b0a1e0e7c86a523f889e104291ed057093548ee10d8beaa47336a42d88590a46f16c42c952358c5a1272919c3590705422619d9088a463120c263522f86460e0a844c31b1855378e2b2872b0e72378c2ba4be7a1122f9a916c0411a6d1c6e38d84fea4572a0c58f83011441194e1c5802d0ca52fe60218bf884df015c1378086838b08bc11581c50b210046222842900da002c2084003808e010c0018011052605923c1c5150f0548a608f8f14a44f0b6480f522582aa0a7263bc15718ed488e29190a8a34b0cfc0b1516d8532196209fc095013204fa6f1d1130392086c12e441980da09921e5c1b307961062111c069044536d61a191a48fd70cec8b646638a46198a2c7c58f1bc50e762898db480f70e7403d443d817a1faa21dc43d0c5210ea142c285010d488628d855ea43f02ec16b521d806241ca90dc34103ae0b0a90cc0c105ad485e1a0862e876b00fc1da5215a18e42c416b4a4f8c86293a909c107029d48461328263050a08ca907cffb011a3a0a906c05300b21102905c05500b2143a904c44d04be10e28fec109098e46ec2624dcf82120be2523d0f71b9d277e8fe8a53060a27aa4dfc9bf148e277a903c0ff05f148160f68e0e948f0c1452349bf861e0c244df52038bc6179405a5201936e18ec3c88805061a1f428ffca8b164e0c045144a5594aa384a472c8e520060dcc7cd51758c7626da832c21d17d5295631d8643060a294a4e0cdd31381281e4f98a070602295243bd17520ca21da8fec309061e272a59dcb3b137547ee70782f2a3f32c842b48b249e5b17bc2f082f689a73cb431d84d2a30317ec8c051f789ce134459f51f5867e09fa8f9c46d09253f6631f8fd91aa922461a6889095eb067c1b04105820a054252aca5515e947c623c847d21992e5e8098b971755403e8078b26a1df183c87751958f3a4652143c26304ca0a1c11951ef81ae15640c480b309393f6657084cf160903361a18193031e03347ec51ed8b66164a11fc21d047d463e8c784d109ce2b6a6dac5331579362631d8643117133b66758db519da3622895d12b221947ae52b8022a3d3035c3b351e787862ea27ecc05500413ec67ec8fb1047a39a269bc0591a6d3ee67dc8fdf1cee08ec7e04fb99f7208dc11e8e6e9f73398c11c8fb8a3cb44348958022a3c711242a2426784ce08ba3f7c47f0fdd2a263178a89031d4786133822aa3bf087419951dd832a043a8edc1bb046147660ca80ad0219475e0cb90cc9a6f0e4401046df872236a420846dda3ae3b4469b8d928b5b16b436f86dca3af47546d3812b1e1d475608b81191b81474e6fd809320154746148825d0702473e1388232a39b18ec5c451cb944a25828e4c01f0036186c86690f50106471e88a8022a38b0e742084a6785f20bd40cd810e94ab299c2768a54a3031e748c051c388ca01ba829d0530a1d46ee229908ea33346ec4da500f95aa0d2c545500985421fba17dc2fb05e537766ee900907ae403a7cfc519090e057c7cf908ba1aa143a7cfc5192332142c209815f2115270e4e18f9f170146760ae850a94af36a420a4a5594aa295c2718a58a0d3) (q (ReplayFast.packedGroup 6 0x4a6448889e824f049c6e08f93024a3c3a093c129024e04f47844139a0d2403a099c127026604e474e4f139e063b5631d8e338c822692717ce2f047608dc7194e2f9c5e08e478947b38f660e5c49e49e995f624a406089e89d83375c46b4eab82161f72736c519233934a64728d2890ff231c43f830f11551ece13b84550f6609dc22a85b50b2e0e6c8474e4ba11a194a430c8611ac124fe01b80ee908f211c131490b80764a8a449c3910771219e433893f017e242a282c1990a0a059a448c8911125375e6eb8f65122133ce5368ab506962bf255ccab914e20d2c5834ced82ae42da675d13d058d046e6758ced19e6361c08d8d949c7f148c83b4e2b88d613442484dd188da02f424847f3843a0164029805700aa01847368e3f07e2055c3f944a9895238aa3d8c6410f61211e00280171ba1033631d8846801b1c74006805300320054002801701d203b428c80cc8e8f014c02b87469ba30a3c0ef4dc58a2e14326e1c5ed0b2d35d611d82391da935ce2d2906c9ae30184212405f867a017a6a2cf8d023e3c8266fccdf1d55343e7258f3b02e63b02663c05300ae24e649c8cc71ae208dc6ba4cc7847208ec6e24a49804a292264ec5130a1d2bce02c805717e529261fd805e804b0c8401249c78e820a7249ccd731b8608f46e842ab803e00741554881803a12141a9925f0a11218e06b8c468aa70ffc29a85088a9f01b413140c38682075c12e4039998e00e204cc63b174100e631380b705fe0e1449c80c3061e011404c82b1060a153c8cf85f515e62c0456d83ab19ae351c3138625032600e42fa85f707660ee4623801f1095153e31382ff070a220443186411491030e49c82b101320bfc05b86250c4e17d431185f71a1e331c1c28b0516322bec44080c1162224a40c98ae10756218c2a98039018635144e383b9003e212c3c983b28187189c3128193007217d41c28afb16322b841d585f708b62bbc623884b041e006c00f814901860ee42a745538aa63272663c099198e0bfc05b90c8998f331c49c4d0f9272331c68780b705fe0264864c20702a5343e022929a99ab17d468387511a1124e644085f71ce92206312855e90c717542ee90c9020e080c0a4412d8c7627e204cc045013204b465c409981320bfc3138863070a24e2431c86311020262663c2b1008a335a04cc5f71a1e22341588cc70132082466a40999a1e17dc44682b1198e02641048c9c998f189c2fb8d0f111a0bfc0228385198e4a6e65c83731a25343e09680451971331e2fa88b7017e2bea653c8b718e718fc47e4c5d83c2086249cc5f722e924b612484c4912f1e5c02f48818c7617dc447487b8c762c1a431c0450562082466b486187b6355a21ec43d1735215e04a80931a1d1f9e66a85c3198d123631d8b8c887b19145824289884a1ef42bc41358b9e0aca022c135008a123414480bf087a18ec09a8045091a0a2405f843d09ce230a21ec5f510f6238431288ed087a157c2fa8465076616dc6a6443d91fa10f43c7c63f116d10f62d38c250f1e18942ec86230ab2317429d8c6311ea164c2d488f885134a842fb84e709d621f209ac0450bea04d446b85f50c76235209ac135008a02dc097813305120f145f642898c4a189c0c94135808a17d4144843d026a04bc431929b09e61f9c05d892c8fcf17dc65383211c2510f602285f50bee1f9c42b843d1101215e02287e70bea0304639929a8fcf17d42fb886110d2215c31d8dd6851301142fa828910c6225c06087e6917743b42b9489790c617dc21e885690c717dc27580bf017a243a144c0450bea17dc44b828910c6220244bc5f510c2218e09a812f0266329c10b8bec8513011494d85f50bee1ffc05d8897060a0a5c1448217041a084c2fa88bb09da233c469856310c621b4437c1cd0f69218e2fa88bb0c4e188c132805b10c60ecc46283a90f9a301439683e50df61092431c62516f50a2602285f50176225c94d8305051217dc3ff86270c46218c5ff820f042a332c0e6886f078a0992431c5f511760f741f184ed1a3e3474467838f184a423a144c5f50bee218c14484eb127202ec50152ad816e054a954c3e307ca3512953c43107653f6621882e29677158c7a542898bee4ab2022c6271eae4aa43128fd9008a4a9c61292af010e0a242ac49bb967626ec535830115f54abe31291ed8a761562612c6250a72118c2ab4289a5520a2431285b70abd2fde2ec862323d90a2605b86250c4e4aa414486230b8a3f6429d8533255643640c6846517ee0bfc0a98253184a3b1a5fbc2890c4617147ec92a90a6602dc31286270a764aac86c818d097a17d423283b317ee4abc31d85f50bee2cd44fb92b5818224ba8c1c5592306157a8fbc643231d3f668fb863b0bea3f628fbc5f5175247dc5bf52b384ea0d82958c19f0ab12fde5fb92a90bea4ac49578b37091a347410b8213180a024c68352b18c4a17d45bd83b2a55f4abc69f8d1d07ba085c60252af87aa0f8c68f821718114ab650885f516fa03044a252ab8296085c0a652a99c3a189c7ab52a78baa176c00c8079211e131c083835a9ab717dc2fa89f3236207345dfcb8b1ab62efa909c4e7254d2d16192921296632d146ad8b30a54f13b45c252a5806a1d42951c5f50ea14a862fb888d09d227da94fc8ed0c7a23f262ec62718b94a7644681cd11e14a6e2fa85f7141a) (ReplayFast.packedGroup 6 0x22c0448dc090b7395c0488d7e865f0d141a0885b21b2199c98480e7014e0cbc07e8db101223d22197c85b068a0d04983833d261218b42af90752612157c7ec866721b2039c0528cf50c1e21dc1978cae90b74c1c97e8345068203ac97f853b02ce216c2548ed104aa4c2a42dc341068a216c43c815702ce03ac25482551eb921e648388cd0182221242dc9cf10b621e27aecf49012e3d721fac16f01423c3c7cd8fab1eee3e847be838b07e94c2e04b8ee6939f02ec05e89cea61311dc5f0514d82ee1a0433e86b70e1e453415a5307868a0cf476353059036274a981c6430091337666e90b8a6030d2435452ff8c5a1562024d2ff009202f405d8a0ca5ff235443480c111194bf697e8345073a092429980f7089a132297ec33d1c392476366833891470d341a58918898711fc261485b9146247405f885a9147030405d88a28987130c28452fb8a66357a55ec1fd0382096a4dcc9b913fe2bbc1808a62898711fc55e824909851fee24a87fb25b9236e3fd82b6913f227c46d52f993ea143a97bc6010bf629c293fc63d1751196e237852f0cb548e65cb8bbc9103032c06d80208aff180c2bf44038806220286ec51321b948462cd92389f3f006c7cf51ef8a3e239a2f3c5d90bcd352628e8d4883bb0d040ee514f8a42453a2a9c5130aa5424e0a09092804f1684013418b8522062a137c04704dd47561919232a3a3168c70346698a2a19a286cc47724fd06560ca90d89a6734cc30d80230c32425a8dfc51b094501ee307807aa373168c8e8480d8bee20328cbc2a9237d465619e9210a287166c8dc50bf8b460a1a7cfc0071f3d412628f91ee823b04748ea50098bee40223f7c61b0fdd41062fd9194a07f183c8cb4dad8b4236b23b8c3c90ee210fa417c5910b2e115441749bf937e450c50a5025807a42fa701c51d0abd37e601d839108560eda6fbc19718c5209e2f1882689e337dc27883dd07b20f546fc4df7a04a37dc1f183df1c0537de81f83e51bed409682490409a0b341481245e78bc217bc2f392c2a5eb158c26892eea5e7037436d41818b46056a014c5250a1e060401452f18692327a977d2e1213d4bb63368242a5d70a6c64f52e9a5c2359a61dc51f067e30ec66252e781ae054a88ec0b722394b961d98ef4a5c7168c8484bef8bea2fba970c7d90e09467e2b1857c8e070eb423580bd0e0541268cf9048a3ff030424a4e31818205da6a2c5750f464b725bccbbd02ae25724efc9df23fd2ce66a28de0863f0c7c92380d9218115fe2b485a90afd2cbe57e80c112552cb65bf84eb11c5233e5968b39165e233c26e8b789c5f148424d49ed93da38bc7184e9d8a6603dc74e855ca5bf131c0529188a5bb0a6415b41ef84ea07ba325c15703460d2c863864b24c1161e1f888190b0d4b6e0178148a5b30d444b752d785361d2a96ac1cd0e4e1ad4817d02f0ae94b4e0e687270d6a04d609a8574a5a30b242f69254a59f42bc71052cd84ae2fca949c32307093c662b186090ba536be14c8dae9e2311e42039293094128162278a04954b364c0488ed093eb058c0b481990a1127b602d8e2f1e2208f478c48d38012006c074488993ea27b41d689ee90cf219c46980bd01822222469c8d30176282a253c0c1094d110e2218517154a10ea33dc1b50cf6300a222c445082140660c780370319404680884bd203138b61d6910a9c0302ac70041fb83f638b2965c32503da0d5c8d352c98a72157422384c899d70cac28d80dd093a17c423d847d19d516262c487d506654b1e19e85a325094a469488ca4a58b00dc03652c380a20f32960c64116d5374e5188a44938327046e952bf972e2f2a6e9cdd3143139b629b8e6c9a5b16746964d498baa177c6a44183803e08ac1188273030536d61958db4976f2edc30b505f8b42417a95ec5a303b23eb2539c61914e51a662d98698a5770ec425552b985420c7c06c82c6a56f0a8418f869ea5430d140c651ed8c5a47b294dc2a1063e46a25dbc5fb0bfa2eda935c34103ae30aa502c391154924ee00e800b01cd241e483893b01762812483c0bd017e241a92fc62d06fd48ee0cc90cca42f178c2f882f6a37b08747d847239dfe15a43914e179c2a385c31b8df4a33f13c41f08e048277166c9358590824f04ec093519d8532073494b821d105a05cc15b51458182337424a513b8bee485a864d14506c141de3a0923a8ccb0d0c332506d843a390a82cc4d11ca141160aa8432a027012c1f5500f833e1512164c407183d07760ee80e505913d960109057075e49ea450c06b08811e4e2d28792827b17bc2f082f4825304a409e834f06a22282710c33f070110a6214806f0016395270dc38f1279079616c81e484db09b489d4d699eca35a470d8215012e38827b2c0911c353cee28d84a08227066c08941fb83f60e0a057c0af23793c8631d901298bf0e4c62f4f09833a043a74ec42720b11aa6354829c9c231cd42ab4d7b81ae03c24f0c49d0cc603c2278c4f11bf60f6c82244f187a60f5c70844e589ca13c44f084f309da233a567c2c3218200f4074487f90fe2b3c188830d15dd2b3e4ec831313fd030e2d1828f01852a8e68d8a4b9cea030473d42db90ba0b6a51ccd7b163128de5518acf06962a1246dca7f16360d2c564489f913e292c1a88a96913f0d3c1a68a3691232a8c1a7834d147104f609488db1171)))) (q (q (ReplayFast.packedGroup 6 0x19de060846b075a1ac22c3c46f02ae161a338c3950ac643b22a4c86520e2155a1cac5630f990e261a2833d1d350d7e26a846f0a521c42197c3c30c1218ac392872d0e421bac8cf8f23209d07fe2b781c683e70eac970849480230cf40088e1c83a3202416b41b788ee1b6c9448881071e126a0d7c6cf0756435a0a2d0f7004215bc3f840a3800a49da008c34506820cf405180110c8605120b5c4510821051605b86671c2618fc5ca80c112b9004600880a3065e0d2c14d92fd068a0d040b5917f06020ad43598741028a49820b5c6430145004605180110c7e190c54541238c7e190c42940478a763aaa008c047072a18b40088341068a041c08483890cce0cf42ac832f01464bf40ff8341068a041c08483890cce152204ec1231b05011e023832f25fa0d1419e8bbb02ae3b1a023c60f068a0d0419e835f19ea132429d809d0c1e0d7c26385f1067a132429d816b008e0bf41b082790ce24bf429c867708ca06bc1a281d119ea0d0407581f31d7e3ab475c8eaf036e3aea0f9c35f0c1e33d42a4416b8c1e131c90b816b06c1011e1af84c90a7614e430784c70cee0a3c13781ed008e07a40f9867b80a6096a33bc5f1067a18ac32982fd0402485a329c36104d639221afc62d0abe4bf41a2860f06be14ec0b38341067a119483a930904be002c1988c91013a41cc2a48a8c86bf18b42ab84c50902097a14ac62d088e0d7a04ec32501390a0e4a184e71261027614a82a9013907fe29389b703fe21ac4a184eb12b907fe0ff88eb11ae0a0c44741ff834607fc2758bbd04a228a20ffca0f03fe2e0a323cdd71d82250c05d8a0e8a93028c1a2834126050fd600a80e6872b18fc051438981d643640734331803a002c077432f9b32028a0b5c60f02d50a56083814d249a00c4077409d813a1a7a0dac81b260a0c3445240a3868a0d0419e86270c4206d486c866726120e2414a83310fc61f9419780a286630e2431086270c5a0cf41a0834525fa06d419882950c2a0042198d3090746199c86c892916122014593880302ae0cbc2ac8a5120d2149c8a082470d9e1734371857316310a56310833d036a0cc41c482950c4e18b41a0834525fa199c05b930921b218ac15a86b30e82457c1fa8929161220141ca43f5856a1acc3a0870f0c7624ac5858157086615642af821b0a4e41c428084ff0b2e1734592858522a211945784295852a0a5c14c87f114550e56593880302ae0a74834832fa3421fc4073832f21ed0e261c481b4871746ec6b14389a612436431683950fed0cc61a0833d16a10cbe1c79288836b06d497f425182ae48648588e30836b004419e81b515fa2c9c2738ae2836b0cf497e8bbb067a06d42368d54836b0cf46aa8251036a149c1a28341067a3b1c31d815713d2119427f8ae115de1c5c1d38d6a8507055c236912105ad09660ab846d048d094619e9158848f1c6c93041ff82ae45320dac62d0abd06be83d91c5098d05ae263921704ea209a008c62d0022157a0acc0410ea1051631f8b788203294c31d8a5081f324141878916814728ac4e68305153900461478010813b4acc8d44011a5fa0d148f681671eba18b400885588087074c0ec802080232214197853b0a72010c05180f900223a0c04e80971ced027619e82471cde2ecc744836b066205ac3f289ce80230cbc4428043014603e429392fd068a0d0419e8011049e096412a8fd9013a24fc0a6810706ba025c773901120063f7c7e0900b014200ac0b783890cf5027608a84a5013a040404b815881f3045497e84a5068a0d0411a8e570022093c12c8fd91f563e0c7bb8fa1036a00b41c58145035e24fc849809d1e1e2f9407c41af9f263b4405090e30c8e1a420a2c15102a6040449f40a38086028c0a28091014505667ef8fc1202a402c78f81b51c9603e20a2ce5704aa024c7c540a380860cbc08a84a50146056484680f904a1028e19780430146028408a92fd094a0cf4346868b0d1243f433b80f9035e05bc0ff8107028a0d746bf8df5049e300c6ea41ff868a369c71b801104b23f6479b8f151e5e0e2c0158c8b03fe3c5a0acc32f0086028c0ac8251835e025c14181451c6e095478f41af9b82051478741598d4e028405b80430a760cbc08a854925fa12941a2833d01e6052c12888cd0022096412a8fd9064a07fc1ae83f502b206bc7d58f770ca63e820d7c1af012e228c80148cd867a08d472b80971cee091c7378c9717663a22128c8cd1cae025c73b824704a239bc0da8e62919b02dc079814b049e096412a81ff119a3ddc04b8fc0919b06d40d98fce8147045497e84a5119a03e484680a3120e051c6bf824f04b237540da8dc8920f35a412782591dc206d476c40a3920e23340518caf028e025c7684caf868a35fc00882591fb2382c6e486531bf5241e14181471ad2095477342839afe09546ef40438a7214ec442832f0086022c14148cd919a050c0a38da6919b3aa40a28d9290f312a4763428390f208444834043868a0d04466814d02a2010c01880ef002a021c19e8345050632bc483c08d1f1523361a08345067a041c1ae890713be32bc4668f9a995f05c4763490781163e4a442c32f068a0d0419e93090cce22140a38fd9120e3a0c83a928906ba277c4668e88939f456c7334907a61241d4333814725120d740458f9b1f26277c466c63b20d122167ec885b10f3) (ReplayFast.packedGroup 6 0x27e45a1898702ae11bc890871e8a0724c455482dd0692140c3338ae1016e05dc34086b71aca1c02281cb4d167e140c8418b428a0724c42818aa88e0339444fc45038c02055c237917305361b3438092d70672140c2b0856504360fb45f98b5485bb24c455482dd0cce2b8405b92610da61a140bbc177011605ea16ecaa912622cfc93690830a4e2d0c0ab846f048d03ce6478b3712622d343008c4109d613444618b3f1dc20ecc59583ad01e60d2471b8d3d13f2261c0608dbc81e72b8414d92610d9e1adc361924f05ba27e4079833b1c6e0ca49648f2f032e3d82620c931166e31041a48293204a230c05e8e5113f2493c76c91450d762d0c1d6870716564bec64d8b3e9ca30cec8b74c41966e24c43008c4122e52026299880898831ad436683f7249e49844fc815715c217dc19d8b43167e186c728905f16552b860aa8157073a2d0a3a2d0af0e8a18ec52d830b2496230a4e3c33f0a3e203c6628d0b1882067c0cb8d5f105749cc80c806e8e8b1d143adc63b191d1d16857882b20ea18ec0598aa9169a271c1a4829b067e147c2fa8a7316aa230c19389f90e8a2cfc3339309016e033c60683a301fa308c8aa875b0302261a3a2c29b01ea327c3a286c1016e2b8232fc65f0c2d20ae85790750c762aa459b924b118620ac1a489c785263882415c29b09d60c9c4fc882b1db202fc59f8b43056a0e743598155138d435e2078590a17309fc03f905f250542be31d90ae9d87168c1a28ec2a15f190c571508d868a01a4292818ea107145423c926d0d16157c2878fe5080e39123b2c7651d3941fe14692571c0d41d631d8a5aa0d718ec5a64c3b89f630ec60641958a3e06340ca814c8b17070c118442187da108220ec5650d9e1b44371866d0e7215dc416841d0b1541a61d18ca0a0b302ec0e8505782ae11bc40c5049852e1ed2817c5f5244540961968382a02b11a4922481990322142808c15722413f7e78b849c9f9f08741e84fc1a3ae38827dfcaa7031230fa7dbd0cd24e53eae07186a690fb27dc43e84df13e1199629180e30cca337c3d080410fd938f671e86ce9f373f943344189831227da760c3451d8106260e689848167148c824866301ae337c2af8559007610c40598188980715dc2e78c968007000c6014831800620c25bcc00316f128ae0018a2a948f000c5234be580062f92442c003110906de00181b6828b000c0a24f8b80064092021c003008522060018880905f000c4174df7800637da18fc003063d30ee0018c3a87df000c1f74f8380064b32675c00319d538060018e009efb000c967469980061a627bbc003220d317e0018c5e9eeb000c916426d800609b27b2c0031ec938460018e109ebb000c91e428580060a127a4c003248d34de0018d369e6f000c8d9445f8006117a799c00321ed3cbe00191529e47000c89e483d800620f2631c00318c51cd600187349803000c60041e9800607a278fc003215d021e00180868043000c0104f178006415a78ac2090b8931b6636849295b711ac30485630e9d2b5e56d8ad68cef2ca459e8b4f125e18242b1867695b7416456d4f0f8bee0d0c539408f811e143277ec1c90d913b9e7ba917295c31b34912818c95bb073406090b90e0a1c2439586bd205d225618883051129191656e8ae10c8a2d1a56ec6430c822b72770c51d16f52a4e6e880bd15253b6605f830319b91a4e0ab8dd10d2649826bfcd7f0f893b062d2806904c535fe6bf872e9d7f0fc43dc4ebb86920cd275cc15700c238ea757cb35201a2d2a756c3ed1df93aa62f982578006095a74dc5130ab139de95a8b349cdf000c8b4466f8a2e19ba733c3ad15b11a3600181d5227a15b45bc44d989b21a32341c517080e1674341850d20d6121c0b14e6181ba1d9a72bc5a120fd392e1d78e2e9c93000c06f91b6815f02bc0874e3786520cec1bf48138b421cfa407c33f0709199607186650be21272007c4eb017a1a42001c00f05fe000a091c3ab0ac64ba2001c1231a161fac001400f801e203c31d88129c6317c43d04e0b8a2629ca3a9c5150ea5381627a8410992317c42504189831a32440c44dfb868a01a46efc5a504c9375e38287d98ac61f62259c46f0965200e70281251e65048e0918802900f168c89d4803900618ec4034dd5875643826e4c7250e5e1d0435786bd233933b62378cec9b630cec7ab4da78b22165c13992709a1f316c96d4cdf8a46128a5e0c0bd1c55282631d8bc093fb343c66f4889911228241d389fc9a1f343c0ba816f1c75360e31383849aff1abc11f4d7580c235a26b5c9a30c762692657c2812501325e8ff80c111b50d8603a8360991717fc97b4c03a0ae1282523d0ef148d2f96440849e96f3186c2f98a2b890e28aa546c51f254128ae2428020939f0cf41c2498381562072483c43705c5233650c92dd15850b660d2891e83cb1efc86d82f481f70b6407d81e49063015c41848a39f6e398411c8fbe910b15b42b788808e7f17d439f42fd85fa0c8c784438b8716420a429c4e709c6260a40dc2eb03dd202623f84c4900b11e424380e88fef35d46b447e392c60c4443a47758312064c28c91d68e370d040eb82ca89b3129426b8b4709b22302353c31d18a10c9e19387a68d230eb47588ea08d1b135c4708b3d09de2e6a345c0b30eea141424e46898332113c867801d2229004e21f80130871)) (q (ReplayFast.packedGroup 6 0x1ad43ab8e091e952bb672b802708ca16842e283c50792084c6824a9995da009c54c9124a253168c0eb828f0682099428d8bef06ba008c9129128854717c4151514d8a264532337c61b0cdd46c628988e6a2fb2824771479586061e5272bc4651cad100e28b84029f3f00747cf514f88f6453a03dc01d00f51c8e2d48722999b0cf48dc480d999a2032014c62b005107ee19081fa9e23145c78850e788fe4a424f0d1f113c143168739268938b2714915485390a646c2111cec122fa088a1d2c3a50ace15ca4c7c601052e431430b4853a36a214c276898ea60b13cc98253138b462fba876c00b00ce00fc71c4abd806e00c455e8218882741d4209808301e243b2462c3ab07522312988c08321c54c3e2f8847d08f63c8c163530ba61642ba986c4e709e6235a555c3ab07522aaa985c6430c76355488a928111722bc4273860106163b9a981c63b2606322c8578643222a30b457888b90aca4bf43e653038c764c0a982c4db11594c0e85784f309b6238a97ec30b1fe1468e1a191a296ff18ec59f436180ee0d8259fcb7f167e134459b4b7f89b6139c5bf42a385462aa495d8f36a5ef157c4674f4986563cdc7a452e988f639ba970cf170f414b6e28f91f5014e49ca967d2d70eb138ae5808e2b15ed0f1e29183c69e933d2400d8e6ea59b0374333415f82be0e72964c11124a211f43d0411382a23e3408952b5867a0a347aa47fd852e1ff27c6c153014a05426f0cde101223e3251bc34500c64af24e8c00903a61062448c891146d257e51389dd13a2257c2a589bca567007c20b4ca988da32a2950cb8d09d623ca4e2c9c5060a0c244f249c5949a0c3c4e2507994a62c1c54f92eb1171244e83c897e81bf037c0ed81d5122539262f882a52311138e53d84e314d9037e1a1804d0596037c79b49138686392479b82c486270c2c1898912a507190c43d52818c8649de31d8a52a3fb01848fe50a7a14e108a938c53324d94486890825c8ffb03043fe52639fb20992923d0750ecd4916333923d927638da916c5a50e7d343e291833f217a035c0c98d0f0319489640380c3155a008a911c53b24d9485e23b85211c96220436d520786120c2c45851fd817a35a28eec15500b649ca253c3a7094d47166b88962a36f24648d9c2990a0542e628992f89b6b18ec3208a7a992f0a6464b49098bee24241a180d51b6a17ac85c442f885e0eca8d0c3052341234627984e711a1468618489e2a33b00bc0c940a9815203a217ec2fd05e9465e2419122a2ff3c5c24d516f864230ea854c51f215145a6146880ea2b70e141bf85591802157a8acc3770c5d454e1a191909fc3190c7f08dcca2a3146c22b8556a29b14dc2ad514588ee011a70ac463184d236609388d91d32022470a4701a3ba1c0289ec32306b244ee08182f2a247183c8fe51219dbe09827c9cdeb1dde04ac7c9446188c2021a88ac6431a852b3e1508acf220f42ac8d050fd8a2618ba87bc00700dd43be31d86411789415619f9054a1db1e0c227907482bb0cfc28c815d105507160e28594a1c71d4c9318782a0eb11e428a9011a5f2029c2874fbf92a626a40308b6e9f1341742864f618bea186c23c85f29e8339440104f3f806e0992554c0e515513b662908ed9093a126c1d788809db3148423d8f1711020ec42514e778a8a06642874e519e82127271bd0d9076e4c226d8c4f3167d2cb659684d109be235a4e3c479138d35960cf80869937029c0b44c8fa192471a620c31b24852fde30c814496ab14cc79f4ae1a0220b5a554c0d100412a86154920694b714d428485530fae10242068e54938f17d430d8fbd07f1236e50f830f16351d1631d89528e0302942544677a32e299a29cc359010d140e23580c111b6124219dc1db25710c9e1968c3a831303cc5ab8a5906720c9c7c4892f154e2d5c5a581890676420c5a0433b85360d440ab91410da61a140bb8b3d0a5e11bc85b41778cce02dc0bb4189925e0a6c1a88b350a062d0419d89f71cee14e44c28189056e1acc3a0914117d6055410d821d073a2d4c96886768a7314e433ec2ff1a1514e62818b41067627dc14d924f0d661af43a0914102aa0e7459e846b1e322d3a19dc5031682144c30d85f70676417c4038a73165226145a9821d0aca390c36786e31d41140e14d860702ae11b48a086cf0e26158c5a7432781e62d5c7c48339067e03cc52c8aa716ae0d445a588110a3e271c17f832713ee14e45a085030bea02cc5398b530526388433e89850e3e08746fe46818e822faa33ec5f514e6168c0ad90950502353c80c90730e6a01a452b87288a732d5c55389c7064e27dc17f851f067e29641a885391f7e055493990192386157a29cc61b154e271c19389f705fe296414d8d3d00fe176c736836504e2062c5fb81c90f6e2d4a281c0f3166a2a9c19c89c7064e27dc17f8b410a72140c7708eae8a7303cc19c832713ee0cfc05f8f571181140e236912305ad0ce68b080f381e60ce483a83050c761fac4fc433981e618ec52d830915c503ce31d80f285bb0d2469e40f3a0ea42bc44b8745155203cc64785f515520a6c498851b0a060b741a48701167e199c570930911ce02dc2ac8b430a4e14e494081770d0219f435b870f0e823594280833913f20cec4038a7320be261c5508b548e030b741a48931169a2aa426f88c324da36c484185271a7a) (q (ReplayFast.packedGroup 6 0x1fe408b8aec8233046408f812a95db340c6c8412b9d960f5c766411f8256047c75183d71d492bae49c8aeb07c20f6c049900495d724e40498ddc90db21b44ca84e910e51dd63ba838095d3049c8334ae7a0d62d2a56fc157227d2a5e6f783d31be520e641c8a968b330f242cc49e5a46e1042277cd9f13ca13ba56cc5470ab12b5e89b89b48f032384474852f11f913be3c08da089b3136426b84ee956314842204a9b8a36424254cc059080a3d222cccc7f0b312a5e8138c851bd509ce139822a951f164c2ca805904ad02a601f80a8949f00fc1dc4a458eb63e42501cfc507b63f1a4f8c9f11406489c7934a0385a60b3c79449f198363f5a4f7cb93074e2dd24f3cb33174e2e4c2678b52848b007400580e8845b091411649e587c20f5c798497588de25d24f1c87309ba26624edc4490ab113be4ed84ef09aa23824edc8ed09ba2e6a151c2a31cdd20e641c8de907b2379241cc3dd1071249e493902293232ac410e899093af0eac75887e8939b23845cd81a5128925e610e899492ef021461c4975878645c24afc2c3058a00f484049279bd60f5c81349238756440c6b3491d8ac61a42404c60f020e202245acba109be23ca458ce9d26111cee393873b0fbe43ac8bb466381ae198a457c479115e0e44287400180024a02456c30f148922ae1b4823e90cb0eac97a48478e4e0fdc2b988018b9a124a000c00118591ff602b805304c51fb67708e1e8fcb148497947658eca4c22330c4771c5d0006000802d9dc23872000c643005a387c0008661121246c496687fc8cc3190c330863b13be22b2330c6430cc11d8e2d1805700a61f92330c02d1c3e1d8c3f6863b0cc219143fec63b1aaa2c6c6e68af117763bb41d6846d07e21c943968e2d0e1e1bec7b790a48fdb18ec33090af1aaa27ac4ef8b1b1b9a139c1d587fc8fcb211c13046618a3e15646aa8b1b15e2149c299866117751e7e1d48e668ec7387c016930924da49c42d1886500222fbc38dc35d00451a26008928489a3186c672402d8c8600b206ac32b01aa17ac90d44198832139c26d8a02883327c426889ee805b00b488a40d58bee0d042d1871b03ae0a3c82f80d9083100b631d802d160e14c4857402d9aaa00b470f86010002146c06e849d094611a41d180d505361a244008cea81ab1f94675402d805a035418291a11376277429889d681ab00b406a879f13c6249457b876301821aec3838e2a8f3f00b4300918f215e185c3ac87c91aa91d8e4f18925249e2bda016c02d060a384a016ce1f215e146c300802d0f3e02dc3d084a308d20e8c3b1479f805a146c30087ed0f3e22ac58089e309b6074454b48ab8aca15cc7ee86588f3f1804397872b0d7a1d7c3cf47ed8c021acc3ab879f8ef2185c26d89dc8ec74454344c5651175088e234879e81ab000470f851f04460bfc34480d50686063462d814c8d132954111453189b63ea2111ce1f0a3e00043008223091214c43f68343031a463c30b87590e4e0fdc3b183430bee16846af919106ba1a2401147ed8002387c11185310c0212248c786170eb21c9c1fb87631abe149c62388ab08d61d5c385863b20c51d8e24488b50fd22b5a298c4890c0202dc06a918f0c2e1d6439386b50ef23ce44f142239c3e147c00086010ec6088c1a1818d02aa1fb4458918f0c2e2a3c298875905362472458c343197e33aa111c0011c3e088c059918e844718043b187ed0c2e1d6435a80b304451fb66238663231e3fc445846638a3e0d140c98063188e198c3f68cde916322c457b47638c0202dc06b80d513b61de435e8763231e185a45acaf716022b7c8688aea91632b948c28ad8915f11e48458782915b18ec7099187222922ae4ee897722d62c02000c0011b11122e24587de8003000427990ae805b0a5c016480b8436390a403c3c310151e6e15985cb0c2d19760308e828c8b186c28988068003190c93b8001185914c6547821d12e900b614d89cc80034454000802d0c02185c3ac87270fd203ca25ac63b15e100066aa864300020c2c8a340018002350c30086170eb21c9c25a44b7a612387225ac7df07464c2470f422395ee25d438f89da83c70a3c2d18e088003078c5278c8b03c6000457c8643096a185c1118758896b0c2418588b484472c745818b170ac611ac96b8a9a83c7190c31d8b070002355423590af0f36445209fc5f722a500066168001250200b631d8643061622e2000d2811916185c3ac87270c8a04fc85791150fbe0e8c64586170eae1c2c3af87370eb21cec393863b0c82190c3e287df230a0e94016800122522a62000c565225200044bb8ae7004e0fb47e78a9080030f0c2c0857d03c6169c0008aed1155000607a84b5096e11cc23780010a6104fe64586170ec219743af86e90eb21c9c321822307461f7c56f88b116022c5482780f5027d088e64586170c8a146c3ac86b50c86248c2b28223115a22bc4f289270f2a22ca457c75f0e6e341445789d692472c5449189e28447322c30b86450a361d6435a86430aca088c0c4895f13ca1c7c4bc495f8ebe1cdc3ac86cd1a0a257c457c3c313ce15f2111c7270f8a07242b2873b04464c0a322c7570e161d6439386410c86191458688af15fe2c3c3ef918501ea0f0c1d18ae9096a11a471749238ad23412456c8ad13ba1e544914e0984ba0994372925698bb012c62e4d058eb2) (ReplayFast.packedGroup 6 0x1fac160833906820d0c316862b121200041188a2f1462047c904884094631194420c12100e22102517c62d014a308c2ac4909999216fa0f9c891069e1e3c44f856303e5200e06881372612044400687eb068603941ae83411006000409c907326123b845408121174d200e90e8137261200343f5862b0c5a0ce407280d105760d741a086210bee200c24d85bf08f63322401c1110c220ce448482570be611ec6648802921332f409c48ed86321362473c125194e37b480d81311de1210643988f1118e0ea451746658cca12840ea81db04bd152e00089b500022f7456a8b270a962a2a3bfc0e522fd16fe3bf85bf18350b165fe82c50765200e44885e502520f0c26e8803204d1dfe8198ded07ba40da091c89f11220d3c09185e48ef7037490e466599220b1a2dfc3e307aa37ba1fecf971ffe0dcc80e42d5958e08744d342c5877217840c142c384be128215ece4d057a40d41ec9032857b0f541ef903883af412c86a93111081037e0278218801b04dc7708137001a147c2fb8a730586075c48480df23b61fac1ae8001027219942df40df8fd6003409b851f0bee29cc000813906ba242415e85a120be1ddc23288fb0046452406f83fd078a0b5215ec7eb026e0b0c19c800d0a3e17dc5398001027231c40eb91db03920d7448483b3024a3f9c4bc82bd058a02dc473812511da1dfc39687070926125423684e911d10af60ed81d70a3e0af403781928b7f0ecc19c84d30ef50b0e00681370a3e0b0c2f591a30fd617dc53980010272417c8c8835d11da355416185f70bd6468c3f580010766403432b85bf206a026c7fe4a2f9fce3f2411d8e8693df2e4c5c785a9172926468d78ad48afb158c2be8c130ae925e65c98979156521662b6818383062d623d4c56d190917962f28ab88ee7083c27845e59ba60d445188a908aab2cc49098bbe86b7083c0a8434b8f523a3a165cb1f0c7e2f6a06cc63b22b903566f680891d0d003609b80d901aa0032092c5550ee62e2a06cc1370fd60d74006835b0bee04943bb905f08ca03642d08f490c36008c00083fd05aa04e488b9148824b1fac006835b026e1e1c19c83b300e60d74092800111da04e42aa8e870596476c42c42cb8aaa34c42fb82c30be217942c58858824b1fac09291151f0104963f58339001a04dc3c383b30bee29cc289835b00e60d741a581251aaa0eac10782091bda024c7fe412586ba1e1c1d983390a260d2c1658c9b1aaa3b1c1d5812486970ce4448834f0f1e0d2c1d58de7177523b60008f80913718fc5ea48599fce1f2e8cc87a99d8e18fc4be806115dd03663c3835b15321ea406c8f4903aa15b413944c38a66130a3c7c13909ce0d3e6798a43069a0d3c517478781ba1e3a1adc1db1905036630c82cb058603642f885e50bde0d6a3bdd0370ef63faa3bfc5550efb305c6378bd68ef727bc2aa8773132109ce2ce8c1f04e616423b9c3a707562db22aac3a907562d6a1adc5f7153216746d342a5a29e145461c92f908122102151c1a503462c4212fc5ed15e63c5a0d4c8ed035222da0f1ce89011a400a006cb0d03c61fac1ae8c87001a0d6c02a81270efe1dec094877d0ee61e1c3c8815706123d7a0f1c1e304be0b142f582a3026e17dc152905f07650a963f5825f05960ce416281db1e6e17ac0ea82a306ba04dc2fb905f054a046c094855509a640dc80f88c51135155666f83078002329a152c2cb1e3a0b14152835d23b2044466f8001027237843e5830710d1097e1518245149e2aac3f582a3048a0d7409b8ee108c601c48e38ce5024e04a467a85130aaa326c42c84d304be132242cc859203d33d62fb865699cb0a8c1228aab026e118c4af9251014a17c42f2908f23112aae3f5833909e20a8c12281372376157247dc61b21f90d2e2b18573072a0eac5558a5d06962b92151c7eb026e44a409b82a30f1f38c416242a3826e146c06888fb09360a8c59c87eb0bee1e3c964812714e600045d348fb8be24ba23c7c0d1026e146c3f585f708ee4c241d182a315ee2ce48c485e50586072467281270992149c53980010f1e23ea672d2230ed90a8e1d782a2990f0d6c0298055023604a43e5877296733f9483a49f193e2294209bc7eb1c3904966438e8682432ce4092813702423672092cf0b024a36da0f1c1d703c53326847893d089a02140e248599992216266fc01d0ada03a416285e5190a0e5c724489b91e2481c44d473f8c321cfa642c59b22861642623cd37228604ea61cc01d0a2a0c4e20792f8860f0c4c48b83071251306e6fa83d720752e9e47c886911c223a445288f1118e415c4394693977a2a2c3498b948e072ea45bb8bd5172a1c0c4ae469392ba1a4c56a4b978c8223ba5c2c20907052d965798a4696b3101460f4b338c7623ba58ecee50c764b0258bc63d17852c56829850a961f2e5c95f92390a522ea2586cc7920e600c4165405180a2131a581cb85074e2d924c4c3a907562622580c3a907562d6257fd309072638da57cc01d232d2b7e2fb930901a233d41c9896c91f723cc46488a711d621ac56f88fa95ef4c241c78e3695db087448f453d8a7a130a54bc19f06c907be0f7838294bf190452f43c7878e139436c47f98b82157a277d097231200745f3412b8c3647aa08fc11f152e0f5c1f09038823f40d46f683db2065045e08b84ee82331cd42e241178232)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11fc0f687030dde09241ce8e1c85f71b2406880e504ae30ac31682a1009a1fac23c8c39155207ac0e3822905f51d0e02e81290d921d0c06880e50fd60b143228257054230ac316861911ce007c0f592950bc620ea17dc70305f60bcc0ce82490f05239e02e81290d921d0c06880e50fd60b143228257185618b412f80211c6a3212449d0af251a16e431d864315d625fa3a1c2c500ba30ac31682a102520134364859b0fd6234c12282a3076a1d0c0038031113e07b444985b70b26165422285ed0e063cb41248f090a15227e2cd8a67043217842dc85929127166c61a904d0edb13c485747438252017436482a1009a0b1446982a3048a30ac2cd87eb0e861db422285b70b291db6316876c8e87017409486c90542013416280e9014a02ac46982a3185618b42cd87eb0e8616dc2c985e11e5a0be40f687028e870174615862d0fd61db2162c05d185604a436482a1009a1fac2fb833b01ba03243c38743058a21062328e1c858b18b430c9017058a44c2401c019077248320c1c257030600823c3c33b0c320a843f585f7256e4a6c1b081eb04ae291a3a1c1290bee1fac02e82a10d920134615862d06760374064873f0b361e1c00b801f03d615bc40184450e85200e2cd88410b22200c2d8878e908348fc401478782521fac02e82a10d920134615862d06760374064859b05461e1c54748038aae387a3c7c5470e6a44ea3c3c5b70edb157c70f42a38f7e246c8f082a305e51cfe09f8257063a178c808840f081a00840f581c704521c0c179878502060fbc10c47039c1e2bd4285413f827e2bca347c021081e3e0a32fca8f00ae095c86b80208c97487410c464580ea0d84579810f1e59179691a90c08a97034407285f700420e4c3bf42bf85420bd43f586c917660afa261c4030ae21fba19cc8b909d62bf2195c0ab22450c4e0ea8a2b06263c8a18ecb7903d63ad40e342bf85f20a8e3c28218852b18b4310862b04e615c401085f3092e4832001d30f000648a4855829484e718ac1d781e700d62ac20f1c71d098506be2b08272827f17b490541378f0e33ac06e862b00ae01646e187a082530c7402e40c38b3a1cfa02ec7eb00ba04e432187eb001a017409c889f0c760cac0618af106720ea440140c38fd6294c54f834100ba227c09b800d027200044488563210e186419582ff0bee119482f82bf01862c2c85183a310060ce2061c1390252030c6aa866703c6179430b846f259d030e275846d1ad9017609b87eb06ba003419580c3035e04fc2d186452252017431f82a3231a2e5209fc1af018604dc3f5835d001a0cac17f865f15aa23f45ea8a8b136a04fc28f805d1e1e16848cc854b17ba2ddc36786d10d861ce497583d110a22ea41f680f7177904fe0068a8b065623f456a82ff0fd6257432591990a962f7436786d10d861ce497583d117520fb409f80f71775192e006832b11fa25740d18a8b15aa1fac1ae82ff0bee166c09f8bbb11f60afc76480bd0ece355209fc64b016e192c0ab80bd24c2355436786670d864bac5d4405d80ba04fa32fc63f018506be32180c3826e003419587eb0cbe22dc58c8a51153a0a6c34780c30c8a44a410d8b0915f60ce419984e9035d1a3e09b87030c32166c09f868e8e071fac32f8b1912fa294454e829b164e2c8c2b2821d0b1216a458f468f8cbe1fac006892916322a74528832b116e04dc17f86190b362c7c2b1868f17761c0c36786c325d646c45824703953a2c9c5288b19116e390c930821b02aa0e749688b0515de4bac3608727072a0ce2347c29b164e181c17f815724c21b3c361871325d611b45828d5517de0afc333465f826e003419582ff0fd6000430c859b027e18ec58d8a530c0224ac54f88b916421a3c367926102aa055c5dd839d160e41e426f865e8d1f294c30088b90d1e1b8c36186171a2241e427583a30d274c246aa434f9fca491a151c69311f906b6151834f035a25322f3c4ed09e62cca2dfcbef1c39166626484d28987095c7b0434f916e0a8c4944341953e0a6c5294307875a37c475041e3827204a426f85e4835323f44ae89b5164e068c38141238bce1662013c1a910d1003600683430fd60d741a081371dc218b40138123060e08541d9835d222e078c1a78e87011a3ff21a7c339024a139c6aa4307867218ac1d980710b7e0b1c000812501a9048e19c834f02721e3c44f863b00020eac94086430c022a7c44881230536158c3a7846d177603dc20784c2858f113466482bb803e1ea2013c027057604dc3bb8cea8577009c06e800d0c5a0b1c05182ba858f037425142bd91264212013c027023f3b8409b4027804e047c006862d01460ecc15dd30f09390a562fb8c5f058d009e15d811f0fd600341ae834106860ce470e8307052a1194013844d05790a5619c83071c3a0a5488b833906ba083c10a876d206e3a1c7e48ffd047a21b214ac339060e0d742df844d052a423c00f87a90002239a3b6c33926160492183c34f113e0eac40142bb823e003431684a2823f00341a1811f03e61dec006811f026e0aec1a086210fd60c1c7708754860f034401f83a30bee34dc183861107260edc3bb8020860f0ce4401835d24461db456f81210bc232141834803912204e4094889f1a22421c27992fd250107ce1228a4e823f48743f5800d067204dc1a1880311a6091405b835d03e6) (ReplayFast.packedGroup 6 0x120642687ad0fea1f0440b87f3106901462408050852b0a5445b4411932a2d6c0308940878f3adc7278d68860f0eb4884429592fa24a457791fd15f509062b1830680bb164c2ca856d08210136026926b00b907ce0108e01014a131204ac4990c5d01d63fb8ed2809b025402e82a102521fac1208679009a07cc00b801900ea01e42b88c8f0fe107ce3f292430a42183c2d082a10bee07cc07280d1078e4874035858f003e0ebc14a8441185616ac2e181f722560bd22c7c0211e4607ac3c343c783e603440728521248616841e383af00d644c21e3c60f05421fac01081eb05ea163c17c41f3a29e200a026c2411dc2017433c82410b420a8409481f30fa60134674820f078d07ce33c82410b42025402e81290f3e130c3e181f2898717dc30f862d159d07ce30782a10bee07cc86086c9100618840ed85ab072622820f9c24511a607cc261832b1c7200dc07448038bee43043648621220e3c8a3e1c00510051e7e33c809500ba04a494d81eb03da07c43648c2b01921c06310839a8cf3090433c852116f61c022f2d30f0bc90a562fb80e501a20a523c3c5c304311c063f58e1e863b0c7470e458f8216194a18ec60f23624c248a2904b15fe43240114241812a1fac02e8129063a490c88a863b0c8630b47f0891323f22bc44bf8ae30f9a0ea43978f250d5e0fb42c7824120ea3bf219cc47701ba179218ec09500ba1fac18e87d30d4e02dc380863b0c860ce23b6c7ef1d3e03da18ec05d0cf2025418e81290fd607c476391150c76190c6aa91f915e2003c45c41f183aa17dc95b929b020e07b40f881f522560524883839a8e03445431d86431aaa47e43488af08cf302543f590af222a18ec32186779aaa30b42988b068997132c2f190b901fe053a265c2a105ea2a841b08a2b21710c7602e8c2b0c5a188409486c9016e0a8402680950fd617dc18e860f220e0afc0f581ed073609142b89009099613942ac8af509761bba265d0af222a35544eb8c2c8737183c15087eb0bee0cec95b810706c22bd45238e0100420e6c26543bb8fde3a7c873431d8766025402e8c2b0c5a04a436482a1009a1fac70f8677063a09141e690af07760fb480885e3100a0afc002803103da13c423180870a6e3e2233bd0af0776163e31d8643177630b41f88af0863b1fac8fb805d02521b24064833b054201349468c2b0c5a02543f585f7215e0eec1f692f90bc617b415f81e5063a07f47dc87c2877718ec88a86431aaa30b44898678827b0d845158702826f07dc139411f858204f40744095823e02540ea81db026e0174094859b0c321fac2c6876d05822fbc70f41378252017404a858f026e09ce0ed81d50c320a843f585f70c1e2d9417c82f50ada04241b08f22826f04dc094805d012a163c0ea81db077609cc2cd82c10c321fac2fb820f2356166c16382a112be0bcc17c891b0bc2164c2db84f115d109ce04a858f026e07242cd805d0fd6082416384d304e604a4860862d027e07543f581db0776083c33b81d5025243046288f1d09a618b40ed83bb0b361fac18987010b26314415085e105f2092443c47019e3a246c1798d290e0224948e9879f12411db6860862d058504f686085f7054218645b2856d065504de09487eb027a04dc70e42c581fe2a848fd9202827b0b1402e80950252076c0ea87eb03ee1db416080c91532060c642836102791db62cd90c10c5a200c0c180ff1542480c17985e1032e246c3a1c6990b250b1602e80b5012a076c0ea8129058a037412f85e48b1b0edc92e84839a6e1ea205ac2a10fd64adc94d81070f0e07b406484831c1e02d2162c7eb012a07540ed83bb058a1db43a142c58fd61634064809503b607540e4859b0cbe0b123b6d04d07921ea22c6c09503b607542cd87eb0b1a0eec1638743841e19de2db876c8c971f4c0ed81d50fd604fc5158703235a0c4a1ddd09d07763dd43d4458f83ee02522c6c05d025202540ed859b03ee163454785930bc22a822c6c05d012a076c09490c103ee18b43e987eb03aa072402b891b05e603fc18982c5a3ee09ce31d91150c862eec6aa8145a20a2bc2054c3a7075624ca04ac59b0c32017415081290bee1b24615804d0c5a0b143a180950c1e02a407280d104e6051402b838780a6016454785b7087d02a630782a1009a30ac36485f711a60afc151858f0b6e234c307862d0c320e1c02c858d148e02a401b91308b1f07b42cd85930b2a30d47bb82c70216358a04ac743058a0174615862d054204a402686c90b3618643f585f710820394068864505f6060c12b81eb038e19dc04a858f0b7216dc10c9117087d025632590170b8608542af853f09ae224c1778095129e024470b40959b8202547d748938a7e2362420c743058a0174615862d054204a402686c90fd617dc46982a310820afc2f08892908318b447385e1108216342db83878c5a166c30c843f070e00dc5fe48418b36210461a48e791a60a8c449cc610b6e07cc80b91308e87017409486c9054218643f587431126039406887f1197a095a449c05d0e86183c1628c2b054204a402686c90fd6234c12282a3057e239c48484450b6e16c42f681ed048a234c151859b0f661bbc3c2908f048a0ed444947b38ca62bd43d98714888b166c2ca8445186924262cd8619201232142c985b125150afe150804d05f2434c15f48e78c5a)) (q (ReplayFast.packedGroup 6 0xa8400183430fa63eac35380b7185607240ea91db063e0324068876d1c3903462408f8081930ecc269831f1fde25e416a8eb10ef902d63f58e1d00060d0c2fb851f14e5000e05a861b0252003415085f70192000c06880d5220e03948d481eb03da0e6a072c2a10bee234c26183ba81ab04a4006926b016a0324068847f0fd6166c70e82c7073a40fc07840d18bee003415087ef08fe186c86086c90c5a075406891071d3e4be2068c00d218218b465886c903b6075430782a10fd617dc139868d03da042409e86ee800704a4006860f016a186c15085f70e3a0ce400180d101ca047c2d540038252003433280028193013405a8129001a49ac3f580e9067601cc0d4831f01fe03240f880d5039207548ed8121026e42e40fb81d6826f0c7c266843d1b4503560f880e901fe032405b804d035204a400680b5063e0ecc935833b00e6186c15087eb0bee30ac316829503d607b41f3813d026e4b0c17b81c704921e141cf80d516f217cc2df882508d2442a09bc3e703da07ac0f0862d0c5602dc03985e32022482c1f683c90042071c20485b5186a080c22c831f07660bc44f788470e660b2c6168e7f0afe04da14ac129001a30ac316804d016a03a40d4831f03e203fc935833b00e61fac15f85e32022482c1f683c9052a0bcc12487850206142c10c82a3889e0fba14ac62d0c561c0c138827904d6071c2e2845905961f1c73f41f181d203fc064804d0252003493580b5067607c40e481d50b36197c2d385b318f61a3c419881110922114122c79d04530f0c2be41f181d203fc0648129001a02d40d4833b0fd60a842fb8c2b0c5a1cfa07fc04d0252003493580b501d206a418f833b00e61fac86086c90c5a07240ea80ff23b607dc09081d70a1e142497c8249058a0bcc042900f041e132a0ebca2b06c23d12090c3ed0792071c3be87250e620b2c0908c2c81ff003436481d5218218b419d82a10fd604fc1898a2b06e203fc0eb85e11e5a481455041d7801a4304316813f0d920cec18980ff03ee18b4315800d0c960bcc2d986490b2506a673080b481d301343f58129001a49ac07484d307660c7c0d481d7251a0d2a0ebc7eb01d204a4006926b009a06a418f83b309a61b2478e834a81d302d459c80e8838f2db44a889a7173e2f3416a8b4b00c20f0c735413792962d5a08fc71d0a2a003418982fa81d302d438e81290bca003206ec1d724ba42e205ac129001a04dc06e82a1016a03a40f891a9019230ac0f581ed0e0103a602681c707660c7c05a87eb0252003493580dd0c1e0a840f28137251a091420b8294816b071c09b8129001a037405a88d301d2076c08f40e98fd604a4006926b01ba183c0e38137016a091446982a1057e0a8c22285b70b36234c12282a30fca17b40f6860f0f660bdc052810b01d2001434c41378252003493586c901ba430431581c70fd6013409b840a838f071c094800d01ba1fac15085f70639000e15090c10d92188431681d503b6000a0e3c129001a037430787eb054217dc30c8aff1c39037602680dd038e04a4006926b045202dc3f582ec85e337fc0448e9285db3e041768d5505e23e8c63640dd8fd601340e380dd1f0204a4006926b03920bb4240c77d0e4a1cc4178c2cb185a2eec73f83f102433bfc8cc83d081bb0134094800d045230ac31680dd0fd6048417682f1161e14fc476904685e30134094800d24d6071c2408229024230ac31682f103d61dfa178c22901ba0394094800d185641cc31687870abd0bb67c08e7f07524582090c7eb1c3a04a40068c2b0c4201340e3926b090208a43aa862d054203742a585f907462e9c3f5877b0abe1e1c0f082f105da04842c787f28b7f2f74591834d15a1163e76382cb185a2eec73f83f11e4a018439189b48453071c094800d24d61b24860862b0fd60134114840ba3b63c741d9831f1c3a0a547b8841508a23c5218fc1251d5d0a566168bbb1cfe0fc474687cb1fd908a6094800d038e013493584810bc9071e094800d0fd6013493585bf038e07543f082950582166c1638229063e1ea41f683b3016e4584092877308b2355473f8fa32166124a114c00d24d60b040ea82a1048a257c0fb859b05f20bcc2f0891b0fc9071e094800d24d60a542df82a1009a1fac61581c70012001c00592b900620a8c3158cc90766227c22285b709e245820e3c129001a30ac316862b24d616fc1d982950fd601343f082c71006032412b81c7054600846428a8f0816458470e8229040616dc27842298f1e16dc2ab41c7801a07ac15087eb009a1f8440180c904ae071c1148c2b0c5a163c3c282f315ea156470e458f801a07ac00f87eb009a1f8440180c904ae30ac316862b0432163c2dc8591247e3daa401c00d185618b4315926b251a134c469824501d20a8c05287e50bc20afc22290730b6e157c44947e593ca321214ac129001a49ac36487eb009a16fc78e82950c8b083c0a94295852a18fc0d445bf8252003430c87eb054217dc33280d101ba039432282570b36200c3f282c10b7d200e30c92950be607ac12f47e582520034615862d24d6199407287eb01ba034432282570bc61f94623849a8fe728e45ea47e58eaa126a332c129001a49ac86086c90c5a07540ed858d0cc91e7e0308288887b1df43968d8d0e0e427c21e42d585aa2f4233cc81b024d16ae20981e720e9) (q (ReplayFast.packedGroup 6 0x1b4005908f022234f4140827118c638545f7819f0b31044684386170eb21ad436c8bef070209c470a818923a61b744628110863b220c438889911ba0c7446f43f9893a394424d925d01cd0dee23c8c3885871454457426b88f6392a0d8c61b0c32425c011819f04d62bd41bd85eb0362177c34a836485071864864808322ce07f44ce4279807a2af2123c00307f106860e6841c8153000c14180a90526068402fd0251eaa18b402f87350ab106860d080030585080639382468343068400184a91411068605490870c2e1d64393829300060804812827901e606841b24201840212a684386170eb21c9c31d824786ee4b4c12340a9800602a4141d17d0c76190473a8db5134a0c745e24247935e12a44c34201a10e185c3ac86b5022318ec13d40a981520d241498003022212cc1968f550c5618b402f80f312ee01c42e28459048e139c2ac858f033e07a431d8c6304ea40c402782830cce4c2405b83a30eaa16341a1820117a626a48de8ac8840308046de872f1ab225c2141cb8d0506283c55a8b83132e055c0e68c3e848f421c00186170eb21c9c12381a1833e49b431d81a1087a1f249698996848f185c3af86e912ee0cb4001836504ea40c4025824707d649b41d193090a8d12ce84380030586185c3ac87270d6a03cc31d827b087a4b4c4d784a9872a263221ec00306ef12a451142c3852a49143534111852602a4843851302220cb47aa92b1052618ac2e2845901e6144c001834f06ca09d4818804b048e15642998b7e848f185c3ac875f0dd20fac0d0898907560ea496989fa834318ec3918b8c822304440d08f9b0529068629986a6822304440d085130b790686001928511f603ac31d864718ad0446054829306ee01c490740a981520a4c3d98293015240943c78383070218b408885590a761a9a088c21701e6421c00186170eb21c9c35a824724460444285863b04f6080496983a91401044684386170eae1c2c3ac86b500e2179c08881a10a4e216c31d827b05863db44cd84b313410b0e9698730848f421c30b87590e4e000c31d850b048e10f496984a88223494c16181108bcf326c0b482c38036001c92e82c281530a4c81280a9000603cc2f387008953000c500839513f109ee4798953143e1e5453f42018fbe34445ec40a9852602a428d878f00060e0431585c508c608042a3923d0db5080693680a98526409400180a909ca1c0c3ad86410be502a61498381000603ac3c78a490526421c31580710b8a059c23183b301e6021c1c18201042e09ec10d82950c2e12a48e9875901521b3431d868e8f1f1ea43c747c78c7628023d4c2930f521ece1c0862b21e617123d4c5130a6e15623c7c34f05261e3c1c0862b0c5a1ea23c7c29300061ecc0758383042e3a6c29984d30f1d0f5e1eb8d468f670a4c81247a98b8a432c2338da9011d1e3e55287878c76191a2dac629050d0c760e6904881bb146c23c831d01ba16d23c2c5a71bc51dfe2d38e288ef717d430c859f153516ae5c688f3254216aa3b9c953143e2e341cd84e716991db63d18d16848f29fc5c688f312a63efc95086010c2e1d641fb824717822e823aec3ad07522cda39fc3ad0af11cc648880611401051e06b8c3b028e02c2275c4eb1a351c8e4a9839b143d17ce5808b02828f00bc0a391f4855717cc2f041e78556079a381d0870c2e1d6439386b5141234443ae8a6914161c7c4c94701a10e185c3ac86b50c7619046da8e7522fa1c7c4d24669800645d2206c535081a19a2377c9db0abd1b2623b8be48d8b146c64c84ca8d4f18ec26fc6a709be136c46146a79b62238a34dc63b21fd1a3e55a8a0f1706388c4a1468d965e27aa33fce131aaa0e6c6e64419a31e0c3c20c4665810a1b1232fc0ef02a5192e19083fa8827491c3b38a810722104a324c35906fd17e619180d70bf200bc0a9440988f21454204460d8a4603840c945f98a4641522f9d1d70bcb43dc24045e18a3e0cfc41545c98c521fe22dfc63b172d16d618e87528b5702fc1b8458f8abe15fe231833a8a23326428a85108a9715148f184570b89150e9369221248e30ba288c4770c1e041c2a144c388ee1b6c72884c28a17185c3ac86b50c7621d44818971243e258a265c66721b211dc261c93b2246039a0a7c107029e4a1c01a91c08903147c96d8fb685cf0c8410c82e702911116083814c887b219c5c883711445102e320875b09b62e72204c9e116290f9e1468321139d0eee17f8c3a873f0a34140439b81820dc62e48dd90c2d0d8617191d086974bb435c43438c76275450089631222285c0ab83c0867715641c1819f0a8d0c7649d84128627286c1828a7a85f71a6c79542f1838643148f0838285db020c0b18510858b066404342bf8896004a14ac63b04e74c3459b84eb1185031627380c4801f003c27585c71dcd091e05e867f07ee05ec6e88155073a2ec20f8c5130a15076e1a88157048d075e83d882e83ab186475441c7a422021a0d4c393023d061600b80190ae104f647483f1118d04de5b68baf07e22f42094c3c9209a1652090caef16460fc4584411f837e061207fc06107e23cd2074c15711d103963208b6681ab0354537860915050356305860d174503464cc806116bd032601d8286816b055c549404d88be380a001c7eb005a000a006d1e716ad000e2fb87eb009a02d4094800d24d6) (ReplayFast.packedGroup 6 0x38cc0e6868c863b328c17dcee101c90136232914d034e16cc02641a788ca45343bb851d0b42171400983ff1e3d039600180e4818b0eac06240e5863a0bec0d3807d0392135c14b83050f6a039226bc31d034e297a22ecdc90f890c7617d81a700fa072418e830514c228b42fe8563182e351439280b709ae142a18ec2fb034e01f40e4831d052e1ed431d8b72863b18ec53242fb8f8e069e32181a714aa069c31d82fb00fa072494082970f6a2c8217dcabb034f18ec22e831d034e0c1417d8db500fa072418292b512d601840c483a90af20a24396861508b21c1c8ff922114d9069e651829300fa07244e582fb256a409478e896313aa0d24030829b13f20ea42bc82890e4a1cb430a84590e821c1c9108335141e069c0aa8eb709290c7631d85bf06391a363208db5052e19fe3da8bc48bcf1d5492445bf80fa07242df8a851e8e1ae439587890af116fe3da8299052e28fa18ec63b08ba0c7421e43439ca2077a18eca2300fa07242df85fd182e1cac3af86170e5a1bec4fc83a909b613cc2f3831d256a223a18ec07d1e3a0c74196926d24421a2c209845910ba0d0a18ed2450639179e28d877b0abe11648e245bf8bfa01f40e48c170e561d7c30b89f909ce283a22ecff30c7611747f9863b00fa072448c8297056601f40e486b90e5615e41d4893088bb0c1448c432b9f1a207203ec00f00fa44520ebc32b101217c42f7804703ae4a1a1b0d2c5050d01f600785bf00fa003c70f407d8c7601f41b0800f0cfe179c30a84450b56190c8578b0716420e5439686eb08ba413a33fc6430c7601f430a8003001e17ce6aa8b210ac61a3434845e78c7601f40078003136d13261d68492888b2bdc944432b820e44d434f844504ea07ac198832b15ea13240a8804f12d9135e8b684690f4101f603e84d68b7f190c25a407d800601f22dec15724cd16ae1d490ae86e3190c2d5407d8c86003c1b083710b7a179c31d8a9f164a0a64887897f1c3a168c2df90af0d8a01f41d48b21160e410484c88068bcf190c31d8a9f12562bf45928eed0f4648622dec643001e2aea1b8c6430c32003c1b8859f0b7a16fe31d8e1d17de0a3c00890af21322c1c59083a9065e0e522dec00f0c7616ae57e867f0b33139c8574371801e18ec1a385990b5627ac14c83708b5718643208a950b362fba2ccc00f0c7627ac4bf8afd0d1a0eb46de4361801e0d8470f430986120c14456430993ba0c244de450b922a030452e4361801e000c52a836089af18ec0078bc686e32c84437897e86c3003c31d8bc7001e03cc0018e19210e0d84321829916420e54338872f08d21af416b80b70f422cba1b0cd99153d017e2cd808104e21d0a007c00f1412017c285800f1a160cb48e8837106c24b1437684d68a63000c511405f8a160cf431d805f001e3d5c73d86411a1623bc17f83210176263c6da450b801e18ec960863b001e017c3208e7b134a07340308b4907521174144443d8c82286a1b8c00f22fa003c8e6800f06e2017c196863b087a07346858e32887b18ec3208e7b1a36426c64b8ac487d3190473d8d1b06260e6a1b8c00f09ca017c0078371062216fa1b8c05f001e000c31d864706e2346a02fc0031cea003e007805f21124ad47ab829323aa142c1d9841d07d214c421e863b1742254c5b78fbf179e2d345c683c301820e9c7458d6906620f3221ec3b30c7610f45ae8b61165621945b9443d967e1d7421e858f135e266c97a89968b1f07340308e5a8a634ad4946825305cd10f64a389031262255c1978d1687d310f477d400f80be003c17f8d0b21120a4c29880710b1a0bfc1f483110c76230c43a886b119223dc47183c3039a0ea40308e5b22f239721f4c3e910fa136c279888287d3410431d89f91402284c1bb8a2307520f0c392872d0ac61c84375858118ba0fa221ec63b087914c6007805f21120f9c92285310b1b3bec18892748a6312a429883110c7609cc43a853b90d6235c56e88ea8a63185431d8647141e280448e8a22895303dc2268b54801f017c844829307ce003c8ea850b095218ec3b9450ba44249b436284b388c60d3c2a344a9883a410431d8201167e45ca20ec321088a493457c804f01dd003e02f9089001e4914820841d1df618ec4a988f3116a4164564441d80be4224007924507ce410431d829589be08048b9400f80be0c8484480eb001e1ffc1d98ee9111218ec2d5400f80be0f9c1909089001e0ecc075863b0c8e09cc76b8ee906e207344c48980801f017c844863b141e2804488800f111d09ee06081cd1d8a345a088c531144d02a683980fd00621d4a02fc05f0cfa02a202fc29304f602a4001805f022109ee14980a904f63d5c31580710b8a116430a8293204a25dc00180a9052a49b40cf863b18c63ee44b1830512d50a5614990251eae000c054863b052a29fc1828a1e852b000c4bb818905fe0a54373841d23da0d9463182751f7240c44c49012883b10f4182841d12d510f65098a011446283c3ae92f4883b0c140e68a3f14da46dc53842958e4e1f2421e830514d909ee00180a9022318ec17d40a98152062c8e892b5022216dc13d855f0a360a5213dc1110b4e421c95a833d0526185c16e87590d9a1ad4393875f0436168c001863b04f610f46f18beb20fa2fbc3238779147d044695a83c5067a1e5c2d18293000615ac23192c51fb2)))) (q (q (ReplayFast.packedGroup 6 0xea472343b19186238c47b83cd07863d42195c00b08f23ef403e855308ca16841d88f11257600dc2214233800618ec11586411cea0c44477422b80060bfc0638145067208ac1198419081218b428e838500fa081c19544098ab2157c2248409020e4b2c9268bf903f5106617f80c7028a0ce411582330a2615642af85350a6e3c7c917835708be2fe403e832b8656054a119d22124da08cc28d84492106102619d8547227a040c3794335807a077a115c6150c760cd419c80c7045619048808e751a36345456e89a484570cd419c8145018e0bfc2048255259608ac3208e751a3634544d28ac5018207343fd8d45075a15842b28b6b0592222a204c3350672031c3208e751a3634544d28b9d158a07348d943358c2a0cd21d0c5a91c510cd631d8e7505fe031c0a283a11c660ce417f80c7046605140e68641220234545ce8ac50526055c237829923aa059c19a8b851ea50cd61a483350daa3c645e243a184660a4c8ea84088673051417cc2ff0f4d0bde06b85f91db21d9c00d80d7067e0194291818d1eca07ac89e90cc828b000c0a2917482931c9c96a8fd31a2d0516001861505fe031c0a48e1f04662024321863b1c2635544bf8bbb1dc207340a24255854e07ac8d4423384de42f419c860f088a01f44e38254837317ec75341498fda000c0dc90af0c86052431d82331aaa4bd458341b98006387c06382ff05ee0be403e851b0bce2f842518a8108f622040dc830f904e040c8c142f98a36035c8ce92e685ef031c70f80b3068d068610e81a1252d08ce31d823284df148464c42558cea4a24229881f03ef469c0fa924c80c7018c30640c785fe031c13781f71a1619a20fbc28f0b4600440018af905ea1b140fb807d04ba418412a8d5f008e20c217ac5f3249a080c8d441f78b46004400181d903ee083c8d48b450be603ba137c2ff1a16387a119ca23061e2c82063c4eb05fe45a4001917509d60bfc8b480c709d6218c0018419046601a436c8d73187a022460a4233842a083c6fd40c789d60d4c063414987560ea457240c789d60d1400185a3051e28dc2f28e1f05ea07dc10181ed03d6097411983450b4625ec8c885d90bb617cc28f843f07661d8c17f9211079e09bc081814905ee031c0cf80210aba0e8422c83ed0c76190c8578af112962c8217ac345146e000c3b182ff05ea0be22f9c5eb0bba464217cc63b0c8619dc85742f5868a147c2d1843f154229cc12b85dd05f20bd4081865300be38522f2c4eb0166387a2dfc28d067a48b46a783c50dae026c88644eb8cfa13aa2d5c1f70382062a275c00309d645d2278c10302a113ae01684ea8293040c0a444eb800613ac20c863b0c8617cc57844eb805a0a3c2d1807d03a607641078e1f069e092c32186150db22fbc31d90af164a2bc45838b21230a16ac197424b8a36168c2fa8a7304be092c3d0849b01961b7c0518f828917015c33d443d9dc20c4a1a0c6b50d9a0d02189ce1f0403000c10082ff0f4e0392100c0e5040210f41898069067e0a448e888131a9e122a189c0e504020ffc072831308790d4e1468352891708341fd443f8bbe36e221ec2010b4210f4072843f0a4a0cfc149884f239a0e044bb91671e360a0410b865708cf305422ac091197101960698064887f080421e80e50a4a0cfc5398293239a34ac6898217012630521ebc3d71aad10f6072820107ff357c23285a109f60a4c78d87351c410fa61d191be86a70cfc7aa434185ae447414e42958bc217948664201840217d4072833f0a4629cc1498295258e168c0c08a5705570aac011429581ca080414a83138bea0cfc2918a7306250a560728293040217d419f852314e6388414a818105570a044bb9166852b18ec10080e50526388492585e1032e0aac9388c8b052908061a980e5249613941d98201146e0d04079907307d215ac64084f1041a1154565818a87d3119c1b8c9771a790d4e1a0820101ca0a4471087a7249625dc10682911c42147c19f818b199a37dc86f434181ca0cfc10087632496421c18e863b087a2e5c6da834109d6185a1a0cb970eb21ad488f8d1a863b18641488e2100fe1764908851f00be4ac404343138c7610f471983e91115080684380e5249618ec100827322e50bee00189de81cb000c072863b05f61904189424f8f5640920fcc33d06a5039600181f91c3a0ffc07281f90002167430c8161210e093c916801101e609542d38bbb0c76190c5908341160e158c4ba425588ca3902127c1f90c760dc20b0c77708ca14742ce840706a6428c21f803b04aa093c2e292d11f06058434c41f9800618ec072831d091607e42d2833d01ca14842fa86411a2a18bc9428ac510be16fc5d641f983f21a3424583e91da91a3631d848b087916fe0ab866b09c7085c644448b81ca496c18ec2fb03f20c7468d863b09c6122c68a45738b4e1cea245c2970c021594927839b0d721acc395848b0cb10fa68878641146907e631d80e507fe16941f485210ae6256c2fa8ad311160cf484888fb03f115ce1f483ff01ca0cf406143e987fe18ec2b983e905f62f221f4c63b01ca142c5c483e889c72464271839b14d90d4e28b84070cde176c2ec850906a634b40cc86988ae70ffc51380e51cea142e232856b0b6634f454b8d5e835f148423c84071e224be41d1801b035e15ca26bcd1114450ffe17d831d0c76) (ReplayFast.packedGroup 6 0x132a03dc4e919f500a602680df0052000c0f689b701de1e341d58e130c7e344445b872d09d233f2014ce1d01be000c026802900f6074c45881d7036a037c00189b7009a07b42d493090746132c75f8e290f7221fc10e83ed08ca1e4c122407b9c3a00a486c86670a3617d406f861914e6004457c8bf700f60aea014ce1d01be0134001824103da158c0da89b7005205840eb852f08de384c31f8299116e1e3426e871082c3000c0e989b70b5218242b181b50a3617d430d8479055e08748898e1302c21cf2014c003048207b430481b50052075c237878d05e6496c43f42f385e619c2014c003136e07b428d85f508f21034539830f061a00a443f430f80060a3c1f78e6d068d0c36001878d072a0ea431f832f09ba22da179c2991c250abe122807f0b461e3406e8d8508ca0aba0b0c299204100a6232840702c200a41a3424592fa3e644b041b5836a2a72120ca1111c20c3458241ed91ea2c7c1868a2083af2854474830d1611074e51388f9061a2c8a077c8d515f60c3450640df81be01640298015000a005c02a8003009a075c0e984fb256a1f443fa87ad1b36077c4fe8299016e03bc83a8d45056e49b441a85cd0d66149c0ab90e883a7013408a82cd03ae0d9c18b86c721f6037c029800500ae005c00188490f2e0a4c6cd81df0f821f6c4088cbb03a6041c4f641d781be01343f041d3906620fc3e884d50c12158c3fa829906be20d438e8dd51049037e12280df009a0bfc0eb92b505f2492c7ab82930c5648bc8ea835703a63b84001831f03da27dc59e8b4f165224bc060846b048107b61798d110e5a1cbc38386bd214228444a280c103d9074e0018b35141a2654559894105ea074c5c985a7038a3ddc78d42f9800630ec20e42f5839a1172179cba322f6248a0e9cb8f141a26540e98b7c855f1cec39941ed89263acc235912683af091406f804d1dc20c7c17981ed0022091440482ff01be355400181d71c262eec616846d221602dc06081951d8d075e00885a300060bd40eb41ed809a458402680df1aaa000c1d582cb1c260b9c0f68563055e0bde26790e485e7000c70982ff009a037c1228d55059645942b181cd03da041c4048ee117760c7c23685770e5a1c1c24980b7029907b617381ed12460362173d299160909160268e1d01be000c17f924b0526346c122833d0b460fec1a48e751cf603047c883ab05ce2f0c561824b1a220724392907704b90b9e1d5863d09c22f6c6eb8494848b39d473d8f0301820734125863d16ae0eac122424b97862b0c2b18d44848b18f427087fb15a908ce4fb8aa7130a24bc0e680c125b907b65ab8923175106be1d581ae83a7073412241af8ac64bba0a4c3c90ee21102088c56d0715037e17f81110a36037c09dcc3b2106102206fc1111dc20bfc088804d0166146c222813b0b460a3c1a7814501be2b6410184f0828b118c8a885c481bf0a3c0a281490f4211f406f414581660d3c1478003043207240e981d904964b8478b80b717c20e8c73f82cb1c262eec61685631d7e35144c8413b8222013417f813b088a02cc28d8203069e13c48c1413b888a04ec28d8479061d04ee0a281490196036c0598be10eaa34dc09d4149888a02cc28d8003212615642af82f3033e12ca09dc0030bce0e8c10c90310b7213c4043813b21ba39fc1658ec7185a2eec75f83f10b523c9403089b4828b146c3d084a308f60edc027815281bf146c3d084a308f6010c06f83b68223013417f81111c3a0524685829323aa051429081af0455051606d80030526475407881ed00e614440a28b0f0a7e3c0c73a8e7b1dca222c81681cd00c20fc47328e972566077a0a2c515028907b6149888524220a4c8ea838306ae021a0a4c04d1c3a044417f81491a16148414991d504560d5c0f68f4517d108ae2d08461010e36b400941499a1605243158f56835f0d5c917414980060a4c8ea81490a96438c5878f031cea39ec77281cd00c206bc88b820f1cc906be1738f1d1cf2024c6c0414f962e2f6a006c00d17b5052612a84770dda2be40a7414588f22c52088c11106a63872088c2f71c39031e55f8a1520ca2ee2035ca29144e288451283a0809b0444063804d00d6001400b800303be13ec3bb807c82231ec4026406b997a0136001861500d608ac0638339009a18ec08883111222285c5078dd10e0a1cac4fc83ab09ad044631d8c690a761f8a026c23309520514119833900d608ac0638149062218ec07587e30c8e284c50781af009a04444fc41af80fa3c743988d6882930ce4035822b018e31a431d87e310d6235c47181cd0a060a64453406b8c2a052418882330a36051411580c705fe0be4265863b14261f8c48889d50bfe0a4c0358a1702ae11bc0d78a271032280423285a113f217142d38a230e760f0c399919e835f0a4c509851b0bea14c4539859b06ee119478d85b12466151c6af406b93aa0cac0d780dd144e069c10e85a71c5201ac1d18e56835f0a4c50985f51c1614c44fc8377035e3c441d1832e86ef27e41bb8a0107520cba0a4c63b018e08ac0a282330fc6223c0e682ff114e0a6430987a70996238c1d8814911d611bc60788f68293223c28d847902921ccc461841903be006c0738766883301f40d388f70b4e38921d8c86b114e0024003800b065605a44758157111e073446183b12492212c72b88c900c2)) (q (ReplayFast.packedGroup 6 0xde4314915a89270af41ac8493064232d41ab8f770abd124e15e835906ae3c7c7bb844f0ab9037e06f896086ab0d5431b85ac8923003c44a800f14b20c0c460447f833e318a22fcdfd05ad110e35a83f70885117605d81a5242911161a8858888870ad42e88f94888333fc77c443b800a41ca139c4df261209ca213c73112c5107631d92d912d1029e0c9818f014e4962064c041019110661008000881b44bc70e4409801e21da201c00f138910061e48c2922f210e2099c1cd02650ec6232851d0b4215cc2e243a1839a302a1ccc1cd0532087463787990e4a1cbc3a086af11560cca099c003139104be25d84bf037d047636e8133013a04740978d94813b04cc04e8d8684c7089413143779e2e127a1afc4af124d0ce66d58f6707b63d8a197ce7d1aee0f6c7404127814a049a08cd29d10e502d615e80b506b20d5c190829303fe0e1431681188657006c00381de862f0cfc190884e816b0c8400780b509b20f147418293011a3fea15ec321196502d626c8321001e37ac149802981263fea007c003001e02d465e87e0801f0c5c15e92b5016a13ec0028017005221140ef8777001d0c5e0018029016a1f3c05a80290f160c4442240b5800602d2186c78700910be649d8a32836b183c0da40b585f200a405a82b085f300a405a81d3963218fc0e940b58cfa02d20e9c8db17a902d605a81d3005244520e9c2bd05f20bfc14981ff03a50be605a80290b19074e9199293245e18b41ab8119810e118c08c855a836f28ec1e483cd0732142209dc51b036d02d601480b51f0103be213855e816b00a417f82bd03a630ec4a880ef134e3b845b6806105fe00a45638b4b1716254417c84a911e22ebc27480b481df04ec07741d380522b1c17f82bd0f4e25445cf89a7143a0a4c9198b4b179a18240e98b8b08d6030426784910e0a1bfc37c870b22da34342b4852717a22f548618baf0a261a0c0478b6d063e3ab20e9c02916962e7c17f8bcd07860af43d38951134e287409d88f1017613740e98071061a2db215fc2bf10e50c3e5a78ba3171e43445b8413b8a3604ea186c0611ad224ec1e68e94857f231c075804900e235d443442afa22e0aba15ec02922f90ac631d88da847708ec7ed42afa51a054a032c5a3068a02cc034846500ca0af472b424b9d8a15e2121d0b102f908ce4ac80c1172504c65c780c112a9043e82e91f081bf26540608900818f11846d6843a80d735a43fb823d1db501360298005002e01546cd81df13f900a6001804d0052037c90087f50f2201ac42687970aca1f446cd87c11a8a0bd405b80bf0f5a209419f8e3e80d7000c900806b067a0a343a3406b800648043e88791000a005c6cd87c103be0a4c57985611a8a41cc0988cc68053037c001804d05fe00a408782930f4e031c02485f50a3601ac19e83fb0b461dec84886f10b560a042db907f0b7e3b7a035c2ff01be00a408787a700060134063804901de08cc157806b056208ac121824b017625744aa892f128a25648c085a904510abe17f8cb30051092e47c824585ea21a2115c901017621ca063c2ff0052342c17f8029021e037c001804d018e22341198a27196601ac506824513ed01ae14992330f4e146c1ab800312c20a4c4fb822b13fe0ea4035424589d2275a063c2ff0052043c06f804d018e25bc0e6823315a21e9c48f8aa704863da45594243954e2b540778ab7230226441148acc818f0bfc014810f052648cc06f804d048632cc1a48357018e0abc96e86b90d661cac3a08beb12f21e9c149877d201a147411540c786ae0d2414c82932466091496e86b90d661cac3a0829d0a361e9c14980030456092c06e8157018e267a122c7a701de146c1499233000608ac06e8244855f07344c28995136221b44eb424b982e2552122c1cd22f626144cc8ad7133e158c4f1846f0e21090e17f802904670a4c0f6d233055d075e35c86b30cda1d0412191dd0539071e0ab829c821f00a417f87a700520bfc68581ed01be01340878003009239d478181cd049618f40eb410f83da00a406f804d05fe043c3d3800301d601240e384e50489071e001804901d6139457c8c57038e11fc3378517080614f48d29254838f1394001804901d62be40b48ebd1a16000c0248e751cf63c0c81681cd02ae092c31e8ad4836b0aa46e741af88020afc0e2410f80520bfc08781af067e1464149912f14e606d41ab85d9038d06be0f680df0052233c001804d05fe03ac0248ed1139a0c3c23584910e121af4685830d119606bc119430f91aa2e1c0d28940848b0c7c972410f83da037c014804d05fe1e9c467800301d6012429f8b0f1e0102be05790ab021d07b60f68029009a0bfc12242f39276453a122c7a70006342c0eb8e75111639ec781863d05ea2b0a0f6c02905fe07b412282f2861b28644d181cd11990bce29085f5052629cc19e82af87060d5c12041ed80520bfc122802905fe07b4685802906ae0a4c120c59b010e1a646d481c483ff18ac1c241ed85fe013406f802903da0904157925f03fd0abe26c8d0b161e14fc0018e751cf63b9478181cd00c23f3478e8e98848b0a4c919424183da0d3a0ffc003098507b601485f50a4607ae19f8a7281df000c07741d7936a2f744ae8a2905ea2b520e9c293070648cc1ab845f244106d619f864882c3186415381eb037e070c0ff40ef9876) (q (ReplayFast.packedGroup 6 0x147c03e4249843a0a6c22242438bfa12ba102c2051ef108b621a85a300dd08160488dcb042a0812112ce770a7d08461a2919a840b025c7e841f989ea41c20f5c01d2375070600180e681db0294018814101d906ae01f8750815703ac07380ab093503b600180ec829f0a640e687c5043a35fc3db872504fa0bfc3a0928f06f904c610d9044825311046c9410f8bd6177c1cf828121920d741418213062902f66ed90ce8027004c165409d8026003c00189c480272b3425980bd178604c45da8129013a07ac30c8181171e004c0878a82817b04a404e81eb10920c7204ec131176a04a40f58bcd00262a0c4aa815703562e3c236814f17b6450436786730a162dc404e8d0b0992288405e832911e906ae09481eb0ef6053a098c12903d6167c19e8131250a2e3a098c4b3025207ac42481f917b602740948849063a2c5a04ec01315062f6c5b88bcd0912141c09482ad03d60a6c19e8131035608140e481c10e1247441128d3d1eae1254129836511ea03ac0cd809c840b07ac0098a83053604a435e86d5056e08b472141eb89662f5c0f58b8f179a2d3c094801315061fa439786bd223e4ad447a41eb802604a414885a3258e07ac52b814f0bea0aac54d41eb91963b845e1417b81761e540d282428253053c0018bcd22f6004c5418a21052e04a47708b71035605ec1a78bb482f704a44d68955000628840098a83052e2f348bd8ee116e206ac28d8061159a055c7fc88f502f649b45d1852708de13fc85b8719069219b412741ab88362e3c0988507056e3b1435d85770e0e20020bdc12912aa055c0098a830ab22f6c2938351228209643698b8f0d0a05da094c1290965051e14d906d06a21b3c3618c9e8253053c1ff814f135a004c5418bcd02521adc1dd871e82532f344d68b71029e004c54186f702522e8c0a38b8f0a0e11ac8ab8c3b08b20bfc212871f00b61aec8fa8707016e13220a3c2ad179a45ec0098a83052e053c4d6814711ea0c0c07a871f0d661afc64f83490696331471091d9040a08446cb8f0482530ab45e6917b029e05ec0d58b8f02521ae4395877d16e22f34156917b094a053c0bd81ab171e04a4124851f03d504a600981291505092635c86bb0e561c1c2bb85cd0992011424741ab829e2f340bd8013150626b40a3866711ea02dc1818dbc82f70e8c984850682530c9c88f88f4821f208492588f480272f6c58b916f159a25540098b710006288414c810f03561acc3a086bb0d0a04a40ab8bb502f626b403081550e0e1ae437c8bdb0c7a2f0c1ce8b71061e11e491084211939043e4aa80031442004c0bd800f016e02ec09888f506462f6c31e8bc300e21e84087885c835705ec4d68acd0006288414c800f03560aca0bdc33d05224a4c566800314420a640098b7112aa003c47a80bb05ae1acc35d87410d0a04a40aa8157176a4b1c5c78ce317460e740a741299d7605ea009c003002618644aa8acd001e2884094833d04922ed44098b8f026211b41288cdd15c215342938d5f178509260948013109207e2116c21b038104a65668a2105322f340098955001e21648bd829f0d661d04094821b0f7e363c199815502ae0d245da8517080e4954652850d0bc617c424382fc8253004c566800f02522ed496882c902aa092461f834906423cb2094cacd001e0a7c359870f002616744aa8157187e04a42cb83ed0a0218d45ed4129801e2b344aa8157187e0d2414f86bb0d0a1acc38786bd0532004c2ce85610bde08b447a832321763cb45d18129049211bc7b184ff095a174a116cacd02ae02ec821804d1785070619e81c9051a259a009c00f159a2f5c0018013144207041168bcd135a0874510917b2226205414f422d802634f20e0cbd70382192c4d641c197b62b34007821d03560a7c35986330d0106ae0e68bcc80270d5c1ac81ab10921684230822d1e362b345eb89ad043a2f6c4aa884922ce1cd422880130382145c28e8bb502ce2f0c2958f58845b0d64424835708c20d244aa8acd001e062c2b5808703921cd422881c1187e12ca0e0c15502ae37145da41ab97ae2b34424821b037628840d5834906b20d5c86d8beb08c21b442b587390b4e444c5e641ab8376288410d8955159a003c0e08bdb045a0c8c47a80bb05ae1acc3a084330c7a055c5e18bb51a9206ac0d3422d87f6099c1c141c1838208b4145832106fa3d141fd86210c4e162a116c64b045d06ee18d9089037608b48e7838282f705ec0308d3d135912ce0018a2086973884662851f067e063405b818f00b60bfc13e84b3135a2f340e6834b057112ce1468e20895f182c3018a8a8953003c4dd449f922e03045354493961218fc5de444b8182092a184c00f06122844537830116090de62248d6480eb000c709406b80d601d215ec00924f109b613682bd1b7e0f646e042bd87b60f747d7426d9f4a36ec1f28fa683db13d429f413f89ca3bba026c2930642342c19081ed027e000c00b8005002a13ec073829304da077c3bb807d009a1eb2136c33d0e8d04fe15e83490642000c00792b504da0a4c00b800503be13ec65a8777027e01f43fa8d9b0f5a20d489687d084db4ad415e835906ae0c84249826d03fe32d42af81c50896021a136c493256a0af41ac83570c320de424f826d038a188c2e4449f857a0d6478f8493256a0d5c24f81c508ae157224fc321057a) (ReplayFast.packedGroup 6 0x11c01f9289020e1d5492e80a3071e220401080350295011e137803e8087199c70e403f802200ec01f802708ee168c147825d04ca0f14021800f0c3e1a8c25083211bf2008c45f810e8087183c23b85f50fe2070c2b8800b0726453c93d806c807f168c01f803b00861fc41c5803b008600fc30785f500a1010e01f804308ee0322021c60f08ee131c64a87dc807f00443fe803b004e183c00784770bea0424023803f20e602541c983b70042070c76080030085025630d809507222f9a064c61f09350256351911b0045011e88c8011004e011c0048037050d019e29090ec808f04240e0404383e6039a01dc03b0dda011c04a80670085025601d82a7004e004423b90bd249a126c25f820f0b69019e0138047051e09e2023c321007612da021c03b05520a8423b8cd2807717ac00885f50b4602542d18011250a00ec15382a90086014c010838f002211dc0b180470a460632023c03b054e0aa4021805300420ebc03640438542009c23b8043008e22c442a86c480870a9c0138011217e168c15082a90c1e11dc3b18043051e0e3c13084c7239e0b84206403b854e009c01d801108ee169403392bb007a0a1a01dc00b000a004423b8e510c52148c06486c90dda23fc1b040278c32167c0018111054e0aa4013803b03aa016401083972512042a0eac027002217d40ea849923350756088859f0bde165c02b8591004e183c98481d5217a19d40f1882303b20c940fb41d983aa167c08885ef0b2e015c01d82a70552008401390bd000600442598fac83ab00ec08882a90b3e000c01386190217056c073403b804e00dc00892bc804f167c00892850076044401385ef08ee4aec2cf907b0b22386c376403b804e0764013810b00761bb20b5c59302d6165a085c477004e4aec088819100fa075433380030022098c3769289000a183c0078477006a141c3dd84c702160b840f4883883ab167c34441918b3e18640ad40278b3e18640ad802682c70aa491d87152199009e08882a7055200442cf81630ffa00840c8838f251217bc69b8591229e199c001800f00fa0a941f38507004e167c0ea907304d907562dd92628323044415380110b3e058c3fe837682c704442f7800304ce0444153837702220a9c15480210cce17bc0b18191054a07542cf860f08ee34dc1c78591098e042c89c41918b3e004423b852324f6064469b824d0b2d075608881d505c20ba433380110819075623b87dc835b0acc67b416388ee058c0cc8eaa82c70444154859f0c32056c0b14111835a18643f8856d0ade167c30780110bea1bb4088810903aa1ff4010803b2579075630c8c5f04121d1a088c61902221fc20d6c60f000618643f8856f0ada06b4147801108ee17d43a3888103aa03840f545079682419c4fb8aa7168e117449741eb8b3e1d1c30c893b1f163cfc07341ad88ee04243ee860f03d648c2013c1ad004d13fe07584990006130c07541f382120074003801b002a183c9188c9503e50db67fb901d06da3e3a27bc4a3006a3f7a055c4a3006202aa275c479185d1326234906886b31db438f407b874e01ea0fdcea10b9a1322081c3b3077200ec6ef40f3899e3c1a04cc6a708160cb404c84db16fe091c353840b24da040c0ce819f02a207ec079410396fe091c35384e10815026604c840b0d4e2dfc123832309c2040c278835903f51386193926d244230bc2478e450825026620c809888174a0c26d90ae848f18ec20540418082091a26fc013001e080420144d7853a05bc16b44cb8f8a289a25fc0531db2094a259c053127e0aac962437b914a18ec45340ab8156128a0f1c0db01960dec79981e281f3003c07c40bd8c3602f2131c59f04c5018e1a28062895f144c52d405f80ee017a152c479054912b62fa8a9a893f003c4ef431d8bfa0c7212ac32504a90bee00782fa8923003c4df448f864e150a244c33f0ee9121e0078a0688c323b427242a5803a0a92163c59b058d111600789c08883280c6e34421801e08044e044098532073414f86b90d661ce43a08cab0c66477a1ffc63b14fd0fce4c5894b134d03460688944873f012407287fe826704cc4b4439d867a466a0bdc06102f50ade15c82b7001e0a5c44e437d801e08041414365988208021a7cc6911190d2e22d84250f7a0e5217ec2fd05050b061608982867325644a483f1126904f609e88f88243000409089bf13720fc45138301150d0cce6168e7f07e22eea0bacf7f1cd205d476e432f944e16a45144329893e272218ec6030c122ea218ac32f067205cc1f9430f918e499443442c992de26d41a6897c826704cc53e426b84d63d02155d21705e507c6302846b0d6102760018a1d022a0a0c17f8cb3013a000c08a87d10506166c0f88e750a3a11947088f1a83e30454141809d0026166c0078003139228a44e983510536181c15582c9072a19c4392876b0e824504721821b03e2169c2ca8f1b07da11644a541f182aa11a451486391cea149c27b81f1142902760078003139228a44e9835105360c3c51391cb0aca16242d4809c861f045417f8d0b05050bf60078201110d0b2e007828304022272164c49113ed0aae00789ff0606298a145c28b06060c2c001890e8517003c48b831100062412141c0030811029e1e280a684cf005c02b800500b2077c2cf859684af095c02f42518ad216a4124424f8a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x47d40c6805b02aa041c08888d5075a045c474813d0211045e1bd88fd2362019c46388d500060d3c14c851f11c211ac302874f22da4bdc37a84590849044663988b7067e147c0c6815523ea016c033805107d2238496380e711f2231c474813d08de108c2d7905a82130eb43b490a4820f31cc45b833f0a3e06340aa80e711f223c403388c700060d3c43981a106f5019e0748c73116e039c47c8003069e019c19f810910e6041c4784109851a37ea033c37b00ce21cc43488f101ce23e400182f5069d019e084851d01d231cc45b8003067a169403380eb022223ec1468e071896024c1e28be2822331cc45b833d10d223a40ab81112122310c0b381970c99044642f8c4480cf169463988b7067a042443480e7245a4a1442f88e902ae3114335806720e504264348c73116e039c47c8003069e02dc02488f106f60bd4439833d0b4a41849169285257623a483985bc81d331cc45b8109022202dc074811b022e0dea08dc06923e9045e001834f053231cc45b8109067a03a483085a50a3a044405b80e711f223c42b281c910d20124255928520020e8c47e88e90d9e1e640ab9141059503a60888109039231cc45b80e700060d3c08b87250e5e1d0435e837b053e0bfc1fd9169069221a4024829d01ba03a208bc8f10392039c3e288f88223039c47c88f10392000c1a78f3d056d04261bd887311e2039c47c8c73116e000c1a781090489042e1d488c082130cfc083c14f06f5039e94f8ee111e231cc45b8003118e23f4009804d20ce22741ca87250e82039c0e481190316202c1bd40e791e2231c0018c73116e039c47485130026419c1ca872f0d7a23f43018563069e013444e8297075222ec234837b053e351417f87a707f20122073cc73116e013447e859b0c32000c1a7889d0c0e0a5c00988c711e231cc45b800320ce19c4234846d11aa40bc063c51b07f1017e02f8378815f27fc487806112c102ae0268a2680c7149c936402188fa11e423d803f00c60082054c0030c82108204fc63b013e003c10082fa813f02a4057843d013e387c62080ab21dd027e04f8d14815f027c73d863b015208d405782ff001e0df468782fa815f43bc05480ab06ca3872055cca3039a1ed432082991ab902a6001863b0626003c65181cd25a61d645c4806a813f190431d816d01ca003c0018cf7039a357414c867e80d7003c30b879b0b8e1e9202ec201141100d649e8116802b0a4c0188015009a0174685803480bb225c2cd85c5196a38441c14035806200540268189022a1e9c2cd829308b216dc2318465006a083c03e801320e6002403e921d00e206241c1891b0b2a01741f680a9073e01ac1f94035813a0a4c018859b002a0b1c2db8465006a08642f3835e806b013437285930ade07ba00ac115013a1e9c04f80af0156005406384c309b1005608a809d0f4e00c404f80af011e0e7405582c70526042401a810700aa005c002801500a6016421d825f03be039a084c3570705041e04f8115013a1e9c05780b5098602aa073c59b038a4be42db8507062a1104480890f039a254201ac0af006a02aa063c115013a1e9c04f80af015600d404f8115013a031c05a843b1f25031e08a809d0f4e00c404f80af011e0e74055859b0c32183c23b82f102c20d0c03e92bb018e0e1c0c140c7821206d4101811a815f0a4c65a40ab81d60c3409f409f852632d404e811500621e9c0c4809f052602ac047839d058e02bc44b849d07f20af4093826a815f045423b90f106be125c08d40ab996a03f4055409f81d60e7c09f408f8bea13946954035806a130c05a4035800a0fd2018c031052604546c1884f1a1632d41c1833f006a0af419a8679043100d604e86a3022a046c0cd803505d60ba41778219015e0efc08f84bb08ee15642728f92806b066c086801b000e22a40b240318526027408a820f078a4744018884f196a0e0c19f834921b6027c03e8035243a05d416d808f239605544b7822b0d51027e19f921d01fa0f1421d8e5720e6118400484f7073e3bba047c09d1f6201ac05d8a24806b256448091bd123d00c61e2843b041e0a4c8398007006a00c407380850106031c08385b708a2115c4278cb50912156c8d2807d011e027a083c083078a0a4c42781ff091246942e282db08c639ea073c29308760e0c064c3570a710276064830306160272064c0e701920c4400940e78192045414182ff0f4e0a2c05d8311001e29f42b1800f14fa0a0c51e8c21067a04cc6a240db8b420cda064c11505fa027205ed3090022146c2fa80430eca357c5398a050179010e02184b71fc6387405ec02700221c6c989409f85b60ce44978935129a116c81540958562074a028c0510a4600440c68181217a009c23b8cc30c36177c30c92df09de008c4b2921d098a06c439a8d7c80a30a3c04f80cf00a2168c0bf80270022098462685230bea466c0ad80bd0045014696382911f8100fe00f859f0ade00fa023c05702d500fe113816a80770a140ff4027807e083404a803f08ee148c7da85f50c1e00ec0238051037e009c0d487f1030a3d7204ac047007e00ec013860f08ee17d404a811f0352000c17c4095841a01460078c790d45011e01d86752512114c2fa8c99211e187c66d403f812a011c01f90bd020e00ec307801108ee17d4376849b01b618a430f87fd0a9e01440e18880812b) (ReplayFast.packedGroup 6 0x29460a84c50ab21332052c1b7182a019c5fd86270bea188c2fb81bd094a01145f180a521f231945ef826517e208f443680d8837b17d426941b7837a18942fa8143182a15640db8be2837b306431285f717fe06e460a81bd094a01145f181ad17da15642a68444837b2ffc0dc8c190c4a074c5f181ad0ab206f20e9cbff255a06e204dc09b182a026c6b080d900ce188c2e281d5013617542ed83e103a6351a0eac09b182a019c31185c518fe218406c409b80ce075442b809b17f5075660886250aae019c31185c50baa17d42ed80d9099a4aa40e9ce1b098107162fa81b7808a129426641ad80ce050c6c1418987ca03620a4c06717f60f8c683412181b217d40d08d5a820b360c033c5b903fa085409081050bb2188c0a481b70b220f240d68067031106de09081c504262ffa0a4c121020a18943118013029210040d64149824217d41d9831f180904860e981050c460f2431281210292242c2e18438824304140e983c90c4a17642fa86230bee0ecc1098c7f0b8616440ea8d411a3a003c0db8f1b024107562fa83b301b2170c95483e11ac1074e2e181d303aa03620e9c1d301b1076668e8431186507566a983e51aad074e1ed83dd0b8635820e2c00f052600020e1c63b05f506f62fb81bd088907061688a50837b17dc184852d093d06e62fb81b5813a0bf401d41b18bee25840d4cfd512f9041610a810481db12942fa80ed01d104160828293050606261098bff0b86349c06c83e51a550416149827d03fa170c06c8213041216e425285f50352004c0828ccb17e233043f38cd9007215ec1f08c4919a206ac6674105831206a414781fd042617dc6cd8133020a0fbc1b18c251ab634e469582cf19cd06b65fa8c090af630720d4c189042616e42ec862300022bcc2c8844d0baa176c08282a3098106260fe85dd2269007622683cd090a00720a5c60506a21d32096c3c5243a09fa06ccae701b204b410090ae825b0364096863b215e261c0a5833d05224a4c833412d80d61d64001800f15ce4b4c096412785fe0e1206cc18916ae03640d4898481b32a9c00189f7024e06245738b57148a0364204804d16a506a61f380d88343139c68d4193802e00140ef41858a3a1f0a0c1c0eb023905fe56381cd13a505d632081ac82cf3e3432f4165831e210c0c941039ef6040a012c33f1c420dfc0128f1e82c70ff41b6836906d63e1a00ec3cd14760f3c00e82ec82c344844e88c7c8133004c31d8ba480d718ec321864100d62c4c035800f0132190c0dc840b0c2d026603586430c7602640b0859915f9058658d800f004e199c984897f016e0e8c6de800313d50266007863b00d6190c0b0861680d70f9c007863b0132058c0b28033064230ec770807d1e3a3a0c001807d039218ec213801500d623ca0b2c3211dc200cc61d807d0006179c139403386463b849268c3b00fa07d4019929b235206f40ef41638c8218ec0b189a5013e45f20b1c0990c82003c31d81630c2e17f45e24163804e2e2204cc641001e18ec04c8b9d0bfe091c30b40998c76058c19e82912526059404c877b1659059600790410c2d058e00781630c76059430b85ff1336059c0018a1282cf07340354165809a02620b1c63b174217fc30b84db15cd05862fe8b2081d303a4695414b800642bc09fc321002904f66af873501b504ee53c8a6f09aa2962093c00f0311047e14b91548233027408bd2b5007504460ee8f1682132d0c5de8bbb0006285c08c81110212045a08cc00f060a29da08bcbb70eb21ad40018a17022e0a7c56041178006285c5d881cd256a2682088cbbb000623ac5de8015064208045d8410b817e110a084cbb1021223ac2798bbc821304245de883709ce13b426d8b83175a2e6412a813a82132ef40848201161504261b38bba820f08e411e8fb281d3011462740e7804e02d206ec5ed17e5024604a83ab0951019e00182930805012622482c480774a7c00180670076012415f800301ce019c01d80910a36041c024830f027a231c07488f911e204642b28f351cbe4a341f4404981ce019c048813d11d200ec43480e918e622dc02485a301b9041e20b801f003a002c23d883c81bb12b442f837b02ae19ac6498253082e007c8ca404991e2024447488d508da00ec001804900ce231c0738e2d11f1024601d806718e622dc001861b0a26024408c92c725c6012407583b3063e314a048c8f100060d3c01d886900ce231c07388f91eb6037446a40638a4e303201dc067118e23c40858091020e02dc4788c73116e0cfc03388c701ce23e4001834f0f22018c23c9285095e39b4084815506f6068443982850076388417f93008213018c048847900ce039c1618ca080c7024407388f911e2159463988b70a3e0cfc03388c7000623a409e8063031e016c79a842302321bd4028870f11c21e04828406381ce024447888f902aa018c713871680c7039c033813d11d2018c2804091820e02dc4788c73116e147c03388c701ce23e446a83ad0122016c9398155021223a48f990b5214904264788067118e23541d68003020e383405b80e711f215941a788fd06f60a640f888e10a6603dc72a87d68123041c03380031c1a0ed447888c711aa0eb405b80e702123e7c87c92591ca602446bc4109918e039c474813d214e47ca083c0e711f223c42b28c73116e147c19f8067118e)) (q (ReplayFast.packedGroup 6 0x18ec4a989a90cba2dba076c20107fd019e100917d0c76019a034c03723160cf42d2811b1ae601a484691c9226622f4143406780ce080401b918b17a613ec19e82910b4623ec03f8d0b1a7a00e44bb813d082a2dbc1f882170d95019e01b833d008a080406c80670c7629fc5e983050522168c47d803901da01f45b78a5703920fc402484ad1a4a082c36540ed806e168c19e88fb0072254c82f8ac910be055c271926680cf00dc19e8045040203643bd919b0a3a093c0e4863b009329fc4a98b8d16de0c1427384a6808b1fac1008efa807300e40248003008a019c248809d06a600ea033c0ed01b22eec01b8049008a0d140e48baf051e168c12e821b04ca016c0338b630752004c1a58bab231601fc7108bb90efe0a02076c037008a000c50a806716c62ebc02480d90752124c55f82990f322ee48c5902c808b40b44cf8abf006e0424024851f000628545d780ed1776102419f804481db000c02482ff0f4e1242056c3a901b1019e5d78bbb006e042455f806714ea0d440248525067e29cc5dc80ad133e03a61288012815b00dc2d08525067e18bc03491d10522353c107914880cf00dc2d080490a4a2eec19f862f00ce267c03482911a9e192a033c037009214945dd833f14e62ee42d0862f001e2afc10e814f142a06ec18d8cf080932eec01c80490006019c19e8291252604fc01d4095839a40f414f4067933e000c50a8049001e042455f902d175e01342048bb8809301240338039175e40b44a48b81012a267c0e680a38896026e1d580d8812b25240608a7500060cf42d182910232493c35c86bb0e561c1c0fd8b630a16036c3c28bb880cf00e40248003129229d45d7806702324ad4084803b157e02ec00a835108be086c048c20d0315019e816899f039a29d414b81090c0e019a047c2930a364884196857e80cf004c55f85631a8a40546074049800600e450a404594e62ee201cc63b021100de024803900ce188c2e280ed001e03a406c80ad006e17d42fb808f0286111c08284870136024425484e7008a133c0518c53061232b40a092af06e631ac04a808714a20b4c13a8ce0811f03b406c8067011e03ec6c18090811f00dc107814d0bea0ecc056803900ce189c3118265011e036c090408f81b202b401c803700ce17d466c8cd10406036c66081a1011d03ee0768039006e019c31385f71a7e0e141018ce1080615ec6a640ed81b202b403385f51a02052469380ed1a3e0f5468e83b3011a0762076c0370292349c07480d90286111c68e820f1852019c6808ccb006e080c10281b3022a00e42ec85d50bba189c2fa86230bb612948d480ed18ce131407d8d831a32067c631859304ba33bc0008237134e0eac4ca414981b202b41ec83df1a3e050c68e40e9815a00dc2fa81b909a6129490e80e8815b036401c80671a2600dc31185c5042e34ac0468c3d029a351c08280908137019c68380911a0100e601c8049842e00da01cc0670c4e026c1c281c3013606e401b85f70c4e019c01c8385009e17d425480d90122003c31285d50bb6028c0a480ad0282157c2ac8735012a1d440a684c7031e0c2402484cf04ee23944f8414d8bea4a9a056c039013606e40a486250c4e06340078559029a316c05685332475052604d862700ce0e140a48ee10071052601b85f501b202441d98253186e32b40338d07006e06e42fb804f0bea0dcc4f4892918a605c469a8c8c8147189c2fa8623030a32fc051880c812b003c0338d07195a31ac6978373038100e604d80670bea17dc01c8d83090d00e604d800f0bee00e41898105012900e604d800f0bee05440828095007205240d88cd7039a301a01cc0370372013c06c85f50bee02446a383b30772242c03484311aae0cc462b80390786004a0a8c067006e189c3118c3d02a2083c132415180ce344c04d800f0292335c11e8d83036105261078036828700dc2fa92a4813716dc6938d2b0136022468f409b9c3634741ef80d881130f6406c4037811200dc23380d902a60f741f2809b08ca354a044c46701b2054c2fa8037011211941d9809302910226033862302a100de23380d902a60f7404480670baa17d431185db099a050c263803702a3171470d92a8806f119c06c81530baa17d426685db01120f740a184c7089207141f180370a82314a01bc46701b2054c2fa808907ba050c27283e3006e0bfc0a840378baa17d426685db098e07142aa85f713e6019c6de8853006e335495180971959050e0e285f509ca13342fb84bd18aa06b40a184871a3d054e0338bfb012e2fb2052c3ab1a3500de03386270c4600dc6d2409b81b217d41d98152811f15ec00940898baa17d42ed809b014a036404784c102a60ecc2188465099a022461e415387ae0f8c1ee8d3e811f18942ac8153014a056404781ab012e32e20d5c0d90baa17d42ed83e309ca13340e284c50286314a0acc09b00ce189c2fa83b308620e3c5278f7b020605640908c3d011632e20acccd7038a31220a9c0d9014a026c22c80670c4e17d468983dd029234241d9838f02b21f9c23281030241023e06c81b7014a18942fa8d2b0ab20f8c1ee808f1a3a347c0d58152836f04142fa81b7037a0ecc0e94045899e01120e9c6250bea17dc2ac84871a8d06f62fa85f7013611942438455014906de08280d9012317d42fb8090814b18942ea85f50bb6) (q (ReplayFast.packedGroup 6 0x284079820100d61d6400780030056027c96980aa8057000c079820106420054050806b0ebe1cdc3ac86cd0d6a1d5c007896312e226cc43a82d7053e492c0e489af120601f42fe8563243200ac06c82c7132e078494485810786266a050c63b0142027c71940a181e60a4c100832100d61d6439387c503920ec4407807c805700ac00782cd040a24342198beb02aa02841a483cb1e8a159c92a916d08ea00e209ac509007104b63c1803881e71a6c00180f3008a003c9698e1881e71d64035804481d304d426540e38006287a062c0c51aa902c61d380d8814f037c4bc91cb01822bb4119408f85861d4a034c069042e342a034c28d04d10006000828d1c420f9c8b4806906a604fc19f812d00fe4b1c2d18a57212a194401c819f0e51000619f83530a3e0f9c001806906ce00041d980a7063e1ab40a1406585fe018c8b4806480f7133c06c4065855a018c0da800f068a147c0b6807f020a057c03285a3051e295c38d4063855a06d4007802500c60cfc24f807b039a023c54e8a510532181c06c80b109bd034e71e91de816302cc19f84a90ac6303c0a8846d061247bc01c408f855a020631f849e80f7003c0d4406380c60bfc00782ad036a30ec28f855f0ab214dc0cc8195031e406493e822d0e3602e2031c2ad05fe003c61d802502720bfc00781b518760d74059851f0abe156403181210172038c0ca927d0e35018e17f81b51876147c031853302ca065421a80d300dd018e254830901b2133c1d5842f206d009644d8b1922fa023c1dd8ac717aa45f444d808f010229f41a88b190a3e03a419f8025030a0a641a086c100c62e2c193803b02962e7c911922126120b942404063a2fa023c28f889b16322b1c5ea808114fa0d440c2833f01d2009401c829908da018c85b8155020a063416a807a80c745f4031808f830a2b1c5ea8951011e2e2c06080b10072055c23680f302e218d457040f397aa02c401c808f171625448be8ac711362c64007815d14fa18b41a88d6f04b102c68be85130c36226c58c8143016246c45cf40b1934e25440c2808f1716030444d8b1922fa2b1c14c82ad17aa2114058800f036a29f414980d9204a133c07985030dfe04f43a08b6d063e0ecc0388e4300c208dc73840b192a206140478b8b01822b1c90c86bb0e0e03cc06c408f811e068401c408f830a0ab404781b5158e254401d80bb05ae1aec34286b30e1e45f45ea81570d5205dc31a90ad173d023e5638951034200e40ab819d134e45f444d8b1924da1a2c4228ee116da01c405883a32612023a058c0612442116428d83c11c8e02dc3aa84f701610686841917c833b226c95a8b1882bb01447ab88f0826f168405c402580063b8c1b38137064e009209bc16d02bd01ee05b845e804b2c64040861b022a168450e8a7d052e00ec0da8b6d02ba0364012911f056a3f0c5c5402594fa0a5c35986bb0d7e1c1c03d8b8b08f249c42578b9f25e20092074c069027e147c0b681430b460a440af8a57026e087a040cb1907ce2c6419f851f0102045421f861905aa0c842f58619001e079467840818c3a2c6419f851f020a042456380e917a2269c10e8bd50102020c0ae822f0bc204dc20a819703323fa431a8ff481d32f445ea819d173e269c422829503421f5c29a8f7d019203a453e41a18a3e0cfc42284631e5e3df406487eb05fe0d2453e8a1d06820a6c360924b029623c20ced1b10529062e19f8104830b000c50e417181821aa20afc3890237168c08d4159950e2b441a88bdc82a7073415c41518756133c870414f90f62c1201bc0372325053601b81e6808300dc0204149806e0842097c037025d050e01b92e2828300dc8cd413f806e462a090c03711f5046e01b84d0823300dc8ac4115806e42a203fc03700fd042e01b838c821300dc82f4105806e29ca07ac0371ae5038e01b8a8881c300dc2e040d7806e195a067c037037d02e601b862e8133055c354405d99ee243c4e98c7714210146001809c80930b646ae40458c860006024831301b20394022800100ba026406791e9050610f4001810b0c76185c0288a5315e222e454f89eb0eb21d5c5838297075207446d787270d7e03d41d28d11005602e40e582df22c61952028c05121b2057c08a40cf808a070c06c8049008a35542738099087a3b9c25a40998bf61804529405d81b20124022803900ba355427380c50e0e1d8431d82fb14a6180430b405d80920c4c06c80e5008a000408480e301c2033c06b8283087a0174085811520de185c3ac87270d6a04141ca87cd0b9e0a0c83786170eae1afc04c88b3149a224464f4115a61238dc3aa8482821713cc8a3405d806e0124072804500ba0c4a084c049062603940598003006e036402280490626039400091930626199c8378283260a185c3ac86b50e4e10f4082839518e9041652089d90e3e25ca02ed1930001012688a804581b21fac10080450092163402e88d10c7629fc4798b8d0c02042c8b9405d8092080406c805d09e649d202ec05d04021fac024858d008a18ec53f88f3052e180414986170eb21d5c35a86bf0ef21e5405b89530cce38849788ba081f718ec56440ed810a06ba033d26d033a4aaa024c0491dc20172024d24b00ce011406c805d01da136c31d87eb00ce01f41df81c9008a080406c80491c6e2e82076c07d1e3a080419680ed060a) (ReplayFast.packedGroup 6 0x3b1c01c812500ea03048f9870501231f64009405b807e072470e80d900c606e42d18011024200e4147825d04ca086c02d8091035e042406d8aad117d039e7a681cd2481018e0e68074803b158c0e6823505320ab4252860901d6007406c8229182e169c3978c0f02a21af40d8829f00c6069c254401d839a03ac11a8609094a158c14c80d903660ecc60b83c305ee1c946078daf1a8a1d040d8800f00c60564691801d01ce45040b78f9c81d718240e682991a3611ac60740c38d721acc3958659099215da047c41b07da0fc401c9075011d02e622d80d8814b11b418340918aca0fc441483a9077901a6148879700d2024423280db1a7a1cd42ae40919a7a0a442d180910b8a169c01a83b3036601a400087eb004a0cf43cb9121043638a401f86991a16066c95a821700760c3407585511b1502460348001067a1e5c14885a3224209c470a80691a1600d43f58001256a085c0c1803a80d300d414892b509ca024403480f503660ecc05283c523a50296148900b011a3a3a048c7eb256a00ec00a803509ca036419e82910b460c340758c590172024477a83b3086e040c1c7842d23a2082c094409181b20294012403587ce00d2036c63d02ed00d607992c70fd60cf43cb82910b4600d428d9313020a4ad403682810e6a357c0b0406d8046295c6d482f3238d00d695a8d3d01e61fac06c833d0f2e0a442d1803b002a024413881d123a20f1408685c5021e041406185b1184e241c03692c5001600d2087c2910b4617141b88aca821b34f401d81d123a20f14079833d0b4616dc08780b9245a061c879806d000e043408e41d18fd600ec1068014803f007c15540a7823618f40b8403f807e30b2010c021014d0196010806480c7008403140258042009202ec02100b901260108048838b008493f417f804205fa057c021015d070e01083328383008420841bf80420ca201dc021007504ee010813a81ab008406a4133804204ca068c02101a106f6010832e8377008416440df8042037a009c02100250036010800c837300848b241b780420b9a0d9c021063d06c601089c2835f008473f41ad804225e20d5c0211321049601081248273008409c41a98042366a0d0c021233106760108816832b00843e84191804220920c7c02116f906160108ab682ef00845cd4175804228420b8c021162105b60108a6282d70084577416580422da20afc0211201057601089d282b700844e44159804229aa0a5c0211329050e010897c828300844da413f80421f02093c02114f1046e0108b26822f00845bb411180422b5207dc021175103a60108bca81cf00845ca40e580422aba071c02112dd03360108a3c818b008455940ab804228a2054c02112d10286010892880fb008448f406f80422572035c02112c1015e0108944808b008448b403f9116008401f82910fd6289c568804500720cf40008959024e015c05d811680af055c16e86a8808b00fc19e85a30242222a01fc02115a226c40018a27004a073401f829f0d721cac60b8012807f008456889b10006289c012803f111625645ee884d05fe003c54382930706036409e8b750752011401c815722821b3c023c6e31a2d0116010802500062b444d88a27039a00fc445829301b2213417f8383027a2dd41d491b108262e4c11989e70ff500fe4458021007e0cfc0018a27136200940e68ad1109a147c031829f187e075c0aa827d031e4064037813d1c4100fe010833f0692452c0ac403389ba0362015c021007606d422e402988f200e2010c0a100ae02ac910846501b201141908c3b00d61d6435a8003005601f40e48021015213cc1078209005237aa010c045009a0c8461d80ab082601f428d80210dde00fc1038033067500fe92684f109c10086022833d051a01ac3ac86cd018a00840e48047007e01f42eb821b245e0d245f580cc807f00840e4811b0155008603587590d6a00ac01080cd053e00fa066c02101f5031601080cd01ce02ae010848d008a02ac18b80a0815702ac023802100560e6c3a240ab89ce0362054c02b06f60a7c1a740a18042445202bc02122f900ae0158305008f008401fc63b01c500ae00783ff004300ac010800f0152031420c402180560284055813f0bda17c423d8479004201ac3ac87270d6a011c03e81c90af215d41d185cf01d203942cf803f02d6015c0888f17007a0acc8df8c0681cb008403587590e4e0284023807d039215d42e786b500060392074c003004201ac3ac87270142011c03e81c90aea173c35a80ab005603a43bd817481d3008403587590e4e0284023807d039203a2072c2b30995011e01585a3005604fc2f4815b01550086055813f08f211ec2f680a100561064072859f008e008201fca81007d04fe05580a1005604fc03e8045023602ac050813f00fa148c01583450282168c1478181250a295c01188bf050104fe0e4813f005602ac0c881c90156039403587590e4e15e41d18be101ca01ac3ac87270aea173c35a800302e904fe001841900d61d6439380e98d6a03a208dc28d09160d4c07340f380d20602055c02b0156106418980c5806e0392055c0ab1aaa01ac3ac8727018a0724055873f0c86028425a40c5815601ac3ac83f701b203cc062803881e700ac050807d068a046a055c3e7005502867708e1f00560f9c21e409f8b8a475434c402b8c76)))) (q (q (ReplayFast.packedGroup 6 0x1ac055815d037a0922003cfb91272062445140058006001400d800908ee031c30f80270a42148c039860f019e041c28d8125000d00160638027004a001430f860f08ee005c1df80410d9200ec0548010802f005c06385230c1e11dc282892c802f031c29080270a4601c400b4007804a3c4c73d8053000d005e06385230a3639ec063851b0056009400b8053839a39d2015c0271e25005e0638521004e148c083851b1e26001e0128017001e05746ae80071cb200ac01d83231c3900ae0d280bb00fa42c40a94017804a003c0ab8e3b1e9e02bc030816500220c8c0154005818e14840838523004e015400b800500a6077c09f84f9033a06a475c87ae818f009400880c7217a02a401d40c78db60c6464c84fe8183028418080f881630bfc0288d0f00750276192803a8133492c01d407788ee394441d406f864e008201ec021249600f4010832d0c8900f60cf803d00b2113c03b8f1f00dd00f601e819f0042123c0018099002e0cd204cc0212442146c18c86ef065a000c39a8c01249232bc097835a807b000c01e8021065a083c0b3407780420cb40018059089e04a478f8cb50abe07e4984809880df0084812803d1eaa067c1968cb500060434084806f00b2021c04c80cb00ee138204cc32b103901be0788039091e0b02010c021052601bc1a492ff070101f6863800702f901be06380c10162000c034803b013a000404c80a900fa1ae439c806e81530c8400a4099820600842ac407d8f2a04cc15c406f818e02a406080b1000600ec04e800100de0264072406f818e01f4054803f0182000c034803b013a00041f88015004a0c848bb83d10046068435986310e1e01ba03ec0a9009a000c034803b013a01f4063c0c10042000c04b40c180423032058c069000600ec04e800102be3c340548937016200fc01281cd015a3d0a058c0031e1a0274026807c8153357c010c06901fe0c84001803b013a3b84010807d804a0004009856300fa490405480ad19f21de203ec1cd0f4a054a037c0250aca160c00183f1105232a427e807d035900860128ee101fe0c8401d80031e9a01ac0ad80ab004200fc03781750212057442887d520d901f623480c680df00ec770800301fe0c840ad8021007e02ac035809d028e0572010c00301ea01ac7a68025000218642cd811500263c34688872d0df61c1c6b8802108b248846a54057815a36f2017c025026635140664023817a0ad2003c00701c500860ac80b10929001e03080e48003008c07e800100060c3495a802f000e057402b803f00420a4c01290250aca0d2404b852700de444c2c487390b961dbc31c406f800606f400940578002000c78680fd009a06fc1a8829b012e149c12c810902ea0094009807b01362b6a003c0010006008c01780fd061a4ad406f832d018201f414c8293004a409465a809b039a0d24069803f009a06fc0098607003a303c02b846d000d00be05580c100dd008e1498001000603f418692b501be352c01281cd204a3d546918191016e04f40e08071076606cc1e38e5b032e0cac8d2400782121562000c0b70a3e0cfc0c6800105260e14710800701ae455a003c1990ca1000628f818b016e0cfc0c6800123ea156c8e18429000e00bc07090f5004500be28f855b016e47d40008d5f005e062c214833f23ca035a07ec0b701fa019e033926c81ff005401d40678cce48843d0806709d503f601d851b0946156407e926f0239010e01a804280c715940dc8063035e03fc76340d5820e04d202ec0d500ba02f432c846f02ef07140bb417b883a05020bcc32d007505ce05b8029020e12720b7c1530f460e820aacf2101d214a407d40f59e9a02b4012409781ea157404b845900d63c3423280251e9a02bc03880ad1ae21bf4343817d02f202dc0aa816f07660f1a0b7c155025a055c0ae40978aba009407a8d5f015e3d340558071015a49b41d98e910c623a4c2dd80971ce103661f580d882d30f4c06c416187b603620acc4e901b105461e180d8825313d42a3412589ea05a201cc50f007104862038038821f103c01c410d8a6a00e2084c5330071041e28a80388207144c01c40f78c3600e2076c59d01d9007e00c801e802b000c00a407780ee095a018c321249600c401d40f580d2384a079c0b3050501d603a80f31cd608dc73940f3820e08ea075c72502aa1d04219409581ca3d3404a924081b70044012408d804a0bd40468044814b357406680a501c9023601281cd0c160a642b4808d0d6e1b8c38992dd074202dc111408d839a0874355882d011a08fa05ec299052e0332052c60b052e00940e6803f0ac600ec0da817b200e1e6403e83ad0186031203acfb31cba08e47dd40658026009406c894b08b2390202dd307262500460088e1d00ca016c01f8c6f0e5a1bec03a8039005a06bc0e1841f08b202949108d54814b01940088c6f0e5a1bec20f84590aca3cd438387250e1e387461891f3014a149c0b98f8480eb016c70e92fb1c3a03dc1f685330a260194008803f18de1cb437d8697035d016e0328e1d2362016a032ce1d01b20e8c1d5869280b7016c6aa8e1d1dc2387405e851b2612152415d8e3680b700e40088e1d0006384c01b80c11d8e01942bc872f0d7a0a7c6cc915e806f3b148f985770e12173c77940119c3a036402d86190b36018c0dc8011017a00dc09081091aaa) (ReplayFast.packedGroup 6 0xa7a003c0030026002c00a8001005e0094002831d007e010400e85a9004a001c009401d802a03a400d8015163a00940008035000602e4015401b800200540028177003e00ec9258001006a002c0028003004a0054009831d007e15a40a8801b001e002478981cd011a06ac2be401b8026054400f803b065a000400285210b42100400a8003001600d41498d21026e00848ea854b20520554014812d003a35ec8d284ab00360cac215823100ea3c4a010c00b0006009400a803f0082015200fc001004a00d400a8013001600fc2b4800300a202a400480bd221e3c4a00ac00b000200849368005052640940cf84e08017166c00a8ee1002a000401a85210c3240bc076800500160f34009801f02aa07b4011800f0642009c8144023800639d40008015006a148430c902f01da007c017846f0026054400281ed02aa00942b18003063a002c1e680bd00460cb481487490e961cdc3868581096212e4169813a805f00040028176803f14840028029003d008e05e80250ac6000429080ed000a00ec0da8e7b01760ad401786b30e1e2cec02e8469003f048411281210039005630c8001006a40bc00a803b004201440548025163a000c021802a802b0a4c0008015009a48849368067204a225c442805e802b0a4c0008035002a01e404280830481005601280010c3240bc00f80151e35007e0008035004500560058025000200e430c902f0526000401a8003000a00542a28699003e007200ac32d055e0004002902523aa044c0cf820f002900e60008619205e0a4c01a80591b5238140118f1b0b66021c04f90251356067c0964023800611640154015802a007200fc4f9027e064c3d78cb70339002e000800b006a0aea00cc107003d00560018025000200140aa81ed00820054732400b8002006430c8003000a002c05a8038801701a41c8800108f632841968be1000a101408781ed02aa0f2400586190026000c0398023001e00e6308814c804f00340a8806c8047000400290291d0a0544068401d80520352003c1510af900060038d1b0046000400e8039017e0262011c003000e39d200ec003000e2a8c000c003000e000417f8d1b1cea007401186bb0e0e00f40ac8027092900f601c81790001007601c8321000100567898e7b00c22c72003c001000e00e2000c03900d200041498015007600741c290250c5a00f42ac4037982e004a00ec0250002072400e80371a36028c73d40378f4e00e200ec003000200e40348293002a00ec73a924b204a00f404b4001800600e40348025006e00046a5814b031e031400e8012800300dc00084cd0089000601c8015007600dc92582931eae409431680490ab218ac01c8001004a026c001804b1e361cd412581948097009404d803900d2119403883b31f96396c03d80d0809300e400a803b1eae18b414990250002009404d924b000601a40d48ee10dde157c07384590192044c025884700261b9c68880d90e5a01ec37d80d1084900de01c80150076492c0018069004a0a4c027809b0092014c0008f57204a3b84315862d0dde156415783b30a4e042423f91f30dfe1c3c61883ed006e06a4073873507e2165401f40379cb600dc0574053804a026c001803900d227cc429827b1cf5013e01c80692496000c0128d4b0296348c06281cd1a360a4c0008f57204a4b74316855906921acc0848741038d012601c80150076492c012806901360114770807107663e840458e8e808b00e400a803b004a026c92580031496000c01c8e75008239ec7628c028073012401c80031c26355431f8045093e1bfc38487410d7a366470e802524320b5c14f8ec7016e07240e681b91d8604c454640498072000c6aa811b16a2457c06d81b708d6181401280450dfe45b42b18012808b036c0db807b213d00e66aa80278136009200fc9f50071005e18080cc8023000c0554007865a0082002c025002201a40128011002e00940028049000e005c00f8293065a0efc65a8076803f01141068007804a004400b802708b200949108041003e0cb4003801f217a01a488b802708b2488400b802500a60a4c0278e75163a3c4c73d80ad00c2163c7319111076e022410d838f00e9001e0138459003e488403490bd002e001414982190dca014c15780071e25014e01280050093198402b8d50803f036c010801701b601a40da802708b20094002804500862c742d08f1b0b4e085c0098243003e010401d86a1205e01242be81691b5e39d200fc5a10a4201a4002869d023240bc00f893d00d6014c6d981611ee501ae6db81611f2d010e05c8043024d011607f80da808702b405c8cf706b235aa00bc0170049009e012801700d6009c85e802500220014021802b0cce4c2428d8e370ab23f8c1d18109008a49040a082bb007e004c2d48ebe808b0004012804501ce073478683c102ae05fa022c5790e5a1cbc37d86bd00de0a246b880af1dd60112037c16d1dd63d32015cf13163a010473d80ad0f3d009e0128011000a06d402180270a4601bc015406b8a42009400880050cc21b6c02bc3a3016e01a47708f131cea010468b80bd1d9d015673a80bd0f6d014e099802502f607340bf83510155010673a81cd00d23c4a015cf13031639d401f80bd221d009e01d8051004a491473d8027017639d2013cf131cea015c58e40178fd60042004c03f02b6)) (q (ReplayFast.packedGroup 5 0x3e1c10b80931b75000e003800b0272003c16680150012005c00180010a36008c0068025037607340088583020a0d1c059803b0066004c00f8021012a4b4c39780ad0e1a1af46d782b306aa34ea008c00b000e06ec004803f0c7e002c00a80090046009408b8111015a0e62005c0070006384c00c800b000e000405982830012008c01281af0c7e02b400d80111b5d006e00c8023000e06bc000851b001a168c0a48181007e03dc69983f10cca459c03240198006002400d8d99000600240038081000e000c000851b0012008c01281af0c7e02b400c8347028204141cc803e803300240038025004606bc0568ec7000200140db82990032160c009879d0ac636bc68888bb0396073c392872f08e611c43a086e10d7a193c26b8beb0d4a08841ba40198b4600940118007035e02b47638001000a06dc14c803f0aca1e640e480190b4e004c0328d11011e16140754019851e16242c3821b0052096c96282e31e75002e6cc80098006002400585a3000e0094000811b004605ac00e863d02e202b4050915f16a20a641478145003200ec05d82b501221ae200cc007003a028408d802322be0a640008005029e18f40b8851b004e1e8424d80b71fc6032c00c846f0a5e2b82013c007003a02848af811b000200140a7800d0bc617a42f8802908fa042c2978157024a33b47b183250271002600e800300110076003800100160074331803b004605ac08d8005029e003401983450002148c302807f020a03dc32d803e803b001c053400b800e38740058007004605ac012800101e6000c5a880ad0039002e0018025000e008c0b5814301422d44056800b04363bdc02386aa8017008c012800702d6002c0a18b510002028403080ad00e207340068005004e003c080802b007e048c72e85e71d1500ae0118025000e00040318173023d009e0008025000e02b40e68023004e00fc03181731e85009e00080ad039a004c2b1816f1e6a02dc1f680dd0f41008e003802c802f000400280fb069a0612004c009002d0086006802500020014009831d0af9007e01b8024803b001c8af8143039a36ba00dc0071c25005e007800702ba005c8af40098002001400380030612127c00781390036002429780c1017a33b200dc00b000200a4003828317c21e840658019020e394469b80ef0ea900360038001000a003400d814e801b0004002863f001900460a08025039a004200dc15100250056003800301562d441a6815c8017001c70e400988de02ac0ae8f0d02b614bc0ed40078002005401a8f130016006c00a8003000200d40028013063a00fc2b48025000e00c492580b10012073405280bd0186) (q (ReplayFast.packedGroup 1 0x4ac02d814506de0f3c008809d1fed004e00080030c32016c00585a3000e04e4007834900120034002828f028a0f3c008803b064a058a008c1a31f1e) (ReplayFast.packedGroup 0 0x1c70e8009004600340038001000a002c1a48139001e000c2d18013051e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33933 : (runProg 6 (evenMask 217) (s33933,get4 s33933 0) p33933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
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
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h8 h64 h80 h84 h93 h108 h116 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s33933 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4448 u114 114),Z7699,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5372 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1900,Z5992,Z1900,Z1900⟩,⟨(R u57 Z3022 57),Z6863,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4789,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u56 56),(R Z5499 u115 115),(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R Z1204 u20 20) u23 23) u56 56)⟩,⟨(R u121 Z2123 121),Z6240,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3454,Z6996,Z3454,Z3454⟩⟩,⟨⟨Z523,(R Z4935 u124 124),Z523,Z523⟩,⟨Z1395,(R Z5619 u114 114),Z1395,Z1395⟩,⟨(R (R Z2319 u46 46) u61 61),Z6494,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3708,(R Z7167 u108 108),Z3708,Z3708⟩⟩,⟨⟨Z686,(R Z5248 u100 100),Z686,Z686⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5766 u124 124),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2637 u52 52),Z6728,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R Z4002 u100 100),(R Z7428 u80 80),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4564,Z7741,(R u65 Z34 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R Z5410 u115 115) u124 124),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6032,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z3199 126),Z6890,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4813 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R (R Z5521 u93 93) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,(R Z6300 u80 80),Z2187,Z2187⟩,⟨Z3517,Z7043,Z3517,Z3517⟩⟩,⟨⟨Z552,Z4980,Z552,Z552⟩,⟨(R u84 Z1425 84),(R (R Z5646 u115 115) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2391 126),Z6544,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3757,Z7248,Z3757,Z3757⟩⟩,⟨⟨(R Z754 u80 80),(R Z5291 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1706,(R (R Z5806 u114 114) u127 127),Z1706,Z1706⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6757,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z4086,(R (R Z7464 u80 80) u108 108),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4670 u127 127),(R Z7799 u108 108),(R u65 Z71 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5432,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1975,Z6100,Z1975,Z1975⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6921,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z459,(R (R Z4847 u100 100) u124 124),Z459,Z459⟩,⟨Z1331,(R (R Z5565 u93 93) u127 127),Z1331,Z1331⟩,⟨(R Z2236 u108 108),Z6350,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3574,(R Z7068 u80 80),Z3574,Z3574⟩⟩,⟨⟨Z574,(R Z5019 u124 124),Z574,Z574⟩,⟨(R u126 Z1544 126),(R (R Z5685 u100 100) u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2450 u127 127),Z6606,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3821,(R Z7297 u80 80),Z3821,Z3821⟩⟩,⟨⟨(R u65 Z849 65),Z5320,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,(R (R Z5842 u114 114) u127 127),Z1768,Z1768⟩,⟨(R u120 Z2920 120),(R (R Z6789 u80 80) u108 108),(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨(R Z4248 u124 124),(R Z7518 u108 108),(R Z4248 u124 124),(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨Z267,Z4741,Z267,Z267⟩,⟨Z1126,(R Z5459 u115 115),Z1126,Z1126⟩,⟨(R u120 Z2059 120),Z6184,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3341,Z6954,Z3341,Z3341⟩⟩,⟨⟨Z484,(R Z4874 u124 124),Z484,Z484⟩,⟨Z1370,(R (R Z5596 u100 100) u124 124),Z1370,Z1370⟩,⟨Z2253,Z6418,Z2253,Z2253⟩,⟨Z3619,(R Z7114 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z638,(R Z5206 u124 124),Z638,Z638⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5724 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2507,(R Z6674 u108 108),Z2507,Z2507⟩,⟨Z3863,Z7354,Z3863,Z3863⟩⟩,⟨⟨Z917,Z5345,Z917,Z917⟩,⟨Z1831,Z5956,Z1831,Z1831⟩,⟨(R u121 Z2955 121),Z6839,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4368 u127 127),Z7643,(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4468 u127 127),Z7707,(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5376 u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1908,Z6002,Z1908,Z1908⟩,⟨(R u57 Z3032 57),Z6869,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u8 (R u7 Z335 7) 8),(R Z4794 u115 115),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5505 u127 127),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2136,Z6256,Z2136,Z2136⟩,⟨Z3469,(R Z7005 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z535,(R Z4946 u114 114),Z535,Z535⟩,⟨Z1401,(R Z5630 u124 124),Z1401,Z1401⟩,⟨Z2342,Z6506,Z2342,Z2342⟩,⟨Z3715,(R Z7192 u80 80),Z3715,Z3715⟩⟩,⟨⟨(R Z699 u80 80),Z5258,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1663 1),(R Z5773 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6738,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4022,(R Z7438 u80 80),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4588 u127 127),Z7751,(R u1 Z40 1)⟩,⟨Z1062,(R (R Z5417 u124 124) u127 127),Z1062,Z1062⟩,⟨Z1954,(R Z6042 u80 80),Z1954,Z1954⟩,⟨(R u126 Z3207 126),Z6895,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4826 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,(R Z6312 u80 80),Z2196,Z2196⟩,⟨Z3524,(R Z7049 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z556,(R Z4989 u124 124),Z556,Z556⟩,⟨Z1432,(R (R Z5661 u100 100) u124 124),Z1432,Z1432⟩,⟨Z2402,Z6552,Z2402,Z2402⟩,⟨Z3778,(R Z7261 u108 108),Z3778,Z3778⟩⟩,⟨⟨Z774,(R (R Z5302 u114 114) u127 127),Z774,Z774⟩,⟨Z1724,(R (R Z5816 u124 124) u127 127),Z1724,Z1724⟩,⟨Z2836,(R Z6764 u80 80),Z2836,Z2836⟩,⟨(R Z4100 u114 114),(R Z7474 u80 80),(R Z4100 u114 114),(R Z4100 u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4704 u115 115) u124 124),(R Z7823 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z5436,Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z6114,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3318,(R Z6928 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z469,(R Z4858 u127 127),Z469,Z469⟩,⟨Z1339,(R (R (R Z5576 u93 93) u114 114) u127 127),Z1339,Z1339⟩,⟨(R Z2240 u108 108),Z6360,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3586,(R Z7073 u80 80),Z3586,Z3586⟩⟩,⟨⟨(R Z593 u80 80),(R Z5034 u124 124),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1553,(R (R Z5692 u100 100) u127 127),Z1553,Z1553⟩,⟨Z2454,(R Z6616 u108 108),Z2454,Z2454⟩,⟨Z3833,(R (R Z7303 u80 80) u108 108),Z3833,Z3833⟩⟩,⟨⟨Z864,(R Z5325 u124 124),Z864,Z864⟩,⟨(R Z1813 u100 100),(R Z5849 u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z2940 57),(R Z6802 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4264,Z7531,Z4264,Z4264⟩⟩⟩,⟨⟨⟨Z293,(R Z4749 u124 124),Z293,Z293⟩,⟨(R u71 Z1161 71),(R Z5468 u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6200,Z2083,Z2083⟩,⟨Z3418,Z6972,Z3418,Z3418⟩⟩,⟨⟨Z488,(R Z4881 u124 124),Z488,Z488⟩,⟨Z1379,Z5601,Z1379,Z1379⟩,⟨Z2257,Z6440,Z2257,Z2257⟩,⟨Z3656,Z7129,Z3656,Z3656⟩⟩,⟨⟨(R Z650 u93 93),(R Z5220 u124 124),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1611,(R Z5736 u124 124),Z1611,Z1611⟩,⟨(R u57 Z2518 57),Z6713,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3875,(R Z7358 u108 108),Z3875,Z3875⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5350 u124 124),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R Z1842 u52 52),Z5964,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2959 121),Z6843,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4384 u93 93),Z7654,(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4508 u100 100) u124 124),(R Z7714 u108 108),(R u65 Z26 65)⟩,⟨(R u84 Z1013 84),(R Z5388 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1919,Z6010,Z1919,Z1919⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z6874 u108 108),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R u8 (R u7 Z339 7) 8),(R Z4799 u93 93),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u120 Z1223 120),(R Z5512 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6268,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3488,Z7013,Z3488,Z3488⟩⟩,⟨⟨Z543,(R Z4951 u127 127),Z543,Z543⟩,⟨Z1410,(R Z5636 u124 124),Z1410,Z1410⟩,⟨Z2347,Z6516,Z2347,Z2347⟩,⟨Z3722,Z7203,Z3722,Z3722⟩⟩,⟨⟨Z703,(R Z5271 u114 114),Z703,Z703⟩,⟨(R u65 Z1692 65),(R (R Z5782 u115 115) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2766,Z6743,Z2766,Z2766⟩,⟨(R Z4044 u124 124),(R Z7447 u80 80),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4614 u124 124),(R Z7759 u108 108),(R u65 Z63 65)⟩,⟨(R Z1074 u93 93),(R Z5422 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1963,Z6060,Z1963,Z1963⟩,⟨(R u64 Z3219 64),Z6905,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4832 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R (R Z5545 u93 93) u114 114),Z1302,Z1302⟩,⟨Z2210,(R Z6324 u80 80),Z2210,Z2210⟩,⟨Z3545,Z7057,Z3545,Z3545⟩⟩,⟨⟨Z560,(R (R Z5001 u100 100) u127 127),Z560,Z560⟩,⟨Z1461,(R (R Z5666 u100 100) u114 114),Z1461,Z1461⟩,⟨(R (R Z2425 u15 15) u39 39),Z6572,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3784,Z7273,Z3784,Z3784⟩⟩,⟨⟨Z811,(R Z5308 u124 124),Z811,Z811⟩,⟨Z1756,(R (R Z5827 u114 114) u127 127),Z1756,Z1756⟩,⟨(R u120 Z2854 120),(R Z6775 u108 108),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z4192,Z7502,Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z4720 u127 127),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1113,(R Z5441 u124 124),Z1113,Z1113⟩,⟨(R u71 Z2019 71),Z6136,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,(R Z6937 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z476,(R Z4862 u114 114),Z476,Z476⟩,⟨Z1347,(R (R Z5582 u93 93) u124 124),Z1347,Z1347⟩,⟨Z2245,Z6374,Z2245,Z2245⟩,⟨Z3594,(R (R Z7078 u80 80) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5045 u114 114) u124 124),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1566,(R (R (R Z5701 u100 100) u115 115) u127 127),Z1566,Z1566⟩,⟨Z2472,Z6632,Z2472,Z2472⟩,⟨Z3840,Z7313,Z3840,Z3840⟩⟩,⟨⟨(R Z885 u20 20),(R Z5331 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1817 u115 115),(R (R Z5858 u114 114) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u57 Z2947 57),Z6818,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4308 u124 124),Z7578,(R Z4308 u124 124),(R Z4308 u124 124)⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),Z4775,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u71 Z1169 71),(R Z5480 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),Z6210,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3428,Z6984,Z3428,Z3428⟩⟩,⟨⟨Z492,(R (R Z4892 u114 114) u124 124),Z492,Z492⟩,⟨Z1387,(R Z5607 u127 127),Z1387,Z1387⟩,⟨Z2261,Z6456,Z2261,Z2261⟩,⟨Z3666,Z7137,Z3666,Z3666⟩⟩,⟨⟨Z654,(R (R Z5234 u93 93) u127 127),Z654,Z654⟩,⟨(R u64 Z1616 64),(R (R Z5745 u115 115) u124 124),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6717,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3974,(R Z7384 u108 108),Z3974,Z3974⟩⟩,⟨⟨(R u84 Z997 84),(R Z5354 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1879,Z5974,Z1879,Z1879⟩,⟨(R u121 Z2963 121),Z6850,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4396 u93 93),Z7673,(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4552 u127 127),(R Z7727 u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z1017 84),(R Z5401 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1923,Z6018,Z1923,Z1923⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6885,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u8 (R u7 Z343 7) 8),Z4804,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u57 Z1242 57),(R (R Z5516 u93 93) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,Z6284,Z2180,Z2180⟩,⟨Z3501,(R Z7031 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z548,(R Z4965 u127 127),Z548,Z548⟩,⟨(R Z1420 u20 20),(R (R Z5641 u114 114) u124 124),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u126 Z2384 126),Z6534,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3738,Z7227,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z746 71),(R Z5283 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5795 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2771,Z6753,Z2771,Z2771⟩,⟨(R Z4068 u93 93),(R Z7455 u80 80),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4650 u114 114),Z7777,(R u65 Z67 65)⟩,⟨Z1079,(R (R Z5426 u93 93) u115 115),Z1079,Z1079⟩,⟨Z1971,Z6076,Z1971,Z1971⟩,⟨(R Z3237 u61 61),(R Z6917 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z443,(R Z4837 u127 127),Z443,Z443⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5558 u93 93) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2215,(R (R Z6334 u80 80) u108 108),Z2215,Z2215⟩,⟨Z3568,Z7061,Z3568,Z3568⟩⟩,⟨⟨Z564,Z5012,Z564,Z564⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5673 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2432,(R Z6586 u108 108),Z2432,Z2432⟩,⟨Z3801,(R Z7283 u108 108),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z840 65),Z5316,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5833 u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6785 u80 80),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z4220,(R Z7508 u108 108),Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4736,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R (R Z5452 u100 100) u124 124),Z1119,Z1119⟩,⟨Z2030,(R Z6156 u108 108),Z2030,Z2030⟩,⟨Z3327,Z6949,Z3327,Z3327⟩⟩,⟨⟨Z480,Z4868,Z480,Z480⟩,⟨Z1358,(R Z5588 u100 100),Z1358,Z1358⟩,⟨Z2249,Z6398,Z2249,Z2249⟩,⟨Z3609,(R Z7091 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5052 u124 124),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1585,Z5710,Z1585,Z1585⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6652,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3859,Z7340,Z3859,Z3859⟩⟩,⟨⟨(R u84 Z902 84),Z5341,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1823,(R (R Z5865 u115 115) u127 127),Z1823,Z1823⟩,⟨(R u121 Z2951 121),Z6832,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4340,Z7633,Z4340,Z4340⟩⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z4785 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z5492 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z6224,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3445,Z6989,Z3445,Z3445⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z4899 u124 124),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1391,Z5613,Z1391,Z1391⟩,⟨Z2310,Z6472,Z2310,Z2310⟩,⟨Z3675,(R Z7154 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5242 u115 115),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1634,Z5754,Z1634,Z1634⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6723,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3988,(R Z7413 u80 80),Z3988,Z3988⟩⟩,⟨⟨(R u84 Z1001 84),(R (R Z5362 u100 100) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1895 u5 5) u39 39),Z5984,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨Z3018,Z6858,Z3018,Z3018⟩,⟨Z4428,Z7691,Z4428,Z4428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4462 u124 124),(R Z7701 u108 108),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5373,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1902,Z5996,Z1902,Z1902⟩,⟨(R u57 Z3029 57),Z6864,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4790,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),(R (R Z5501 u115 115) u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2125 121),Z6244,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3455,(R Z6997 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z525,(R Z4936 u127 127),Z525,Z525⟩,⟨Z1397,Z5621,Z1397,Z1397⟩,⟨(R (R Z2320 u46 46) u61 61),Z6496,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3710,Z7174,Z3710,Z3710⟩⟩,⟨⟨Z687,(R Z5251 u100 100),Z687,Z687⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5767 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2719,Z6731,Z2719,Z2719⟩,⟨Z4010,(R (R Z7430 u80 80) u108 108),Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z35,(R Z4582 u124 124),(R Z7744 u108 108),Z35⟩,⟨(R (R Z1049 u5 5) u23 23),(R (R Z5411 u115 115) u127 127),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6036,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3204 126),Z6891,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4816 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R (R Z5524 u93 93) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2188 u108 108),(R Z6304 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3519,Z7045,Z3519,Z3519⟩⟩,⟨⟨Z553,Z4982,Z553,Z553⟩,⟨Z1426,(R Z5648 u124 124),Z1426,Z1426⟩,⟨(R u126 Z2393 126),Z6546,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3763,Z7250,Z3763,Z3763⟩⟩,⟨⟨Z770,(R Z5296 u124 124),Z770,Z770⟩,⟨Z1712,(R (R Z5809 u115 115) u124 124),Z1712,Z1712⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6758,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z4088,(R Z7468 u80 80),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4672 u127 127),Z7800,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5433,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1976,Z6106,Z1976,Z1976⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6922,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z461,(R (R Z4848 u100 100) u127 127),Z461,Z461⟩,⟨Z1336,(R (R Z5570 u93 93) u124 124),Z1336,Z1336⟩,⟨(R Z2237 u108 108),Z6352,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3575,(R Z7070 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z575,(R Z5020 u127 127),Z575,Z575⟩,⟨(R u126 Z1545 126),(R (R Z5686 u100 100) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2451 u127 127),Z6608,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3823,(R Z7298 u80 80),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z854 65),(R Z5321 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,(R (R Z5845 u115 115) u124 124),Z1773,Z1773⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6794,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨(R Z4252 u127 127),Z7522,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨Z290,Z4742,Z290,Z290⟩,⟨Z1127,(R Z5462 u124 124),Z1127,Z1127⟩,⟨(R u120 Z2064 120),Z6188,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3353,(R Z6955 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z485,(R Z4875 u127 127),Z485,Z485⟩,⟨Z1372,(R (R Z5597 u100 100) u127 127),Z1372,Z1372⟩,⟨Z2254,Z6428,Z2254,Z2254⟩,⟨Z3620,Z7120,Z3620,Z3620⟩⟩,⟨⟨(R Z646 u93 93),(R Z5207 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1604 u127 127),(R Z5730 u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2509 57),Z6680,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3864,Z7355,Z3864,Z3864⟩⟩,⟨⟨Z932,(R Z5346 u114 114),Z932,Z932⟩,⟨Z1833,Z5958,Z1833,Z1833⟩,⟨(R u121 Z2956 121),Z6840,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4370 u93 93),Z7646,(R Z4370 u93 93),(R Z4370 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4478 u100 100),(R Z7708 u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z1010 84),(R Z5377 u115 115),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1909,Z6004,Z1909,Z1909⟩,⟨(R u57 Z3033 57),(R Z6870 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u8 (R u7 Z336 7) 8),Z4795,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u120 Z1217 120),(R (R Z5508 u124 124) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2138,Z6260,Z2138,Z2138⟩,⟨Z3470,Z7009,Z3470,Z3470⟩⟩,⟨⟨Z538,(R Z4947 u115 115),Z538,Z538⟩,⟨Z1404,(R Z5631 u127 127),Z1404,Z1404⟩,⟨Z2344,Z6508,Z2344,Z2344⟩,⟨Z3716,(R Z7193 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R Z700 u80 80),(R Z5266 u124 124),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u1 Z1666 1),(R (R Z5777 u114 114) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6740,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4028 u114 114),(R (R Z7440 u80 80) u108 108),(R Z4028 u114 114),(R Z4028 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4590,Z7754,(R u1 Z43 1)⟩,⟨(R Z1070 u93 93),(R Z5418 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1957,(R Z6044 u80 80),Z1957,Z1957⟩,⟨(R u126 Z3208 126),(R Z6897 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4827,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u93 93),(R Z5532 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2198,(R Z6316 u80 80),Z2198,Z2198⟩,⟨Z3530,Z7054,Z3530,Z3530⟩⟩,⟨⟨Z557,(R Z4990 u127 127),Z557,Z557⟩,⟨(R u84 Z1434 84),(R (R Z5662 u100 100) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2404,(R Z6554 u108 108),Z2404,Z2404⟩,⟨Z3780,Z7265,Z3780,Z3780⟩⟩,⟨⟨(R u8 Z775 8),(R Z5303 u115 115),(R u8 Z775 8),(R u8 Z775 8)⟩,⟨Z1726,(R Z5821 u124 124),Z1726,Z1726⟩,⟨(R (R (R Z2848 u23 23) u39 39) u56 56),Z6769,(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R (R Z2848 u23 23) u39 39) u56 56)⟩,⟨Z4108,(R (R Z7475 u80 80) u108 108),Z4108,Z4108⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4706 u115 115) u127 127),Z7824,Z141⟩,⟨Z1107,(R Z5437 u114 114),Z1107,Z1107⟩,⟨(R u71 Z2013 71),Z6126,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3319,(R Z6932 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z470,Z4859,Z470,Z470⟩,⟨Z1340,(R (R Z5577 u93 93) u115 115),Z1340,Z1340⟩,⟨Z2241,Z6362,Z2241,Z2241⟩,⟨Z3589,(R Z7074 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5035 u127 127),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1554,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1554,Z1554⟩,⟨Z2459,Z6618,Z2459,Z2459⟩,⟨Z3835,Z7308,Z3835,Z3835⟩⟩,⟨⟨Z873,(R Z5326 u127 127),Z873,Z873⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5852 u124 124) u127 127),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u57 Z2941 57),Z6808,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4276,(R Z7542 u108 108),Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z4750 u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1163 71),(R Z5471 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6202,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3422,Z6975,Z3422,Z3422⟩⟩,⟨⟨Z489,(R Z4882 u127 127),Z489,Z489⟩,⟨Z1384,(R Z5602 u114 114),Z1384,Z1384⟩,⟨Z2258,Z6448,Z2258,Z2258⟩,⟨Z3658,Z7130,Z3658,Z3658⟩⟩,⟨⟨(R Z651 u93 93),(R Z5221 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1612,(R Z5737 u127 127),Z1612,Z1612⟩,⟨(R u57 Z2521 57),Z6714,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3880,Z7362,Z3880,Z3880⟩⟩,⟨⟨(R u84 Z945 84),(R Z5351 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1844 u52 52),Z5968,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2960 121),(R Z6844 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4386 u93 93),(R Z7656 u108 108),(R Z4386 u93 93),(R Z4386 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4510 u100 100) u127 127),Z7718,(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5389 u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1920,Z6012,Z1920,Z1920⟩,⟨(R u64 Z3078 64),Z6875,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u8 (R u7 Z340 7) 8),Z4800,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5513 u93 93),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6272,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3491,Z7015,Z3491,Z3491⟩⟩,⟨⟨Z545,Z4953,Z545,Z545⟩,⟨Z1413,(R Z5637 u127 127),Z1413,Z1413⟩,⟨(R u126 Z2377 126),(R Z6518 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3733,Z7204,Z3733,Z3733⟩⟩,⟨⟨(R Z704 u80 80),(R Z5272 u115 115),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1694 65),(R Z5784 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2767,(R Z6744 u108 108),Z2767,Z2767⟩,⟨Z4056,(R (R Z7449 u80 80) u108 108),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4616 u124 124),Z7769,(R u65 Z64 65)⟩,⟨(R Z1075 u93 93),(R Z5423 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1965,Z6062,Z1965,Z1965⟩,⟨(R u64 Z3220 64),Z6906,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4833 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5549 u93 93) u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2212,(R Z6326 u80 80),Z2212,Z2212⟩,⟨Z3563,Z7058,Z3563,Z3563⟩⟩,⟨⟨Z561,(R Z5006 u114 114),Z561,Z561⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5668 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2428,Z6576,Z2428,Z2428⟩,⟨Z3786,(R Z7274 u108 108),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z814 1),(R Z5309 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5828 u115 115),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u120 Z2855 120),(R Z6779 u80 80),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z4196,Z7505,Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4730 u124 124) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z5442 u127 127),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6138,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3323,(R Z6938 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z477,(R Z4863 u115 115),Z477,Z477⟩,⟨Z1349,(R (R Z5583 u93 93) u127 127),Z1349,Z1349⟩,⟨Z2246,Z6380,Z2246,Z2246⟩,⟨Z3595,Z7083,Z3595,Z3595⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5046 u114 114) u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R (R Z1574 u15 15) u23 23),(R (R Z5703 u100 100) u124 124),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u64 Z2474 64),Z6634,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3841,(R Z7316 u108 108),Z3841,Z3841⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5338 u93 93) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1819,(R (R Z5859 u114 114) u127 127),Z1819,Z1819⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6823,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4316 u93 93),Z7582,(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨Z298,(R Z4782 u124 124),Z298,Z298⟩,⟨(R u71 Z1171 71),Z5484,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z6212,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3437,Z6985,Z3437,Z3437⟩⟩,⟨⟨Z493,(R (R Z4893 u114 114) u127 127),Z493,Z493⟩,⟨Z1388,Z5608,Z1388,Z1388⟩,⟨Z2262,Z6460,Z2262,Z2262⟩,⟨Z3668,Z7145,Z3668,Z3668⟩⟩,⟨⟨Z657,Z5236,Z657,Z657⟩,⟨Z1623,(R (R Z5746 u115 115) u127 127),Z1623,Z1623⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6719,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3976,(R Z7404 u80 80),Z3976,Z3976⟩⟩,⟨⟨(R u84 Z998 84),(R Z5356 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1888,Z5976,Z1888,Z1888⟩,⟨(R u121 Z2964 121),Z6851,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4408 u93 93),(R Z7674 u108 108),(R Z4408 u93 93),(R Z4408 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4554,Z7733,(R u65 Z31 65)⟩,⟨Z1023,(R Z5402 u127 127),Z1023,Z1023⟩,⟨Z1924,Z6020,Z1924,Z1924⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6886 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z4807 u114 114),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u57 Z1248 57),(R Z5517 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u108 108),Z6292,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3503,Z7037,Z3503,Z3503⟩⟩,⟨⟨Z549,(R Z4966 u93 93),Z549,Z549⟩,⟨Z1421,(R (R Z5642 u114 114) u127 127),Z1421,Z1421⟩,⟨(R u126 Z2386 126),Z6536,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3739,(R Z7234 u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z748 71),(R Z5284 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z5800 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6754,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z4072,(R (R Z7457 u80 80) u108 108),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4654 u115 115),(R Z7778 u108 108),(R u65 Z68 65)⟩,⟨Z1082,(R Z5427 u93 93),Z1082,Z1082⟩,⟨Z1972,Z6084,Z1972,Z1972⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6918,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z452,(R Z4839 u100 100),Z452,Z452⟩,⟨Z1320,(R (R Z5561 u93 93) u115 115),Z1320,Z1320⟩,⟨Z2228,(R (R Z6336 u80 80) u108 108),Z2228,Z2228⟩,⟨Z3569,Z7062,Z3569,Z3569⟩⟩,⟨⟨Z565,Z5013,Z565,Z565⟩,⟨(R u126 Z1539 126),(R Z5676 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2434,Z6592,Z2434,Z2434⟩,⟨Z3803,(R Z7293 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z843 65),Z5317,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u114 114),(R Z5834 u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u120 Z2914 120),(R Z6786 u80 80),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z4224,Z7515,Z4224,Z4224⟩⟩⟩,⟨⟨⟨Z247,(R Z4737 u93 93),Z247,Z247⟩,⟨Z1123,(R (R Z5453 u100 100) u127 127),Z1123,Z1123⟩,⟨Z2041,Z6168,Z2041,Z2041⟩,⟨Z3333,Z6951,Z3333,Z3333⟩⟩,⟨⟨Z481,Z4869,Z481,Z481⟩,⟨Z1363,(R Z5589 u100 100),Z1363,Z1363⟩,⟨Z2250,Z6404,Z2250,Z2250⟩,⟨Z3610,Z7107,Z3610,Z3610⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5053 u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R Z1600 u93 93),(R Z5715 u124 124),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6656,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3860,Z7347,Z3860,Z3860⟩⟩,⟨⟨(R u84 Z904 84),Z5342,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1825,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1825,Z1825⟩,⟨(R u121 Z2952 121),Z6833,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4344,Z7636,Z4344,Z4344⟩⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4786,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,(R Z5493 u127 127),Z1177,Z1177⟩,⟨(R u121 Z2117 121),Z6232,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3446,Z6992,Z3446,Z3446⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R Z4900 u127 127),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1392,(R Z5615 u124 124),Z1392,Z1392⟩,⟨Z2313,Z6476,Z2313,Z2313⟩,⟨Z3677,Z7155,Z3677,Z3677⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5243,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1637,Z5757,Z1637,Z1637⟩,⟨Z2632,Z6724,Z2632,Z2632⟩,⟨Z3992,(R Z7417 u80 80),Z3992,Z3992⟩⟩,⟨⟨(R u84 Z1002 84),Z5363,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1897 u5 5) u39 39),Z5986,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u57 Z3019 57),(R Z6859 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4432,(R Z7693 u108 108),Z4432,Z4432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4464 u124 124),Z7705,(R u65 Z20 65)⟩,⟨(R u84 Z1007 84),Z5374,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1903,Z5998,Z1903,Z1903⟩,⟨(R u57 Z3030 57),(R Z6865 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4791,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,(R (R Z5502 u115 115) u127 127),Z1210,Z1210⟩,⟨(R u121 Z2126 121),Z6248,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3456,Z6998,Z3456,Z3456⟩⟩,⟨⟨Z526,Z4937,Z526,Z526⟩,⟨Z1398,(R Z5623 u124 124),Z1398,Z1398⟩,⟨Z2325,Z6500,Z2325,Z2325⟩,⟨Z3712,(R Z7188 u80 80),Z3712,Z3712⟩⟩,⟨⟨Z695,(R (R Z5256 u100 100) u124 124),Z695,Z695⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5768 u114 114),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2735,Z6732,Z2735,Z2735⟩,⟨Z4014,(R Z7434 u80 80),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4584 u124 124),Z7749,(R u1 Z37 1)⟩,⟨Z1053,(R Z5413 u124 124),Z1053,Z1053⟩,⟨(R (R Z1950 u46 46) u54 54),Z6038,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z3205 126),Z6892,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4824 u93 93) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5527 u93 93) u100 100) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R Z6308 u80 80),Z2189,Z2189⟩,⟨Z3521,Z7046,Z3521,Z3521⟩⟩,⟨⟨Z554,(R Z4985 u114 114),Z554,Z554⟩,⟨(R u84 Z1428 84),(R Z5649 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2394 126),Z6548,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3775,Z7251,Z3775,Z3775⟩⟩,⟨⟨Z771,(R Z5297 u127 127),Z771,Z771⟩,⟨Z1715,(R (R Z5810 u115 115) u127 127),Z1715,Z1715⟩,⟨(R u126 Z2818 126),Z6759,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4092,(R Z7469 u80 80),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4688 u114 114) u124 124),(R Z7808 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,Z5434,Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z6108,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6923,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z462,Z4849,Z462,Z462⟩,⟨Z1337,(R (R Z5571 u93 93) u127 127),Z1337,Z1337⟩,⟨(R Z2238 u108 108),Z6356,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3579,(R Z7071 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z580,(R Z5027 u124 124),Z580,Z580⟩,⟨(R u126 Z1546 126),(R (R Z5687 u100 100) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2452 u127 127),Z6610,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3825,(R Z7299 u80 80),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z856 65),(R Z5322 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R Z5846 u115 115) u127 127),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6795,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z4256,Z7524,Z4256,Z4256⟩⟩⟩,⟨⟨⟨Z291,(R Z4745 u114 114),Z291,Z291⟩,⟨Z1128,(R Z5463 u127 127),Z1128,Z1128⟩,⟨(R u120 Z2070 120),Z6192,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3412,Z6956,Z3412,Z3412⟩⟩,⟨⟨Z486,Z4876,Z486,Z486⟩,⟨Z1373,Z5598,Z1373,Z1373⟩,⟨Z2255,Z6432,Z2255,Z2255⟩,⟨Z3649,Z7122,Z3649,Z3649⟩⟩,⟨⟨Z647,Z5209,Z647,Z647⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5732 u114 114),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),Z6688,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3866,Z7356,Z3866,Z3866⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5347 u115 115),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1836,Z5960,Z1836,Z1836⟩,⟨(R u121 Z2957 121),Z6841,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4372 u93 93),(R Z7648 u108 108),(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4486 u100 100),Z7712,(R u65 Z24 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5380 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1911,Z6006,Z1911,Z1911⟩,⟨(R u57 Z3034 57),Z6871,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u8 (R u7 Z337 7) 8),(R Z4797 u124 124),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u84 Z1219 84),(R Z5510 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2151,Z6262,Z2151,Z2151⟩,⟨Z3471,Z7010,Z3471,Z3471⟩⟩,⟨⟨Z540,Z4948,Z540,Z540⟩,⟨Z1406,(R Z5632 u114 114),Z1406,Z1406⟩,⟨Z2345,Z6512,Z2345,Z2345⟩,⟨Z3718,(R Z7196 u80 80),Z3718,Z3718⟩⟩,⟨⟨(R Z701 u80 80),(R Z5267 u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5778 u114 114) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2757,Z6741,Z2757,Z2757⟩,⟨(R Z4030 u115 115),(R Z7444 u80 80),(R Z4030 u115 115),(R Z4030 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4594,(R Z7755 u108 108),(R u1 Z45 1)⟩,⟨Z1072,(R Z5420 u93 93),Z1072,Z1072⟩,⟨Z1961,Z6052,Z1961,Z1961⟩,⟨(R u126 Z3209 126),Z6901,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4829,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R Z5538 u93 93),Z1288,Z1288⟩,⟨Z2206,(R Z6318 u80 80),Z2206,Z2206⟩,⟨Z3531,Z7055,Z3531,Z3531⟩⟩,⟨⟨Z558,(R Z4992 u100 100),Z558,Z558⟩,⟨(R u84 Z1437 84),(R Z5663 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2407,Z6568,Z2407,Z2407⟩,⟨Z3782,Z7267,Z3782,Z3782⟩⟩,⟨⟨Z777,(R (R Z5305 u115 115) u124 124),Z777,Z777⟩,⟨Z1729,(R Z5822 u127 127),Z1729,Z1729⟩,⟨(R (R (R Z2849 u23 23) u39 39) u56 56),Z6772,(R (R (R Z2849 u23 23) u39 39) u56 56),(R (R (R Z2849 u23 23) u39 39) u56 56)⟩,⟨(R Z4116 u124 124),(R Z7478 u80 80),(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4716 u124 124),(R Z7827 u108 108),(R (R Z165 u3 3) u20 20)⟩,⟨Z1108,(R Z5438 u115 115),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6128,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3320,(R Z6934 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z472,Z4860,Z472,Z472⟩,⟨Z1341,(R (R (R Z5579 u93 93) u115 115) u124 124),Z1341,Z1341⟩,⟨Z2243,Z6368,Z2243,Z2243⟩,⟨Z3591,(R Z7075 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5040 u124 124),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1557,(R (R (R Z5697 u100 100) u114 114) u127 127),Z1557,Z1557⟩,⟨Z2461,Z6626,Z2461,Z2461⟩,⟨Z3837,Z7309,Z3837,Z3837⟩⟩,⟨⟨Z882,(R Z5327 u93 93),Z882,Z882⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R (R Z5855 u114 114) u115 115) u124 124),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u57 Z2945 57),Z6812,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4288,(R Z7561 u108 108),Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z4772 u100 100),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u71 Z1165 71),(R Z5472 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z6204,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3425,Z6976,Z3425,Z3425⟩⟩,⟨⟨Z490,(R Z4887 u124 124),Z490,Z490⟩,⟨Z1385,(R Z5603 u115 115),Z1385,Z1385⟩,⟨Z2259,Z6452,Z2259,Z2259⟩,⟨Z3663,Z7132,Z3663,Z3663⟩⟩,⟨⟨Z652,(R Z5231 u93 93),Z652,Z652⟩,⟨Z1614,(R (R Z5741 u114 114) u124 124),Z1614,Z1614⟩,⟨(R u121 Z2550 121),Z6715,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3881,Z7364,Z3881,Z3881⟩⟩,⟨⟨(R u84 Z948 84),(R Z5352 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,(R Z5970 u80 80),Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z6848,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4388 u93 93),Z7661,(R Z4388 u93 93),(R Z4388 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4512 u100 100) u127 127),(R Z7719 u108 108),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5395 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1921,(R Z6014 u108 108),Z1921,Z1921⟩,⟨(R u64 Z3090 64),(R Z6878 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R Z4801 u100 100),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1235,(R Z5514 u93 93),Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),Z6276,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3498,(R Z7018 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z546,Z4955,Z546,Z546⟩,⟨(R Z1415 u20 20),(R (R Z5638 u114 114) u115 115),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u126 Z2380 126),Z6524,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3735,(R Z7211 u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z742 71),(R Z5275 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R (R Z5788 u124 124) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2769,(R Z6749 u80 80),Z2769,Z2769⟩,⟨Z4060,(R Z7453 u80 80),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4644 u124 124),Z7771,(R u65 Z65 65)⟩,⟨Z1076,(R Z5424 u93 93),Z1076,Z1076⟩,⟨Z1966,Z6068,Z1966,Z1966⟩,⟨(R u64 Z3221 64),Z6911,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z436,Z4834,Z436,Z436⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5550 u93 93) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2213,(R Z6328 u80 80),Z2213,Z2213⟩,⟨Z3564,Z7059,Z3564,Z3564⟩⟩,⟨⟨Z562,(R Z5010 u124 124),Z562,Z562⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5670 u100 100) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2429,Z6580,Z2429,Z2429⟩,⟨Z3787,Z7278,Z3787,Z3787⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5312 u124 124) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u100 100),(R (R Z5830 u115 115) u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z6783 u80 80),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,⟨(R Z4200 u93 93),Z7506,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4732 u124 124) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,(R Z5444 u100 100),Z1116,Z1116⟩,⟨(R u71 Z2022 71),Z6142,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3325,(R Z6940 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z478,(R Z4866 u124 124),Z478,Z478⟩,⟨Z1350,(R (R (R Z5586 u93 93) u124 124) u127 127),Z1350,Z1350⟩,⟨Z2247,Z6382,Z2247,Z2247⟩,⟨Z3596,Z7084,Z3596,Z3596⟩⟩,⟨⟨Z599,(R (R Z5049 u115 115) u124 124),Z599,Z599⟩,⟨(R (R Z1579 u15 15) u23 23),(R (R Z5704 u100 100) u127 127),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2482,Z6636,Z2482,Z2482⟩,⟨Z3854,(R Z7328 u108 108),Z3854,Z3854⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5339 u93 93) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1820,(R (R (R Z5862 u114 114) u124 124) u127 127),Z1820,Z1820⟩,⟨(R u121 Z2949 121),(R Z6825 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4320,(R Z7593 u108 108),Z4320,Z4320⟩⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4783 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R Z5486 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),Z6216,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3441,Z6986,Z3441,Z3441⟩⟩,⟨⟨Z503,(R (R Z4896 u115 115) u124 124),Z503,Z503⟩,⟨Z1389,Z5610,Z1389,Z1389⟩,⟨Z2295,Z6468,Z2295,Z2295⟩,⟨Z3671,(R Z7148 u108 108),Z3671,Z3671⟩⟩,⟨⟨Z663,Z5237,Z663,Z663⟩,⟨(R Z1627 u30 30),(R Z5748 u124 124),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6720,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3982,(R Z7405 u80 80),Z3982,Z3982⟩⟩,⟨⟨(R u84 Z999 84),(R (R Z5357 u100 100) u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5978,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6852 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4416 u93 93) u124 124),Z7675,(R (R Z4416 u93 93) u124 124),(R (R Z4416 u93 93) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4558,Z7734,(R u65 Z32 65)⟩,⟨Z1032,(R (R Z5406 u114 114) u124 124),Z1032,Z1032⟩,⟨Z1931,Z6026,Z1931,Z1931⟩,⟨(R u126 Z3197 126),Z6887,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,(R Z4811 u124 124),Z387,Z387⟩,⟨(R u57 Z1253 57),(R (R Z5519 u93 93) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2185 u108 108),(R Z6294 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3505,(R Z7038 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z550,(R Z4969 u93 93),Z550,Z550⟩,⟨(R u84 Z1422 84),(R Z5643 u115 115),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2388 126),Z6538,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3741,Z7242,Z3741,Z3741⟩⟩,⟨⟨(R u71 Z749 71),Z5288,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z5801 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2806 126),Z6755,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4082,(R Z7461 u80 80),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4666 u124 124),(R Z7787 u108 108),(R u65 Z69 65)⟩,⟨Z1088,(R (R Z5429 u93 93) u124 124),Z1088,Z1088⟩,⟨Z1973,(R Z6086 u108 108),Z1973,Z1973⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6919,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z453,(R Z4840 u100 100),Z453,Z453⟩,⟨Z1322,(R Z5562 u93 93),Z1322,Z1322⟩,⟨Z2233,(R Z6340 u80 80),Z2233,Z2233⟩,⟨Z3570,(R Z7064 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z566,(R Z5015 u114 114),Z566,Z566⟩,⟨(R u126 Z1541 126),(R (R Z5678 u100 100) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2440,Z6600,Z2440,Z2440⟩,⟨Z3805,(R Z7295 u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z845 65),Z5318,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5837 u124 124) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6787 u80 80),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z4228,Z7516,Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u8 Z259 8),Z4738,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1124,Z5454,Z1124,Z1124⟩,⟨(R u8 Z2043 8),Z6172,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z3337,Z6952,Z3337,Z3337⟩⟩,⟨⟨Z482,(R Z4870 u114 114),Z482,Z482⟩,⟨Z1364,(R Z5591 u100 100),Z1364,Z1364⟩,⟨Z2251,Z6408,Z2251,Z2251⟩,⟨Z3612,Z7108,Z3612,Z3612⟩⟩,⟨⟨Z629,(R (R Z5056 u124 124) u127 127),Z629,Z629⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5716 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6664,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨Z3861,(R Z7349 u108 108),Z3861,Z3861⟩⟩,⟨⟨Z907,Z5343,Z907,Z907⟩,⟨Z1827,(R (R Z5871 u124 124) u127 127),Z1827,Z1827⟩,⟨(R u121 Z2953 121),Z6834,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4356,Z7637,Z4356,Z4356⟩⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4787 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R (R Z5497 u114 114) u124 124),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z6234 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3451,Z6994,Z3451,Z3451⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z4903 u124 124) u127 127),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1393,(R Z5616 u127 127),Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z6484,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3679,(R Z7159 u108 108),Z3679,Z3679⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5245 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1654 u128 128),(R Z5759 u124 124),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2634 u52 52),Z6725,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R Z3996 u93 93),(R (R Z7419 u80 80) u108 108),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5367 u114 114),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1898,Z5988,Z1898,Z1898⟩,⟨(R u57 Z3020 57),Z6860,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4440,Z7697,Z4440,Z4440⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4466 u127 127),Z7706,(R u65 Z21 65)⟩,⟨(R u84 Z1008 84),Z5375,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1905,Z6000,Z1905,Z1905⟩,⟨(R u57 Z3031 57),Z6866,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4793 u114 114),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u120 Z1212 120),(R Z5504 u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2128 121),Z6252,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3458,Z7001,Z3458,Z3458⟩⟩,⟨⟨Z529,Z4944,Z529,Z529⟩,⟨Z1400,(R Z5624 u127 127),Z1400,Z1400⟩,⟨Z2334,Z6502,Z2334,Z2334⟩,⟨Z3713,(R Z7190 u80 80),Z3713,Z3713⟩⟩,⟨⟨Z696,(R (R Z5257 u100 100) u127 127),Z696,Z696⟩,⟨Z1659,(R Z5772 u124 124),Z1659,Z1659⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6733 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4020,(R Z7437 u80 80),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4586 u127 127),(R Z7750 u108 108),(R u1 Z38 1)⟩,⟨Z1056,(R Z5414 u127 127),Z1056,Z1056⟩,⟨Z1951,Z6040,Z1951,Z1951⟩,⟨(R u126 Z3206 126),Z6894,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4825 u93 93) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,(R Z6310 u80 80),Z2194,Z2194⟩,⟨Z3522,Z7047,Z3522,Z3522⟩⟩,⟨⟨Z555,(R Z4986 u115 115),Z555,Z555⟩,⟨(R u84 Z1431 84),(R (R Z5652 u124 124) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,Z6550,Z2401,Z2401⟩,⟨Z3776,(R Z7253 u108 108),Z3776,Z3776⟩⟩,⟨⟨(R u8 Z772 8),(R (R Z5301 u114 114) u124 124),(R u8 Z772 8),(R u8 Z772 8)⟩,⟨Z1723,(R Z5812 u124 124),Z1723,Z1723⟩,⟨Z2825,(R Z6760 u108 108),Z2825,Z2825⟩,⟨Z4096,(R (R Z7470 u80 80) u108 108),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4692 u114 114) u127 127),(R Z7812 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1104,Z5435,Z1104,Z1104⟩,⟨(R u71 Z2010 71),(R Z6112 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3317,Z6924,Z3317,Z3317⟩⟩,⟨⟨Z467,(R Z4857 u124 124),Z467,Z467⟩,⟨Z1338,(R (R (R Z5575 u93 93) u114 114) u124 124),Z1338,Z1338⟩,⟨(R Z2239 u108 108),Z6358,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3581,(R Z7072 u80 80),Z3581,Z3581⟩⟩,⟨⟨Z586,(R Z5028 u127 127),Z586,Z586⟩,⟨(R Z1547 u93 93),(R (R Z5691 u100 100) u124 124),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2453 u127 127),(R Z6614 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3830,(R Z7301 u80 80),Z3830,Z3830⟩⟩,⟨⟨Z859,Z5323,Z859,Z859⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5848 u124 124),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u57 Z2939 57),Z6796,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4260 u93 93),Z7526,(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨Z292,(R Z4746 u115 115),Z292,Z292⟩,⟨(R u71 Z1158 71),Z5466,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2078 u72 72) u100 100),Z6194,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨Z3413,(R Z6967 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z487,Z4879,Z487,Z487⟩,⟨Z1375,Z5599,Z1375,Z1375⟩,⟨Z2256,(R Z6434 u108 108),Z2256,Z2256⟩,⟨Z3653,(R Z7124 u108 108),Z3653,Z3653⟩⟩,⟨⟨(R Z649 u93 93),Z5218,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1606,(R Z5733 u115 115),Z1606,Z1606⟩,⟨(R u57 Z2515 57),Z6708,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3868,Z7357,Z3868,Z3868⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5348,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z1839 u52 52),Z5962,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2958 121),Z6842,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4382 u93 93),Z7652,(R Z4382 u93 93),(R Z4382 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4506 u100 100) u124 124),Z7713,(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5381 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1914,Z6008,Z1914,Z1914⟩,⟨(R u121 Z3060 121),Z6873,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u8 (R u7 Z338 7) 8),(R Z4798 u127 127),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5511 u93 93),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6264,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3473,(R Z7012 u108 108),Z3473,Z3473⟩⟩,⟨⟨Z541,(R Z4950 u124 124),Z541,Z541⟩,⟨Z1407,(R Z5633 u115 115),Z1407,Z1407⟩,⟨Z2346,Z6514,Z2346,Z2346⟩,⟨Z3719,(R (R Z7198 u80 80) u108 108),Z3719,Z3719⟩⟩,⟨⟨(R Z702 u80 80),Z5270,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1689 65),(R (R Z5781 u115 115) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2761,Z6742,Z2761,Z2761⟩,⟨(R Z4042 u124 124),(R Z7446 u80 80),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4602 u115 115),Z7756,(R u65 Z62 65)⟩,⟨(R Z1073 u93 93),(R Z5421 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1962,Z6056,Z1962,Z1962⟩,⟨(R (R u126 Z3210 126) u128 128),Z6903,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4831,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1290,(R (R Z5540 u93 93) u124 124),Z1290,Z1290⟩,⟨Z2207,(R Z6320 u80 80),Z2207,Z2207⟩,⟨Z3534,Z7056,Z3534,Z3534⟩⟩,⟨⟨Z559,(R (R Z5000 u100 100) u124 124),Z559,Z559⟩,⟨(R Z1443 u124 124),(R Z5665 u100 100),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2413,Z6570,Z2413,Z2413⟩,⟨Z3783,(R Z7268 u108 108),Z3783,Z3783⟩⟩,⟨⟨(R Z781 u15 15),(R (R Z5306 u115 115) u127 127),(R Z781 u15 15),(R Z781 u15 15)⟩,⟨Z1743,(R (R Z5826 u114 114) u124 124),Z1743,Z1743⟩,⟨(R (R Z2851 u23 23) u39 39),Z6773,(R (R Z2851 u23 23) u39 39),(R (R Z2851 u23 23) u39 39)⟩,⟨(R Z4120 u127 127),(R (R Z7479 u80 80) u108 108),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4718 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1110,Z5439,Z1110,Z1110⟩,⟨(R u71 Z2018 71),Z6130,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,(R Z6936 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z473,Z4861,Z473,Z473⟩,⟨Z1346,(R (R (R Z5580 u93 93) u115 115) u127 127),Z1346,Z1346⟩,⟨Z2244,Z6370,Z2244,Z2244⟩,⟨Z3593,(R Z7076 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R Z596 u108 108),(R Z5041 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1560,(R (R (R Z5700 u100 100) u115 115) u124 124),Z1560,Z1560⟩,⟨Z2463,Z6628,Z2463,Z2463⟩,⟨Z3839,Z7310,Z3839,Z3839⟩⟩,⟨⟨Z884,(R Z5330 u93 93),Z884,Z884⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R (R Z5856 u114 114) u115 115) u127 127),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u57 Z2946 57),(R Z6814 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4292 u114 114),(R Z7574 u108 108),(R Z4292 u114 114),(R Z4292 u114 114)⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4774,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u71 Z1167 71),(R Z5479 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z6208,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3427,(R Z6978 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z491,(R Z4888 u127 127),Z491,Z491⟩,⟨Z1386,(R Z5606 u124 124),Z1386,Z1386⟩,⟨Z2260,Z6454,Z2260,Z2260⟩,⟨Z3665,(R Z7133 u108 108),Z3665,Z3665⟩⟩,⟨⟨Z653,(R (R Z5233 u93 93) u124 124),Z653,Z653⟩,⟨(R u64 Z1615 64),(R (R Z5742 u114 114) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2551 121),(R Z6716 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3884,(R Z7366 u108 108),Z3884,Z3884⟩⟩,⟨⟨(R Z969 u115 115),(R Z5353 u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1876,(R Z5972 u80 80),Z1876,Z1876⟩,⟨(R u121 Z2962 121),Z6849,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4392 u93 93),(R Z7663 u108 108),(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4548 u124 124),(R Z7723 u108 108),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5396 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1922,(R Z6016 u108 108),Z1922,Z1922⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6880 u108 108),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z4803,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u57 Z1239 57),(R (R Z5515 u93 93) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,(R Z6280 u108 108),Z2171,Z2171⟩,⟨Z3500,Z7024,Z3500,Z3500⟩⟩,⟨⟨Z547,(R Z4964 u124 124),Z547,Z547⟩,⟨(R Z1419 u20 20),(R Z5639 u114 114),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u126 Z2382 126),Z6532,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3737,(R Z7223 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z745 71),(R Z5276 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5794 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2770,Z6750,Z2770,Z2770⟩,⟨Z4064,(R Z7454 u80 80),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4648 u127 127),(R Z7772 u108 108),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5425 u93 93) u114 114),Z1077,Z1077⟩,⟨Z1968,Z6070,Z1968,Z1968⟩,⟨Z3231,(R Z6913 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z440,(R Z4836 u124 124),Z440,Z440⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5557 u93 93) u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2214,(R Z6332 u80 80),Z2214,Z2214⟩,⟨Z3566,Z7060,Z3566,Z3566⟩⟩,⟨⟨Z563,(R Z5011 u127 127),Z563,Z563⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5671 u100 100) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2431,Z6584,Z2431,Z2431⟩,⟨Z3789,(R Z7279 u108 108),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z823 1),Z5314,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5831 u115 115) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6784 u80 80),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z4216,Z7507,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4735,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z5447 u100 100),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z6154 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,(R (R Z6942 u80 80) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z479,(R Z4867 u127 127),Z479,Z479⟩,⟨Z1351,(R Z5587 u100 100),Z1351,Z1351⟩,⟨Z2248,(R Z6386 u108 108),Z2248,Z2248⟩,⟨Z3608,Z7085,Z3608,Z3608⟩⟩,⟨⟨Z609,(R (R Z5050 u115 115) u127 127),Z609,Z609⟩,⟨Z1584,(R (R (R Z5707 u100 100) u124 124) u127 127),Z1584,Z1584⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6638 u108 108),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3858,Z7337,Z3858,Z3858⟩⟩,⟨⟨(R u84 Z901 84),(R Z5340 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1822,(R (R Z5864 u115 115) u124 124),Z1822,Z1822⟩,⟨(R u121 Z2950 121),Z6831,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4332,(R Z7601 u108 108),Z4332,Z4332⟩⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4784,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5487 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),(R Z6220 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3443,(R Z6988 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z4897 u115 115) u127 127),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1390,(R Z5611 u114 114),Z1390,Z1390⟩,⟨Z2308,Z6470,Z2308,Z2308⟩,⟨Z3674,Z7153,Z3674,Z3674⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5238,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1633,(R (R Z5752 u124 124) u127 127),Z1633,Z1633⟩,⟨(R (R Z2585 u54 54) u58 58),Z6721,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3984,(R (R Z7407 u80 80) u108 108),Z3984,Z3984⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5361 u100 100) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1894 u5 5) u39 39),Z5980,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6856,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R (R Z4420 u93 93) u127 127),Z7690,(R (R Z4420 u93 93) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4562,(R Z7737 u108 108),(R u65 Z33 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R Z5407 u114 114) u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6028,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z3198 126),Z6889,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4812 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R (R Z5520 u93 93) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2186 u108 108),(R Z6296 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3506,Z7041,Z3506,Z3506⟩⟩,⟨⟨Z551,(R (R Z4977 u93 93) u124 124),Z551,Z551⟩,⟨Z1423,(R (R Z5645 u115 115) u124 124),Z1423,Z1423⟩,⟨(R u126 Z2390 126),Z6542,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3756,(R Z7244 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z751 71),(R Z5290 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R (R Z5805 u114 114) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2807 126),Z6756,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4084,(R Z7462 u80 80),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4668 u124 124),Z7798,(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5430 u93 93) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1974,Z6092,Z1974,Z1974⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6920,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z456,(R Z4842 u100 100),Z456,Z456⟩,⟨Z1326,(R (R Z5564 u93 93) u124 124),Z1326,Z1326⟩,⟨Z2234,(R Z6348 u80 80),Z2234,Z2234⟩,⟨Z3572,Z7067,Z3572,Z3572⟩⟩,⟨⟨Z571,(R Z5016 u115 115),Z571,Z571⟩,⟨(R u126 Z1542 126),(R (R Z5679 u100 100) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2448 u127 127),Z6602,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3806,(R Z7296 u80 80),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z847 65),Z5319,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R (R Z5841 u114 114) u124 124),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6788 u80 80),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z4240,Z7517,Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),(R Z4739 u100 100),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1125,Z5457,Z1125,Z1125⟩,⟨Z2058,(R Z6176 u80 80),Z2058,Z2058⟩,⟨Z3339,Z6953,Z3339,Z3339⟩⟩,⟨⟨Z483,(R Z4871 u115 115),Z483,Z483⟩,⟨Z1365,(R (R Z5592 u100 100) u114 114),Z1365,Z1365⟩,⟨Z2252,Z6416,Z2252,Z2252⟩,⟨Z3613,Z7112,Z3613,Z3613⟩⟩,⟨⟨Z632,Z5199,Z632,Z632⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5723 u124 124),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z6672,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,⟨Z3862,Z7353,Z3862,Z3862⟩⟩,⟨⟨(R Z915 u114 114),Z5344,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1829,Z5954,Z1829,Z1829⟩,⟨(R u121 Z2954 121),(R Z6835 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4364 u124 124),(R Z7639 u108 108),(R Z4364 u124 124),(R Z4364 u124 124)⟩⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4788,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u8 Z1196 8),(R (R Z5498 u114 114) u127 127),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u121 Z2121 121),(R Z6236 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3452,Z6995,Z3452,Z3452⟩⟩,⟨⟨Z522,(R Z4923 u93 93),Z522,Z522⟩,⟨Z1394,Z5618,Z1394,Z1394⟩,⟨(R (R Z2318 u46 46) u61 61),Z6492,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3707,(R Z7163 u108 108),Z3707,Z3707⟩⟩,⟨⟨Z683,(R Z5246 u127 127),Z683,Z683⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5760 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2635 u52 52),(R Z6727 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z4000,(R Z7424 u80 80),Z4000,Z4000⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5371 u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1899,Z5990,Z1899,Z1899⟩,⟨(R u57 Z3021 57),Z6862,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4444,Z7698,Z4444,Z4444⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33933 ok33933)
