import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s20920 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100063074762792) (lf 155653) (lf 155653)) (node (lf 1387137825643986964) (lf 1130484879725854732) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558295504352788506) (lf 107756703186970) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440955)) (node (node (lf 112161730035853) (lf 1144013269855240244) (lf 112161730035853) (lf 112161730035853)) (node (lf 1613893) (lf 1130514568150859812) (lf 1613893) (lf 1613893)) (node (lf 13208400238163494748198) (lf 7969930297422576746566) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3416479)) (node (node (lf 11208532131) (lf 8634031091878768312378) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 882780298318970888) (lf 14564335817) (lf 14564335817)) (lf 1666396739890462770) (lf 109964048269376)) (node (node (lf 1053944578930204834) (lf 8265105231896812109908) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6107586627) (lf 936825693675978764) (lf 6107586627) (lf 6107586627)) (lf 3162371) (lf 139653681234026))) (node (node (node (lf 1089541) (lf 1117002666804314152) (lf 1089541) (lf 1089541)) (node (lf 135252279746738) (lf 137998641659924) (lf 135252279746738) (lf 135252279746738)) (node (lf 17114603735) (lf 891803990382395424) (lf 17114603735) (lf 17114603735)) (lf 3195211)) (node (node (lf 1812127763) (lf 9150449851752004452406) (lf 1812127763) (lf 1812127763)) (node (lf 125907571875973) (lf 1130534359763107882) (lf 125907571875973) (lf 125907571875973)) (lf 136354878750920) (lf 139648446742556)) (node (node (lf 55528088969221) (lf 9371999934020294885434) (lf 55528088969221) (lf 55528088969221)) (node (lf 128656552321218) (lf 7231916385199915925512) (lf 128656552321218) (lf 128656552321218)) (lf 2007253) (lf 136352864600136)) (node (node (lf 130303739076749) (lf 981902374027870294) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522401300) (lf 747678904554307604) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293453) (lf 8486313007608072929308))) (node (node (node (lf 11074183301) (lf 126451354222632) (lf 11074183301) (lf 11074183301)) (node (lf 1414162721943142426) (lf 16844832790) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 7674737337554715590692) (lf 7181475939) (lf 7181475939)) (lf 3318163)) (node (node (lf 954862087049461892) (lf 9371909859828724056118) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 118210990497987) (lf 1130534362313244752) (lf 118210990497987) (lf 118210990497987)) (lf 15906676941) (lf 128654404042796)) (node (node (lf 88858040197222780681601030) (lf 1035933474928508992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323589) (lf 7969903241739952013320) (lf 130306155323589) (lf 130306155323589)) (lf 17114783927) (lf 136353669906516)) (node (node (lf 35737416605737) (lf 9150612004428334268512) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564384967) (lf 7305649324896429572116) (lf 14564384967) (lf 14564384967)) (lf 3211553) (lf 9371810766343270563868))) (node (node (node (lf 13422895236) (lf 9150449846254446313516) (lf 13422895236) (lf 13422895236)) (node (lf 4362592289) (lf 138004682096666) (lf 4362592289) (lf 4362592289)) (node (lf 195719848542276) (lf 1071950177185021994) (lf 195719848542276) (lf 195719848542276)) (lf 3285391)) (node (node (lf 15944730714125) (lf 9371999931821271629878) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 666607515802435592) (lf 44535120437257) (lf 44535120437257)) (lf 140203773485287) (lf 119858981978166)) (node (node (lf 10920724719606218145828) (lf 9150593976835685220424) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7449731143) (lf 8781316788803793485836) (lf 7449731143) (lf 7449731143)) (lf 1941725) (lf 126458870415456)) (node (node (lf 3959857203) (lf 137997836271624) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987498056) (lf 7674737328758622568468) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3440941) (lf 1008892085954936860)))) (node (node (node (node (lf 548875) (lf 954865381221548072) (lf 548875) (lf 548875)) (node (lf 101716973625493) (lf 1130493675819008012) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853205) (lf 882795691481792538) (lf 14832853205) (lf 14832853205)) (lf 3277119)) (node (node (lf 9961593105863934033926) (lf 7527109351664846848054) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 55531042086981) (lf 137999849865254) (lf 55531042086981) (lf 55531042086981)) (lf 16577847527) (lf 123152819290123)) (node (node (lf 11476983971) (lf 963872582355566650) (lf 11476983971) (lf 11476983971)) (node (lf 7969930299079227113608) (lf 6125057697579801018376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2023651) (lf 128655746220096)) (node (node (lf 26941055131661) (lf 9150566961834990714964) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 7674584201973245181964) (lf 14295916739) (lf 14295916739)) (lf 3293443) (lf 774704900767809564))) (node (node (node (lf 4630585349) (lf 963886874261880872) (lf 4630585349) (lf 4630585349)) (node (lf 35737953558569) (lf 1130500273425743892) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794263) (lf 936856480001851424) (lf 1794263) (lf 1794263)) (lf 3424597)) (node (node (lf 46732801187861) (lf 9150485880549023481910) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412670172896167502018) (lf 1130534360165761072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16644866248) (lf 15033172008)) (node (node (lf 125906229436579) (lf 8043735284817523802176) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 7969822176946659196936) (lf 1679437) (lf 1679437)) (lf 8121147495) (lf 123158993305676)) (node (node (lf 1062946280693858444) (lf 9150593984532266614870) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 117112149942421) (lf 972858889278275604) (lf 117112149942421) (lf 117112149942421)) (lf 3260687) (lf 8264961085922410414108))) (node (node (node (lf 73735) (lf 6715425585324827770924) (lf 73735) (lf 73735)) (node (lf 35738356244535) (lf 138002668584982) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 8781587017975575740452) (lf 15504023779) (lf 15504023779)) (lf 3424613)) (node (node (lf 10256777044238822162438) (lf 9150566945342316298294) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 126457260597442) (lf 6051162634893771505672) (lf 126457260597442) (lf 126457260597442)) (lf 1957999) (lf 100067638165556)) (node (node (lf 127005875298467) (lf 9371999937318829768768) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793800333) (lf 666609712812425228) (lf 121509793800333) (lf 121509793800333)) (lf 2039929) (lf 125358687682646)) (node (node (lf 62126769446953) (lf 9150639026026098540640) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 6272640663966070390804) (lf 1777753) (lf 1777753)) (lf 3162407) (lf 8412634117704157593628))) (node (node (node (lf 221195) (lf 8412724198492798189612) (lf 221195) (lf 221195)) (node (lf 1597507) (lf 138000520839200) (lf 1597507) (lf 1597507)) (node (lf 195719848296484) (lf 7674728341350577111096) (lf 195719848296484) (lf 195719848296484)) (lf 3391859)) (node (node (lf 14765236372) (lf 8633941019886220738618) (lf 14765236372) (lf 14765236372)) (node (lf 12101460473106039078920) (lf 7969660047360073564168) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 17047609578) (lf 128655075131446)) (node (node (lf 58827831877675) (lf 1035937872975020104) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 765688905285713932) (lf 62128917192781) (lf 62128917192781)) (lf 17114783983) (lf 139653010145376)) (node (node (lf 12148170915) (lf 1130494775062216712) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509769) (lf 792723697592205334) (lf 123709622509769) (lf 123709622509769)) (lf 3260721) (lf 9150638988642703196188)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035930175722176552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1098979476296204436) (lf 137998105034764) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101305037) (lf 936857579513495578) (lf 15101305037) (lf 15101305037)) (lf 3178821)) (node (node (lf 5435957261) (lf 8486340043499488362550) (lf 5435957261) (lf 5435957261)) (node (lf 125907571876035) (lf 1130517866820010022) (lf 125907571876035) (lf 125907571876035)) (lf 16577781927) (lf 116558702215196)) (node (node (lf 15235113123) (lf 9150593969139103825978) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 7674584199774221926408) (lf 50032947060803) (lf 50032947060803)) (lf 2056403) (lf 112163608428616)) (node (node (lf 1351104630041640972) (lf 1035944470044786772) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430134419) (lf 7453250294686092181516) (lf 14430134419) (lf 14430134419)) (lf 3211529) (lf 7379472334386467536924))) (node (node (node (lf 4630814725) (lf 981902372551442472) (lf 4630814725) (lf 4630814725)) (node (lf 136902151184567) (lf 1130514567077117972) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 7305658340891777351716) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 117110136283283) (lf 9150503894947532996662) (lf 117110136283283) (lf 117110136283283)) (node (lf 8412670172895966150788) (lf 138002668585022) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1630361895557480490) (lf 17046683688)) (node (node (lf 125906229436549) (lf 8634058116775067467840) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388872717) (lf 972852292208803848) (lf 44535388872717) (lf 44535388872717)) (lf 7986798647) (lf 136353133035596)) (node (node (lf 3154468903) (lf 9150621006130030886998) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 891794094777696276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227927) (lf 9150404801462079504412))) (node (node (node (lf 1122313) (lf 8043600165833586163756) (lf 1122313) (lf 1122313)) (node (lf 34638576148527) (lf 137999849668634) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772475619) (lf 7305793449980110340134) (lf 15772475619) (lf 15772475619)) (lf 3359079)) (node (node (lf 50031738707987) (lf 9150593966940080570422) (lf 50031738707987) (lf 50031738707987)) (node (lf 1646665) (lf 7674476113383164837896) (lf 1646665) (lf 1646665)) (lf 62129856929839) (lf 126455917625396)) (node (node (lf 15436529831) (lf 8265096218100487585864) (lf 15436529831) (lf 15436529831)) (node (lf 8707800064226900869260) (lf 6493920523659648335884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1121531563521802424) (lf 136353804124246)) (node (node (lf 91882494649641645491191824) (lf 1117018059967430756) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348809) (lf 7305658332095684329492) (lf 53332287348809) (lf 53332287348809)) (lf 3408169) (lf 9371864809538799108124))) (node (node (node (lf 42334217805837) (lf 1026915280557473836) (lf 42334217805837) (lf 42334217805837)) (node (lf 13356277955) (lf 138002265882656) (lf 13356277955) (lf 13356277955)) (node (lf 15906676933) (lf 8781623057767711047736) (lf 15906676933) (lf 15906676933)) (lf 3252619)) (node (node (lf 1297071879269613584) (lf 8043699252721969889338) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 14027399367) (lf 792708304429301768) (lf 14027399367) (lf 14027399367)) (lf 7584210993) (lf 109963645616186)) (node (node (lf 90068884532267569981440010) (lf 1144024264971518024) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123159329734856) (lf 909804095509053452) (lf 123159329734856) (lf 123159329734856)) (lf 1040481) (lf 136354743648356)) (node (node (lf 12282388627) (lf 137997836599304) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930377) (lf 936849882931986454) (lf 136904298930377) (lf 136904298930377)) (lf 3424565) (lf 954857684640038952)))) (node (node (node (node (lf 1335443) (lf 105560632983592) (lf 1335443) (lf 1335443)) (node (lf 93696104730989123407855654) (lf 1130517865075179532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832738461) (lf 909817289648668704) (lf 14832738461) (lf 14832738461)) (lf 3227975)) (node (node (lf 3288604689) (lf 9371783759039157452854) (lf 3288604689) (lf 3288604689)) (node (lf 117111747322053) (lf 1130511270018580522) (lf 117111747322053) (lf 117111747322053)) (lf 16711999717) (lf 126454307012636)) (node (node (lf 29140078370853) (lf 8634112156672061128762) (lf 29140078370853) (lf 29140078370853)) (node (lf 99739700883462732043010058) (lf 7305658325498614562824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1728691) (lf 123158724870216)) (node (node (lf 95119232770189) (lf 1144030862041284692) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 7969903243938975268876) (lf 1744981) (lf 1744981)) (lf 3178765) (lf 6715425576528734748700))) (node (node (node (lf 13221568645) (lf 1026943867054456872) (lf 13221568645) (lf 13221568645)) (node (lf 34638576050203) (lf 137999715434518) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272273) (lf 7674674287159932289060) (lf 15101272273) (lf 15101272273)) (lf 3391835)) (node (node (lf 117110136283269) (lf 8043744286519220420662) (lf 117110136283269) (lf 117110136283269)) (node (lf 56630687899719) (lf 1130514570432561222) (lf 56630687899719) (lf 56630687899719)) (lf 9224435015574619766954) (lf 116559775957036)) (node (node (lf 1026919682161262724) (lf 1008911877164236864) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306155323595) (lf 7969876220142187741192) (lf 130306155323595) (lf 130306155323595)) (lf 16712130775) (lf 125358553464916)) (node (node (lf 7449468967) (lf 8634112174264247173210) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 6272631656766815633428) (lf 1761367) (lf 1761367)) (lf 3244315) (lf 8043618171436002656284))) (node (node (node (lf 9740205152083120300038) (lf 7822257251347178405932) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11732696719620923899950) (lf 138001863180314) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15772442787) (lf 7969885243834116915238) (lf 15772442787) (lf 15772442787)) (lf 3391851)) (node (node (lf 10404369013426299748362) (lf 1035927977370370102) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 48933703852103) (lf 6051198663690790535176) (lf 48933703852103) (lf 48933703852103)) (lf 69826438324327) (lf 102266795671606)) (node (node (lf 26940786663433) (lf 9371909869724328706120) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 7305577262904345001996) (lf 5436465223) (lf 5436465223)) (lf 2056379) (lf 126458467762266)) (node (node (lf 1573041) (lf 1117021358502314090) (lf 1573041) (lf 1573041)) (node (lf 66526963769429) (lf 7305793440084505690132) (lf 66526963769429) (lf 66526963769429)) (lf 3244331) (lf 9150539909450900865052))) (node (node (node (lf 112711552966797) (lf 8265042163909842763828) (lf 112711552966797) (lf 112711552966797)) (node (lf 13624729795) (lf 1130496975964553252) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 972891874627551294) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3449251)) (node (node (lf 1335331) (lf 9371864826031473524794) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 972852292208476168) (lf 14027399365) (lf 14027399365)) (lf 974899) (lf 128655343566906)) (node (node (lf 129205167022243) (lf 9150593979034708475980) (lf 129205167022243) (lf 129205167022243)) (node (lf 1728595) (lf 747674506507845644) (lf 1728595) (lf 1728595)) (lf 991297) (lf 136354877866086)) (node (node (lf 1482805) (lf 1130517864806744072) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570696) (lf 936857579513495574) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3359031) (lf 900818886352863272))))) (node (node (node (node (node (lf 286725) (lf 1144014369366392872) (lf 286725) (lf 286725)) (node (lf 1387139475112755220) (lf 137998104707084) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14832853195) (lf 108856349032474) (lf 14832853195) (lf 14832853195)) (lf 3473723)) (node (node (lf 918828892453707908) (lf 9372062981116543303732) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 46734412161093) (lf 1130534359360454692) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911075) (lf 8781587036667273412678) (lf 16040911075) (lf 16040911075)) (lf 3383707)) (node (node (lf 11476967587) (lf 954865383100809274) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013001) (lf 891787497707929608) (lf 119311039013001) (lf 119311039013001)) (lf 2056437) (lf 116561118134336)) (node (node (lf 128655344099490) (lf 963886876006727764) (lf 128655344099490) (lf 128655344099490)) (node (lf 6107586579) (lf 972854491231813644) (lf 6107586579) (lf 6107586579)) (lf 3195139) (lf 16643981424))) (node (node (node (lf 872488965) (lf 1144024264971190312) (lf 872488965) (lf 872488965)) (node (lf 135252212596902) (lf 1130493676355878932) (lf 135252212596902) (lf 135252212596902)) (node (lf 1843415) (lf 909818389160312864) (lf 1843415) (lf 1843415)) (lf 3457357)) (node (node (lf 12013707411) (lf 9371810780636921724982) (lf 12013707411) (lf 12013707411)) (node (lf 125908377247941) (lf 138000520953904) (lf 125908377247941) (lf 125908377247941)) (lf 16644882660) (lf 11543085096)) (node (node (lf 55528894341157) (lf 1116994970223247418) (lf 55528894341157) (lf 55528894341157)) (node (lf 128657491853515) (lf 7305703361494888349704) (lf 128657491853515) (lf 128657491853515)) (lf 2007221) (lf 139651399532616)) (node (node (lf 1062946280693907620) (lf 9150566962934502342742) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530437) (lf 882786895388688404) (lf 119311307530437) (lf 119311307530437)) (lf 3162383) (lf 6863008536317934354460))) (node (node (node (lf 13221666949) (lf 128650377510952) (lf 13221666949) (lf 13221666949)) (node (lf 16778748082) (lf 138001863180310) (lf 16778748082) (lf 16778748082)) (node (lf 7181492323) (lf 7969885242734605287460) (lf 7181492323) (lf 7181492323)) (lf 3514795)) (node (node (lf 954862087519248516) (lf 8486484158687564480566) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 127007083520195) (lf 5460866824533992112136) (lf 127007083520195) (lf 127007083520195)) (lf 15906676909) (lf 11543642156)) (node (node (lf 88859811084653856798556166) (lf 9150620994035402981440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 7969930263337716285448) (lf 114912724033677) (lf 114912724033677)) (lf 16577781975) (lf 139652204838996)) (node (node (lf 26941055115281) (lf 9371972933313251541088) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134471) (lf 7453223277486374420500) (lf 14430134471) (lf 14430134471)) (lf 3244321) (lf 7527172387765978988572))) (node (node (node (lf 1638537) (lf 8412670155297269645356) (lf 1638537) (lf 1638537)) (node (lf 1581240) (lf 137999715434528) (lf 1581240) (lf 1581240)) (node (lf 195719848542244) (lf 7674728336952530599984) (lf 195719848542244) (lf 195719848542244)) (lf 3408241)) (node (node (lf 18143888187405) (lf 1116992771199991862) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166948361) (lf 7231790284410349322248) (lf 48933166948361) (lf 48933166948361)) (lf 139654017663206) (lf 123157516910646)) (node (node (lf 10920724715757726105608) (lf 1026930673720262728) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1712209) (lf 76967558955020) (lf 1712209) (lf 1712209)) (lf 137455329968348) (lf 128657893703776)) (node (node (lf 3959873587) (lf 137997836304392) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509781) (lf 7674755343157132083220) (lf 123709622509781) (lf 123709622509781)) (lf 3457325) (lf 9150593952646429409308)))) (node (node (node (node (lf 286739) (lf 963872580610506792) (lf 286739) (lf 286739)) (node (lf 1098979476296319140) (lf 1130494775330652172) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853197) (lf 909817289648668698) (lf 14832853197) (lf 14832853197)) (lf 3309887)) (node (node (lf 1140957193) (lf 7822257256844736544822) (lf 1140957193) (lf 1140957193)) (node (lf 97926090784102505085681668) (lf 1130511269750145062) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911047) (lf 94568469331996)) (node (node (lf 12013854883) (lf 8634058113476532584506) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 6493992579054663139336) (lf 1663051) (lf 1663051)) (lf 2023635) (lf 12885819456)) (node (node (lf 24741897609229) (lf 1008922872280514644) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 7969732107153134878732) (lf 14295916691) (lf 14295916691)) (lf 3318163) (lf 810733698323644444))) (node (node (node (lf 2483134469) (lf 981901273039798312) (lf 2483134469) (lf 2483134469)) (node (lf 66524279136297) (lf 137998641905684) (lf 66524279136297) (lf 66524279136297)) (node (lf 2089179) (lf 972885277557686304) (lf 2089179) (lf 2089179)) (lf 3473749)) (node (node (lf 10182836931262867980292) (lf 8486421108292781178934) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7822338331541218279556) (lf 138001863180350) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61030076604459) (lf 15301640232)) (node (node (lf 99517413499013) (lf 9150539929242110165056) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921925) (lf 882780298319216648) (lf 44535388921925) (lf 44535388921925)) (lf 8121147479) (lf 125358016593996)) (node (node (lf 3288719403) (lf 9150611998930776129622) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 738671705165398036) (lf 119311307415701) (lf 119311307415701)) (lf 3293455) (lf 8412535038512355262492))) (node (node (node (lf 188423) (lf 6862999537914772619308) (lf 188423) (lf 188423)) (node (lf 35738356244527) (lf 138004682096662) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772459235) (lf 7453250308979743342630) (lf 15772459235) (lf 15772459235)) (lf 3457381)) (node (node (lf 32437539397651) (lf 9371927874227233570870) (lf 32437539397651) (lf 32437539397651)) (node (lf 1035945575462789314) (lf 7231754255613330292744) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 62129856929895) (lf 109963242962996)) (node (node (lf 12215181474) (lf 1116998268758130752) (lf 12215181474) (lf 12215181474)) (node (lf 130305886822541) (lf 6051198665889813790732) (lf 130305886822541) (lf 130305886822541)) (lf 1693419988264353848) (lf 126458199326806)) (node (node (lf 62125695639569) (lf 1117015860944175200) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332287348821) (lf 6494001592850987663380) (lf 53332287348821) (lf 53332287348821)) (lf 3227943) (lf 8486421093999130017820))) (node (node (node (lf 352267) (lf 1008900882047959084) (lf 352267) (lf 352267)) (node (lf 4765294659) (lf 16844832800) (lf 4765294659) (lf 4765294659)) (node (lf 15906676963) (lf 7969876246530466807864) (lf 15906676963) (lf 15906676963)) (lf 3424627)) (node (node (lf 14765236364) (lf 864793390553235514) (lf 14765236364) (lf 14765236364)) (node (lf 114912455614661) (lf 8781316786604770230280) (lf 114912455614661) (lf 114912455614661)) (lf 17047609574) (lf 12214730806)) (node (node (lf 90067113590792198824411146) (lf 9371981927318366765128) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192777) (lf 76969974906892) (lf 62128917192777) (lf 62128917192777)) (lf 140204511772910) (lf 126459138850916)) (node (node (lf 12148170899) (lf 1130496974085505032) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930391) (lf 792724797103849494) (lf 136904298930391) (lf 136904298930391)) (lf 3309873) (lf 1116978477548830748)))) (node (node (node (node (lf 1204357) (lf 102262098051112) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 1130511268005314572) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 747687700647411744) (lf 15101304989) (lf 15101304989)) (lf 3195205)) (node (node (lf 2214731785) (lf 8633913996089433210934) (lf 2214731785) (lf 2214731785)) (node (lf 117111747289283) (lf 1130534359494672422) (lf 117111747289283) (lf 117111747289283)) (lf 15503777959) (lf 117658213859356)) (node (node (lf 8338730055520019054755) (lf 8486529196882861523002) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 7969732104954111623176) (lf 58829979623499) (lf 58829979623499)) (lf 2056371) (lf 116561655005256)) (node (node (lf 97318390292645) (lf 9150621005030519259220) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 7674728317161321299980) (lf 14698569923) (lf 14698569923)) (lf 3227913) (lf 8412490002516081475612))) (node (node (node (lf 9463472261) (lf 117655261069352) (lf 9463472261) (lf 9463472261)) (node (lf 136902151184565) (lf 1130534358286712852) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287299617) (lf 7969741127546529169444) (lf 53332287299617) (lf 53332287299617)) (lf 3277145)) (node (node (lf 99516339626117) (lf 9371864823832450269238) (lf 99516339626117) (lf 99516339626117)) (node (lf 8412670172896167501956) (lf 138003205521470) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407411765419) (lf 98967589650476)) (node (node (lf 810742502000967812) (lf 981890279399964736) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1495239061920104516) (lf 7305793433487435923464) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 7986667575) (lf 117661971955796)) (node (node (lf 4228243499) (lf 1117010363386036310) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 936830091722489876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277079) (lf 9371765730346996776988))) (node (node (node (lf 9740061023700435124228) (lf 8412535047308448284716) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 69823216705591) (lf 138000118136858) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 7674728331454972461094) (lf 15504007363) (lf 15504007363)) (lf 3408231)) (node (node (lf 10404224881745549475850) (lf 9150611981338590085174) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 44535120453701) (lf 7969624018563054534664) (lf 44535120453701) (lf 44535120453701)) (lf 69826572574823) (lf 128654940913716)) (node (node (lf 126456052375714) (lf 8265105225299742343240) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854109071898132620) (lf 6789068428839538032652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2089211) (lf 139652339056726)) (node (node (lf 91882494649641645491159056) (lf 1144039658134306916) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769431) (lf 7674593213570546450452) (lf 66526963769431) (lf 66526963769431)) (lf 3457321) (lf 7896161312436369653788))) (node (node (node (lf 80999653353768227677749252) (lf 1116987273641852972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 13624713411) (lf 138002668584992) (lf 13624713411) (lf 13624713411)) (node (lf 15906676901) (lf 972885277557686334) (lf 15906676901) (lf 15906676901)) (lf 3375481)) (node (node (lf 1297089471455658000) (lf 8486421110491804434490) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 114912455614601) (lf 882780298318888968) (lf 114912455614601) (lf 114912455614601)) (lf 62129856716849) (lf 116560715481146)) (node (node (lf 102815948431523) (lf 954875278705459276) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027423944) (lf 936825693675929612) (lf 14027423944) (lf 14027423944)) (lf 1040449) (lf 139653278580836)) (node (node (lf 12550824099) (lf 1130511267736879112) (lf 12550824099) (lf 12550824099)) (node (lf 1008925627905638600) (lf 891820483057057814) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3473717) (lf 1008900880973791272)))) (node (node (node (node (lf 1597587) (lf 1116998268757737512) (lf 1597587) (lf 1597587)) (node (lf 93696104703966975552176150) (lf 1130534357749841932) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8265136760400524181660) (lf 936838887815544864) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260743)) (node (node (lf 5436088337) (lf 8043645207327418089526) (lf 5436088337) (lf 5436088337)) (node (lf 125907840344261) (lf 1130512369530224682) (lf 125907840344261) (lf 125907840344261)) (lf 15504023753) (lf 128653330300956)) (node (node (lf 55528357437477) (lf 1035930176393625658) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 7674593206973476683784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9224480056518695862450) (lf 125357748158536)) (node (node (lf 97318390243469) (lf 9372062998708729348180) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522516036) (lf 7969930265536739541004) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195149) (lf 7379508363183486566428))) (node (node (node (lf 10000375941) (lf 123152819290152) (lf 10000375941) (lf 10000375941)) (node (lf 32439015923739) (lf 137999849668630) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709823844560) (lf 7674728330355460833316) (lf 123709823844560) (lf 123709823844560)) (lf 3440987)) (node (node (lf 810733704834072708) (lf 8486466144289054965814) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 98530627489893313900199942) (lf 1130517868967493702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906726117) (lf 117659287601196)) (node (node (lf 8412526040113556504708) (lf 9150593972437638709312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082829) (lf 7674737322161552801800) (lf 114912724082829) (lf 114912724082829)) (lf 16712130743) (lf 126458065109076)) (node (node (lf 7449600047) (lf 9150639022727563657306) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 6493992585651732906004) (lf 48934106488855) (lf 48934106488855)) (lf 3277083) (lf 8633913981795782049820))) (node (node (node (lf 1122436) (lf 8043618180232095678508) (lf 1122436) (lf 1122436)) (node (lf 1581121) (lf 138001997414426) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 7969930279830390702118) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3441003)) (node (node (lf 1286173) (lf 9150620988537844842550) (lf 1286173) (lf 1286173)) (node (lf 44535120453641) (lf 6124985639985762959368) (lf 44535120453641) (lf 44535120453641)) (lf 61030076833871) (lf 112162400469046)) (node (node (lf 26940786647049) (lf 8412724213885960978504) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 7453151215494289850380) (lf 7449747535) (lf 7449747535)) (lf 2056429) (lf 14630649946)) (node (node (lf 12886352044) (lf 1144050653250650224) (lf 12886352044) (lf 12886352044)) (node (lf 66526426865737) (lf 7453367392674450538516) (lf 66526426865737) (lf 66526426865737)) (lf 3260715) (lf 8043744272225569259548))) (node (node (node (lf 94568470126724) (lf 1008905280094470196) (lf 94568470126724) (lf 94568470126724)) (node (lf 14161600707) (lf 1130500274499485732) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7674737355146901635140) (lf 1892455) (lf 1892455)) (lf 3473785)) (node (node (lf 2617548835) (lf 7896161328929044070458) (lf 2617548835) (lf 2617548835)) (node (lf 114912455598217) (lf 74768938385416) (lf 114912455598217) (lf 114912455598217)) (lf 811091) (lf 12483166266)) (node (node (lf 102266125508770) (lf 1035940071998275660) (lf 102266125508770) (lf 102266125508770)) (node (lf 5839167571) (lf 882782497342226444) (lf 5839167571) (lf 5839167571)) (lf 925793) (lf 139653412798566)) (node (node (lf 1387139475112869924) (lf 1130522262853320712) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1117015867454554312) (lf 972891874627551254) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3408183) (lf 837769590141796392))))) (node (node (node (node (node (lf 548869) (lf 864793387331960872) (lf 548869) (lf 548869)) (node (lf 101716973740197) (lf 137998104739852) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126020867820241098) (lf 114354578259994) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3506491)) (node (node (lf 385041) (lf 7084387493895012302902) (lf 385041) (lf 385041)) (node (lf 55530505183301) (lf 1130496976098770982) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007367) (lf 7969930299621600002122) (lf 15504007367) (lf 15504007367)) (lf 17046683655)) (node (node (lf 12013838499) (lf 8043744288718243676218) (lf 12013838499) (lf 12013838499)) (node (lf 14027399305) (lf 936823494652723208) (lf 14027399305) (lf 14027399305)) (lf 2007251) (lf 117660629778496)) (node (node (lf 1417261) (lf 9150548947436481200212) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 7231862344203410636812) (lf 14430150867) (lf 14430150867)) (lf 3227907) (lf 17046683760))) (node (node (node (lf 1409359877) (lf 112157702848552) (lf 1409359877) (lf 1409359877)) (node (lf 1515577) (lf 1130494775867523092) (lf 1515577) (lf 1515577)) (node (lf 2089185) (lf 972868784883023904) (lf 2089185) (lf 2089185)) (lf 3375445)) (node (node (lf 14161191059) (lf 8265042165009354391606) (lf 14161191059) (lf 14161191059)) (node (lf 125907840311429) (lf 1130512369932877872) (lf 125907840311429) (lf 125907840311429)) (lf 15436906696) (lf 12080021544)) (node (node (lf 99517413499043) (lf 9150503900445091135552) (lf 99517413499043) (lf 99517413499043)) (node (lf 1053962173263995074) (lf 7674638242969750470664) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 2023543) (lf 116561923440716)) (node (node (lf 1062946280693907596) (lf 8412724221582542372950) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530389) (lf 891794094777647124) (lf 119311307530389) (lf 119311307530389)) (lf 3211535) (lf 7527091322972686172188))) (node (node (node (lf 13221798021) (lf 136347495825448) (lf 13221798021) (lf 13221798021)) (node (lf 16778748074) (lf 138001997414422) (lf 16778748074) (lf 16778748074)) (node (lf 6913024067) (lf 8781541981979301953572) (lf 6913024067) (lf 6913024067)) (lf 3375461)) (node (node (lf 1252030384766599174) (lf 8634058111277509328950) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 127008023044291) (lf 630578716367486984) (lf 127008023044291) (lf 127008023044291)) (lf 15906480301) (lf 136350985551916)) (node (node (lf 88859811120682653817520134) (lf 1053947873438023744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301325) (lf 666609712141336588) (lf 121510062301325) (lf 121510062301325)) (lf 16577781943) (lf 119861129461846)) (node (node (lf 62125695672361) (lf 1035951067114553440) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577650887) (lf 7674584206371291693076) (lf 16577650887) (lf 16577650887)) (lf 3277089) (lf 8043681221830785957916))) (node (node (node (lf 13422895236) (lf 954857686519414828) (lf 13422895236) (lf 13422895236)) (node (lf 1581232) (lf 137999849668640) (lf 1581232) (lf 1581232)) (node (lf 1603336999258325028) (lf 7674737344151785357360) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3482023)) (node (node (lf 1279038238836817932) (lf 1144014369366868022) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933703852041) (lf 7305577260705321746440) (lf 48933703852041) (lf 48933703852041)) (lf 139654017663206) (lf 125356540198966)) (node (node (lf 10920724719606218129416) (lf 9371972920119112007752) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 53331750395977) (lf 738667307118837772) (lf 53331750395977) (lf 53331750395977)) (lf 2089087) (lf 15033303136)) (node (node (lf 12282405043) (lf 137997836353544) (lf 12282405043) (lf 12282405043)) (node (lf 119311441764553) (lf 7969930269934786052116) (lf 119311441764553) (lf 119311441764553)) (lf 3178801) (lf 8486529180390187106332)))) (node (node (node (node (lf 548883) (lf 981886979388424232) (lf 548883) (lf 548883)) (node (lf 1098979476296319124) (lf 1130496974353940492) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853149) (lf 936838887815544858) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 2214731789) (lf 7896044233139708969014) (lf 2214731789) (lf 2214731789)) (node (lf 97926681079912863791333380) (lf 1130512369261789222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015) (lf 100066027552796)) (node (node (lf 15235080355) (lf 9371927876426256826426) (lf 15235080355) (lf 15235080355)) (node (lf 50033081294923) (lf 7231862342004387381256) (lf 50033081294923) (lf 50033081294923)) (lf 2023603) (lf 136352327729216)) (node (node (lf 26941055082509) (lf 9150593983432754987092) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 7305658327697637818380) (lf 14698602707) (lf 14698602707)) (lf 3383707) (lf 1026906483658653724))) (node (node (node (lf 4630618117) (lf 1053958868151468072) (lf 4630618117) (lf 4630618117)) (node (lf 106115288719541) (lf 1130511268542185492) (lf 106115288719541) (lf 106115288719541)) (node (lf 2089175) (lf 936857579513495584) (lf 2089175) (lf 2089175)) (lf 3490133)) (node (node (lf 99516339626131) (lf 8633995060882726027318) (lf 99516339626131) (lf 99516339626131)) (node (lf 8412634141899923931268) (lf 138001997414462) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1630363545429098570) (lf 917544)) (node (node (lf 125906229502117) (lf 8043744292016778559552) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921869) (lf 891787497708175368) (lf 44535388921869) (lf 44535388921869)) (lf 8121147447) (lf 126457528238156)) (node (node (lf 3288719399) (lf 9371972927815693402198) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 747678904554356756) (lf 121510330671253) (lf 121510330671253)) (lf 3227925) (lf 8486322014807327686684))) (node (node (node (lf 319495) (lf 7379508371979579588652) (lf 319495) (lf 319495)) (node (lf 69823350956091) (lf 16844587034) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 7305703377987562766374) (lf 15369789635) (lf 15369789635)) (lf 3506533)) (node (node (lf 50029725442067) (lf 8412724203990356328502) (lf 50029725442067) (lf 50029725442067)) (node (lf 126458200129735) (lf 7305541231908302716936) (lf 126458200129735) (lf 126458200129735)) (lf 69826572574827) (lf 123157382692916)) (node (node (lf 15436406946) (lf 1144019866925006912) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898132676) (lf 6124985642184786214924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16712130745) (lf 128657222615126)) (node (node (lf 91880723694654925561987088) (lf 1144037459111051360) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106603593) (lf 747678906165018644) (lf 48934106603593) (lf 48934106603593)) (lf 3260711) (lf 8633995046589074866204))) (node (node (node (lf 614411) (lf 8486529189186280128556) (lf 614411) (lf 614411)) (node (lf 5033730115) (lf 138001863180320) (lf 5033730115) (lf 5033730115)) (node (lf 15369789637) (lf 7969885253729721565240) (lf 15369789637) (lf 15369789637)) (lf 3506547)) (node (node (lf 120956816359564) (lf 9150449853951027707962) (lf 120956816359564) (lf 120956816359564)) (node (lf 119310502125765) (lf 738665108095549448) (lf 119310502125765) (lf 119310502125765)) (lf 139654017663206) (lf 136351656640566)) (node (node (lf 90068884478223274941366282) (lf 9371999941716876279880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085556937) (lf 882782497342177292) (lf 123709085556937) (lf 123709085556937)) (lf 1040505) (lf 128658162139236)) (node (node (lf 12550856883) (lf 1130500272620437512) (lf 12550856883) (lf 12550856883)) (node (lf 123709622493385) (lf 909820588183601174) (lf 123709622493385) (lf 123709622493385)) (lf 3375413) (lf 837764092583575592)))) (node (node (node (node (lf 1335429) (lf 1144016568389681192) (lf 1335429) (lf 1335429)) (node (lf 31339772698647) (lf 1130512367516958732) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804045) (lf 90164114522144) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 3288473609) (lf 837769593765707830) (lf 3288473609) (lf 3288473609)) (node (lf 125907840311491) (lf 1130500274902138922) (lf 125907840311491) (lf 125907840311491)) (lf 131407143297191) (lf 123155772080156)) (node (node (lf 1351717) (lf 8634103149472806371386) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 8781388844198808289288) (lf 58829979639883) (lf 58829979639883)) (lf 1859795) (lf 117661166649416)) (node (node (lf 97318390292621) (lf 1053958868554301524) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 7674737324360576057356) (lf 14698569875) (lf 14698569875)) (lf 3260681) (lf 8633850931400998748188))) (node (node (node (lf 10000343173) (lf 119854284357672) (lf 10000343173) (lf 10000343173)) (node (lf 136351858475188) (lf 16844537878) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101305049) (lf 7305703376888051138596) (lf 15101305049) (lf 15101305049)) (lf 3342681)) (node (node (lf 117108525670533) (lf 954863184077553718) (lf 117108525670533) (lf 117108525670533)) (node (lf 1630279) (lf 138004682096702) (lf 1630279) (lf 1630279)) (lf 9224444023324234498250) (lf 100067101294636)) (node (node (lf 1026919682631049378) (lf 9150566950839874437184) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912724082885) (lf 7453367386077380771848) (lf 114912724082885) (lf 114912724082885)) (lf 17114800375) (lf 119860995244116)) (node (node (lf 7449468971) (lf 1008926170815397978) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 972858889278324756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293463) (lf 7379535384781250838556))) (node (node (node (lf 9740205138888510980100) (lf 819749697698054188) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11732417495893935570990) (lf 138000520839194) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15504007331) (lf 7969876236634862157862) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 10404368996933625331722) (lf 9371972910223507357750) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 48933166964805) (lf 666607513386516488) (lf 48933166964805) (lf 48933166964805)) (lf 62129856897103) (lf 12080513076)) (node (node (lf 26940786663461) (lf 963880278936961096) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854107422429315212) (lf 666609714825691148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056427) (lf 123159932829786)) (node (node (lf 12886352044) (lf 9150639029324633423974) (lf 12886352044) (lf 12886352044)) (node (lf 66526426882121) (lf 7969741118750436147220) (lf 66526426882121) (lf 66526426882121)) (lf 3522857) (lf 8043735265026314502172))) (node (node (node (lf 81000833945388945089052676) (lf 8264961099116549947444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 14161584323) (lf 138004682096672) (lf 14161584323) (lf 14161584323)) (node (lf 15369543845) (lf 936857579513495614) (lf 15369543845) (lf 15369543845)) (lf 3408249)) (node (node (lf 10625756967207516209168) (lf 8633995063081749282874) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 119310502125705) (lf 891787497707847688) (lf 119310502125705) (lf 119310502125705)) (lf 1657386792661942320) (lf 117660227125306)) (node (node (lf 129204227498147) (lf 963882477960216652) (lf 129204227498147) (lf 129204227498147)) (node (lf 15034097868) (lf 972854491231764492) (lf 15034097868) (lf 15034097868)) (lf 991345) (lf 128658296356966)) (node (node (lf 12550824083) (lf 1130512367248523272) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454570708) (lf 936856480001851414) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3506485) (lf 1053936877918584872)))) (node (node (node (node (lf 1597603) (lf 1144019866924613672) (lf 1597603) (lf 1597603)) (node (lf 101717107957927) (lf 137998641578004) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101288663) (lf 972867685371379744) (lf 15101288663) (lf 15101288663)) (lf 3408201)) (node (node (lf 1543675923) (lf 8633941017687197483062) (lf 1543675923) (lf 1543675923)) (node (lf 125908377215173) (lf 1130514568553513002) (lf 125908377215173) (lf 125908377215173)) (lf 16711999689) (lf 10469900316)) (node (node (lf 29139809902597) (lf 9371981919621785370682) (lf 29139809902597) (lf 29139809902597)) (node (lf 99740291233317385788735498) (lf 7969741112153366380552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2040053) (lf 128656283091016)) (node (node (lf 130304007577765) (lf 8486484176279750525014) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522515988) (lf 738671705165316116) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244301) (lf 7527082315773431414812))) (node (node (node (lf 11074117765) (lf 1117015860944044072) (lf 11074117765) (lf 11074117765)) (node (lf 1414164371814629418) (lf 138000118136854) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 7969876235535350530084) (lf 1859683) (lf 1859683)) (lf 3473755)) (node (node (lf 954848892909928580) (lf 963870383332311094) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 98531217785703672605851654) (lf 1130534361642156102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726093) (lf 123156845821996)) (node (node (lf 1026919682631049348) (lf 9150611986836148224064) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 121509793849541) (lf 7969885227341442498568) (lf 121509793849541) (lf 121509793849541)) (lf 17114783975) (lf 128657088397396)) (node (node (lf 1450033) (lf 1117012562409291866) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 738671706910261268) (lf 47834326425623) (lf 47834326425623)) (lf 3490077) (lf 8043645193033766928412))) (node (node (node (lf 13422895236) (lf 8412553061706957799468) (lf 13422895236) (lf 13422895236)) (node (lf 35738356162593) (lf 138002265882650) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 6789194546121779052586) (lf 1876069) (lf 1876069)) (lf 3457387)) (node (node (lf 18143888236565) (lf 9371981917422762115126) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166964745) (lf 6272559592575707807752) (lf 48933166964745) (lf 48933166964745)) (lf 69826438324303) (lf 116560447045686)) (node (node (lf 31338833158153) (lf 8634085142770878251080) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302214727) (lf 7674512144379207122956) (lf 5302214727) (lf 5302214727)) (lf 2056413) (lf 136354072559706)) (node (node (lf 1466419) (lf 1130480481410842632) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 7674728321559367811092) (lf 66526963769417) (lf 66526963769417)) (lf 3309867) (lf 9150548916650155622428))) (node (node (node (lf 112160656171140) (lf 9371954894725486215220) (lf 112160656171140) (lf 112160656171140)) (node (lf 15235342531) (lf 137999715647524) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 7969885260326791331908) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 2885984291) (lf 8043735281518988918842) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 738665108095582216) (lf 14564270277) (lf 14564270277)) (lf 811059) (lf 136351925076026)) (node (node (lf 128654404575394) (lf 9371981929517390020684) (lf 128654404575394) (lf 128654404575394)) (node (lf 6107603027) (lf 891789696731185164) (lf 6107603027) (lf 6107603027)) (lf 925761) (lf 15704391786)) (node (node (lf 1387139475112869908) (lf 1130534357481406472) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 190221619183690) (lf 90162369658906) (lf 190221619183690) (lf 190221619183690)) (lf 3359035) (lf 954863182198259752))))) (node (node (node (node (node (lf 155659) (lf 918836583665713192) (lf 155659) (lf 155659)) (node (lf 101716973740181) (lf 137998104789004) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101305051) (lf 118753161642010) (lf 15101305051) (lf 15101305051)) (lf 3244351)) (node (node (lf 647215) (lf 7379535399074901999670) (lf 647215) (lf 647215)) (node (lf 55531042054213) (lf 1130500274633703462) (lf 55531042054213) (lf 55531042054213)) (lf 15504007335) (lf 123152819290119)) (node (node (lf 15235063971) (lf 8634040099078023069754) (lf 15235063971) (lf 15235063971)) (node (lf 14564270217) (lf 972852292208558088) (lf 14564270217) (lf 14564270217)) (lf 2056439) (lf 123158187999296)) (node (node (lf 26941055131685) (lf 981901274516242516) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 7453223273088327909388) (lf 14698586323) (lf 14698586323)) (lf 3260675) (lf 139654620758136))) (node (node (node (lf 2483101701) (lf 1117004865827602472) (lf 2483101701) (lf 2483101701)) (node (lf 31339772813353) (lf 1130496974890811412) (lf 31339772813353) (lf 31339772813353)) (node (lf 17114554583) (lf 891820483057057824) (lf 17114554583) (lf 17114554583)) (lf 3391829)) (node (node (lf 1220629) (lf 900819988549009462) (lf 1220629) (lf 1220629)) (node (lf 125908377182341) (lf 1130514568956166192) (lf 125908377182341) (lf 125908377182341)) (lf 16644882632) (lf 13690830888)) (node (node (lf 125905692565667) (lf 7896161332227578953792) (lf 125905692565667) (lf 125905692565667)) (node (lf 128657491845314) (lf 7969786148149640167432) (lf 128657491845314) (lf 128657491845314)) (lf 8523817079) (lf 117661435084876)) (node (node (lf 1062944631225090188) (lf 1008923971792142422) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330785989) (lf 936830091722440724) (lf 121510330785989) (lf 121510330785989)) (lf 3244303) (lf 8043600157037493141532))) (node (node (node (lf 7231862348606289805445) (lf 139646433361960) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 137451504287914) (lf 138002265882646) (lf 137451504287914) (lf 137451504287914)) (node (lf 6913024035) (lf 7969930278730879074340) (lf 6913024035) (lf 6913024035)) (lf 3391845)) (node (node (lf 1252047976952643590) (lf 981884781841825846) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 117661167575234) (lf 630578716770140168) (lf 117661167575234) (lf 117661167575234)) (lf 1067481769849749676) (lf 139649520484396)) (node (node (lf 88859811120685952352403462) (lf 9150639008433912496192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323533) (lf 666609712409772044) (lf 130306155323533) (lf 130306155323533)) (lf 16577650871) (lf 123159664394326)) (node (node (lf 62126769446957) (lf 9150621011627589025888) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108004270019068102) (lf 7969732111551181389844) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3326241) (lf 8633977032190565351452))) (node (node (node (lf 106507) (lf 8265123224305089069100) (lf 106507) (lf 106507)) (node (lf 12953518256) (lf 138000118136864) (lf 12953518256) (lf 12953518256)) (node (lf 1603336999258325028) (lf 7969930285327948841008) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091)) (node (node (lf 10537304204) (lf 8043645209526441345082) (lf 10537304204) (lf 10537304204)) (node (lf 12101460473106039095364) (lf 7674512142180183867400) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16040935654) (lf 126456051843126)) (node (node (lf 1400875) (lf 8634112164368642523208) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 747674506507796492) (lf 62127843418185) (lf 62127843418185)) (lf 8523735103) (lf 136354475212896)) (node (node (lf 12550840499) (lf 1130493675550572552) (lf 12550840499) (lf 12550840499)) (node (lf 136903762043093) (lf 747687700647411734) (lf 136903762043093) (lf 136903762043093)) (lf 3244337) (lf 8634112140179386712092)))) (node (node (node (node (lf 548899) (lf 1026922976333217832) (lf 548899) (lf 548899)) (node (lf 1098977826827436180) (lf 1130500272888872972) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305045) (lf 882796790993436698) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 3288473613) (lf 8043618185729653817398) (lf 3288473613) (lf 3288473613)) (node (lf 117111478853827) (lf 1130514568285077542) (lf 117111478853827) (lf 117111478853827)) (lf 16577781959) (lf 109961632350236)) (node (node (lf 12013887651) (lf 1008908578629353530) (lf 12013887651) (lf 12013887651)) (node (lf 58829174317131) (lf 7305649318299359805448) (lf 58829174317131) (lf 58829174317131)) (lf 2056419) (lf 139650862661696)) (node (node (lf 1351106279510458404) (lf 9150611997831264501844) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134467) (lf 7969741114352389636108) (lf 14430134467) (lf 14430134467)) (lf 3178761) (lf 6641602571436743295004))) (node (node (node (lf 4630683653) (lf 116555749425192) (lf 4630683653) (lf 4630683653)) (node (lf 136901614297269) (lf 1130512368053829652) (lf 136901614297269) (lf 136901614297269)) (node (lf 139653010899158) (lf 972891874627551264) (lf 139653010899158) (lf 139653010899158)) (lf 3539285)) (node (node (lf 117108525670547) (lf 918834387058524214) (lf 117108525670547) (lf 117108525670547)) (node (lf 8412670170696942895236) (lf 138002265882686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1630363545429098538) (lf 16643981352)) (node (node (lf 125905692565637) (lf 9150548936441364922432) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 936823494652968968) (lf 42336231399437) (lf 42336231399437)) (lf 7986798679) (lf 13691125836)) (node (node (lf 4228259887) (lf 1035945569556414550) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 882786895388737556) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162391) (lf 8633895967397272535068))) (node (node (node (lf 581639) (lf 7822239236948668891180) (lf 581639) (lf 581639)) (node (lf 69823350956087) (lf 137999715434522) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 7969786164642314584102) (lf 15369789603) (lf 15369789603)) (lf 3539301)) (node (node (lf 50031738724379) (lf 1008906379606097974) (lf 50031738724379) (lf 50031738724379)) (node (lf 126458200121538) (lf 7453115184498247565320) (lf 126458200121538) (lf 126458200121538)) (lf 62129856929871) (lf 125356405981236)) (node (node (lf 126456052375714) (lf 9150503904843137646664) (lf 126456052375714) (lf 126456052375714)) (node (lf 8117504253868195217548) (lf 6272559594774731063308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16711884985) (lf 14362214486)) (node (node (lf 91882494582086001678942224) (lf 9372063005305799114848) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882133) (lf 7231871355800711905300) (lf 66526426882133) (lf 66526426882133)) (lf 3309863) (lf 918820093407363100))) (node (node (node (lf 1155085) (lf 8634103141776224976940) (lf 1155085) (lf 1155085)) (node (lf 5033746499) (lf 138001997414432) (lf 5033746499) (lf 5033746499)) (node (lf 15369789605) (lf 7969930289725995352120) (lf 15369789605) (lf 15369789605)) (lf 3539315)) (node (node (lf 120956816359564) (lf 9371810782835944980538) (lf 120956816359564) (lf 120956816359564)) (node (lf 13490512069) (lf 747672307484508168) (lf 13490512069) (lf 13490512069)) (lf 7584211025) (lf 139650191573046)) (node (node (lf 90068884532267570048622602) (lf 1117002666804641864) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123159329734856) (lf 891789696731136012) (lf 123159329734856) (lf 123159329734856)) (lf 1040497) (lf 15301738596)) (node (node (lf 12282388643) (lf 1130504670667014152) (lf 12282388643) (lf 12282388643)) (node (lf 136903762026697) (lf 936845484885409814) (lf 136903762026697) (lf 136903762026697)) (lf 3391797) (lf 900814488306286632)))) (node (node (node (node (lf 1597573) (lf 1053947873035026472) (lf 1597573) (lf 1597573)) (node (lf 34638307581975) (lf 1130514566540247052) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 882795691481792544) (lf 14832803997) (lf 14832803997)) (lf 3211591)) (node (node (lf 5435957257) (lf 9150422830154240180278) (lf 5435957257) (lf 5435957257)) (node (lf 125908377182403) (lf 138000118300714) (lf 125908377182403) (lf 125908377182403)) (lf 9076870067985174806694) (lf 125354795368476)) (node (node (lf 55528088969251) (lf 1026922977138868282) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829979607107) (lf 7231871349203642138632) (lf 58829979607107) (lf 58829979607107)) (lf 1859763) (lf 119860189937736)) (node (node (lf 130304007577771) (lf 1117009263874408532) (lf 130304007577771) (lf 130304007577771)) (node (lf 8043744303020015894674) (lf 7969885229540465754124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293449) (lf 774704905331245084))) (node (node (node (lf 11074084997) (lf 1117012562409111592) (lf 11074084997) (lf 11074084997)) (node (lf 136352328261814) (lf 16844587030) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305041) (lf 7969786163542802956324) (lf 15101305041) (lf 15101305041)) (lf 3359067)) (node (node (lf 117110136348821) (lf 9150539923744552026166) (lf 117110136348821) (lf 117110136348821)) (node (lf 47834058006599) (lf 1130534361507938372) (lf 47834058006599) (lf 47834058006599)) (lf 9224444023324234498218) (lf 109962706092076)) (node (node (lf 1026915284114751620) (lf 9371927879724791709760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301387) (lf 7674728314962298044424) (lf 121510062301387) (lf 121510062301387)) (lf 16712130791) (lf 123159530176596)) (node (node (lf 4228243495) (lf 9150593986731289870426) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 6125057704176870785044) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195163) (lf 7527109337371195686940))) (node (node (node (lf 79791760605864921497911300) (lf 7084387488397454164012) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11732696719620923932718) (lf 16844832794) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15772442819) (lf 7674737338654227218470) (lf 15772442819) (lf 15772442819)) (lf 3359083)) (node (node (lf 10404369013426366930954) (lf 8634112154473037873206) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 40136939708425) (lf 666607513789169672) (lf 40136939708425) (lf 40136939708425)) (lf 69826572574799) (lf 139650057355316)) (node (node (lf 22542605918217) (lf 9150548940839411433544) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 7231790286609372577804) (lf 5436465227) (lf 5436465227)) (lf 2056411) (lf 125358956118106)) (node (node (lf 1450156) (lf 1117019159479058534) (lf 1450156) (lf 1450156)) (node (lf 53332287332425) (lf 7969786154746709934100) (lf 53332287332425) (lf 53332287332425)) (lf 3195179) (lf 8486457122796149047324))) (node (node (node (lf 81000834017446539126980612) (lf 8412535051706494795828) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15235326147) (lf 1130494776941264932) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 972886377069330494) (lf 130307497435301) (lf 130307497435301)) (lf 3424633)) (node (node (lf 1297089473536073744) (lf 918836586081779770) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 13490512009) (lf 936823494652641288) (lf 13490512009) (lf 13490512009)) (lf 974931) (lf 123157785346106)) (node (node (lf 129205167038635) (lf 1008918474234003532) (lf 129205167038635) (lf 129205167038635)) (node (lf 15034097864) (lf 738667307118886924) (lf 15034097864) (lf 15034097864)) (lf 991329) (lf 15435956326)) (node (node (lf 6863008549520194945170) (lf 1130514566271811592) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1117012018962530504) (lf 972885277557686294) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3522869) (lf 94565516541992)))) (node (node (node (node (lf 106663500726404) (lf 1008916274136809512) (lf 106663500726404) (lf 106663500726404)) (node (lf 135802102669479) (lf 137998641610772) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114603739) (lf 882796790993436704) (lf 17114603739) (lf 17114603739)) (lf 3490121)) (node (node (lf 1812111379) (lf 864791191529979958) (lf 1812111379) (lf 1812111379)) (node (lf 117111478853765) (lf 1130517867088445482) (lf 117111478853765) (lf 117111478853765)) (lf 16711983305) (lf 136349911810076)) (node (node (lf 55528894308389) (lf 9150639005135377612858) (lf 55528894308389) (lf 55528894308389)) (node (lf 119860459299010) (lf 7231889363602151653384) (lf 119860459299010) (lf 119860459299010)) (lf 2007269) (lf 13422690376)) (node (node (lf 130304007577741) (lf 8634058128869695373398) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531270608053633044) (lf 738671705165348884) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260685) (lf 8412526031313100505116))) (node (node (node (lf 13221601413) (lf 125351842578472) (lf 13221601413) (lf 13221601413)) (node (lf 1414164371814629402) (lf 138000520839190) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 8781532974780047196196) (lf 6913040483) (lf 6913040483)) (lf 3490139)) (node (node (lf 954862087519248530) (lf 9150548930943806783542) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 98531217821735768159698950) (lf 1130534361910591562) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906726061) (lf 125355869110316)) (node (node (lf 56628540153895) (lf 8634112159970596012096) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 7674755336560062316552) (lf 112713566560397) (lf 112713566560397)) (lf 17114783959) (lf 14227996756)) (node (node (lf 35737416622121) (lf 1026943867859796064) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104419557713788998) (lf 7231862348601457147924) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3178785) (lf 8633941003393546321948))) (node (node (node (lf 13422895236) (lf 8633913990591875072044) (lf 13422895236) (lf 13422895236)) (node (lf 4362592305) (lf 138002668584986) (lf 4362592305) (lf 4362592305)) (node (lf 55531981545509) (lf 909820588183765034) (lf 55531981545509) (lf 55531981545509)) (lf 3506539)) (node (node (lf 18143888236557) (lf 9150639002936354357302) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933703852101) (lf 6493920521460625080328) (lf 48933703852101) (lf 48933703852101)) (lf 69826438291535) (lf 117659958689846)) (node (node (lf 31339370061833) (lf 1008916275210747976) (lf 31339370061833) (lf 31339370061833)) (node (lf 7449731147) (lf 7969660049559096819724) (lf 7449731147) (lf 7449731147)) (lf 2007277) (lf 125359358771296)) (node (node (lf 3691421747) (lf 1130484879457419272) (lf 3691421747) (lf 3691421747)) (node (lf 12691900403601495457864) (lf 7969876226739257507860) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3375405) (lf 8486511165991677591580))) (node (node (node (lf 112161729912964) (lf 1116991671688364084) (lf 112161729912964) (lf 112161729912964)) (node (lf 8338874188302428700867) (lf 1130512369127571492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219110) (lf 7969930296323065118788) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3219847)) (node (node (lf 2886000675) (lf 8486457139288823463994) (lf 2886000675) (lf 2886000675)) (node (lf 13490495625) (lf 882780298318921736) (lf 13490495625) (lf 13490495625)) (lf 679987) (lf 139650460008506)) (node (node (lf 128655344107691) (lf 1117004865827897420) (lf 128655344107691) (lf 128655344107691)) (node (lf 6107619411) (lf 909804095509102604) (lf 6107619411) (lf 6107619411)) (lf 794689) (lf 136355146301546)) (node (node (lf 11363446580124630417428) (lf 1103463281961631756) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 190221619183642) (lf 91262015504410) (lf 190221619183642) (lf 190221619183642)) (lf 3391803) (lf 981884780365135912))))))
set_option maxRecDepth 524288 in
private def p20920 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6e4001802714f605146c3847b09da2a82545c093151600040d681b114aa361c5294a8b82b2055c5454d5b9ab603ca545cd6514a9092e2ae80eb01b6024c02485570aaa294403480a11ade16bc2d985b10cfa1984338858f0b5216e406980d504962a3c65d832319da0cfc5468a9115160b6c0148054849701a4289850704462a2444e824b062a02220d5c1b303562a8a24ac49509d936960dd8aa09b4709740e94da18da6336453c4cdb8426336a6cfc47b0299367612d81d89a2315542ac8ce70282344451e4cf38aaa156467381411a22299a000c049000219042e781410016000c67940018092165c2da80009b37155c2a98559119609344474d9994e232ec5374d978cc218226caca671afa298a6c9c0930116298c6b38a069b23096c0c281d49b1f2a8c10b8a3e903b02840358239042e034c6b7881d0b7133e644e88e894f715542ac8a7b19f22a526c5cd8b14c135f60818d7c9b1b0c9c5404d8b84722a826c4cd87150a06cc5444d878aaa15640ca817e9b0b154c2aa8d2d09d22a4a68ecd1d0111360e2d280889b032a546bfc239154535f62aa8559032606026bdcd3301e135e611c80d29ae701240458d729aef024c0458a6914c6348c5034d75804600945118a011a4628a26b9c07300aa35c6698859c9adf02840624d619ac202226b6c1c1038a2512369c5550ab21b4a2ffc6810bfd35ae024809301e203146b4c81d0b85356e21886f9877210ba34dc6f91ab6144c28385530aaa0884118869a9acf066c0eb46f994ae154c2aa85590df135966a38a4e9a47066c6914d478336076a37cc7810df2093438446d38212060a34dcd470f011776369873d01521a6a2c4c5dd002219042c44d638be6174e33285d29ac319842d44d5b9ab6295c2a985550dd2094c3c04d5f89d2292a6aec15514f9356e2ac85550df1356624981508c731a0431c4d5785e20dca33bc6790ced189e34086269aab07840fe4d51864e2aba650c183152d227612d85550ab222746a88ca09aa715542ac88e9113b154c2aa889d0492094c4a4489d8aa61554470824d1139354612788929a9f11ec2714d4d83c207ea6a5c93f155d3526557835f1569351e2b6877e9a8b294c2558a5c89cb154c2aa848d09c9350e0d581ad150928862a9855509d1287e5108a1f140203745024a1f81c6037c50f4a21944229340708a069a6b082409944df809a16a42e6808909be051a695cd351a5628326a0c30500c534fe49f802300a534f62ab8555153a32ec54d4d3b804601d269cc6710b9534de0aa815913cd34d60c6818914f134ce2e18d318ce2164a697c5570aaa27dc65d89f49a5b155c2aa835f06c22a3c65d8a8c8193012c0448d07019117f634185fc927f155c2aa8cbb0646285419d8aba903315542a9893f1032134c4a44d2b830e2822694ca8f08fa2ae22cdc67f0b35338e67181ce9a4f155c2aa8a5114ba11f465d8a5a9a4b168c0444cef8a0233bc3224d23807a01ea690c0df1a3f022403a8d1d8b4619f42cc4d1b8aba00cc01a80ec9a330d7c1b08ab89a2f169c0444d158ce21862689c04d009e2a32688c0f9030533b62ab855519d92a962ab855506be0d845538cbb1549343e3bb878509b21df22f5c04b0bd5343642181691025000602980010189329601b8ca483a307440444d0b814217aa684c03500b5250602580c48bd717ac044481d8ce216c240cc5550aa625344a284d91281205e2aa8553102e207426688189a0f16c433885a68bd716a465880c483a316ac0e8858b8b1617aa682c4ab148d340e034806b14a5340633e85ae99c3012c013809300a62ade0448ce10b1d16ee33085ba806303f4035834306762adc55f803104da004267fc03300bd33f60a58213018933ee0d48cf98206060a30ac67d0c2933de2df80f299eb00f402d4cf3818a014c678c5af0cfa163a677c6830ccd33b619d832299d7162c2e74ce98066016a32cc6810cb104f62e780890b1616aa09ac135002a04f2673c0ff028133960e68ce381121794670c67d0b4528ce06d80dd01be28cc50d8cdf807601ea66ecabd19762afa66dca8319b304040a545038ab6143c2818037007211e266bc017003a04ca66ac521053210541d74ccf999e17f2669c10b021a146a2f7c6810bdd14ee29d851d04621542668c105003d17e634185f8999f1a0c2f64ccd86fa0e72335c66b0a0118a633c86288c6f154c29a856a8b1b163431b83fc8c0b18fc32186048c4b1894665c6830c6d33261ff85010c7619e433546318d0618c2663c559048609140f9817c8be319e42f84cc586fe0ffa661c0190036116a1c1c37d07060a2c00886110cfa1602660c3cd197f0dec1cd4cbd8026006c1554cbb84f20c9a65cc4850a3532de05d80190271091e2ac8246996b154c2b14cb38c3632c633085b2995f0b24656c485091e146a082c105020e146a655c555064d32a629a8539085d0c0e10480ba80bb0c0c02e4ca7814a0e5a652c30500bd328e28e85350aa132862a985550ab2248264fc2ff00bd0bae1758c9d84e20b2217dc2fb00b914161c783910a3214141058c9b826204a400f4c99898a325e2888505192b10642b146478d02191a649c5110a0a32462628c8f8822158a646c3130801322e645898b079e269a645c3d307b2260a644c3890716007a268c4cf09a202220a9c10902a5321e1b3836b12f1) (ReplayFast.packedGroup 6 0x12402c8a41146a28ec51b80930b0201a40db85130a0e088c2a985550b9e1724320867d0b56179412b8d8f04ca074c6a984d11abd095e02c8a37012628d40348a3b148206dc02485cf0c8216ac04485cb0ce2181c2ec85a10aa615542cf8a3d01fe08e412b817109ba357a2cfca3500d228dc04985550ab205fc6c3818514f6280a2c0c069036e155c2a985550ab234442e785cb0c8219c42d586070112095411c8a3d030600741938a4706be357a02cc0490a26141c02c85810b3e19a40db821704461b645268803011616cc6798a070b96361c3388a670c0e092a401c2170db206dc00047fb8aae15541af83611b3116ce52682650b651bbe0c2817e8db329340ab8159042e06dc02485530aaa15640348a691b26365407f82391132095430386090ce219842e584df028e353c53a46818372012404a80890b46169c33e86710bca172c0e98143099611ec40c466980b229aa2cfc0590b3e29aa2edc6810cd214022cfc5810a26141c111859e849b154c2ac8803049a1fea2d9c069042e06dc0248d6f0b6619842e685db19e605640ab8a691b2a075407f82390bd306140b545af8ce216c46b7459f842e154c2cf824d0ddd167e2ac86d88b03016453243038aae154c2ac8d9b0492093c48642ed8aae154c2ac889b126e094c473425180820c0a0a2c18519bd03ce0248157004e014a02cc0590126012407982511aca051452b8aa3014235bc6b585af01b6037c33e8ab31422163c02a8d23004e29f20a2c25101e6024c0db800102ae35942898507044601642ab850f0aa615540a2869b14aa293c6be8a5309d229846a284ab1976349c24b82b791ba133446c4145812606dc00081570092155c2a9855500d202846b78d6b0b6616c43308671028a16a43038265011209542748239019e2a2c46284cf118d09460798059012601245288a89014235bc15b8d6b0b62282c06d80dd0ce228943038cdf05da2a140d9824b84720952079c5130a0e088c02c8093009203cc5288a89056e282c12880db01ba289466f82ed049629445448a85047206cc0c280690092154c2ac8a8704ca354c4778a21152634b426681d085db06140248d8703322a1c53b81af02b6009c0e680531a62179a128c2b71416294402c8093009215542ac80f1037e171412882390cc22a142f4818302fe361c0818185150e29dc0ad81cc856f29440348059012601242aa855901be03c40df85c504721984542859f02fe06140118072849701a42a985551b0e348c5428a77036608e407e81bf01ba289466f818502d613a42eb8a930cfe34b46c141bf814201a46a180d281e7024c024855d042e295c6508069014203cc06d80eb103a03c413285c30b8a361c3388661152e16142c985b10b5206c40638089077206fc02a801105a20adc13482c7155906fe0138d6714f903ce10b8a5700d232840498049156603cc55882ed0042008c0138029142229f4555807b00fa348c0c2833f1b1e2abc0ac81ad06ae339202cc0930092096c0df824b042e295c034881d156632840798ab105da008401180270052284453e8aab00fa348c19f8d8f155e05640d68357156e0162176ca57014201a404980490aba155c2a9855500aa163c33e85810b5e0044063826907720c9c2178aaf087609b41378aab155a0bb416340f39566295c0508069012601242ab85530aaa34ec02a858f0cfa16042d78011018e09a41dc8327085e2abc21880f29a77008401180291422361455540f394ae01a4049804900aa163c2c9867d0ce216042e1801101e609b46d38aaa994315542ac80f901fe3282559c5570aa60b446a38ab11a762aac16b82e3155a2acc1e08439085d351e16d82e51b122ab41e08ab29a77295c0508069012601246a380c70b5e19f42cc85bf1b4e03cc218837106520d0c69d8a109b4f037406f8a2b142200ec6c2c34300f9351e2ab8553077210bc21c8ab3077635fc556481d8aa6085c52b80a1012601242ab80db1a8e03cc2e186710b2616c440e80c705a20ee42178d89156210e455983bb05c636126c4c2d105b60b846c2caad155635fe13882c69a8f15740758553042e295c05080490aae10c421783b9018e16bc33e858f103a0b446a38ab307822ab416b82db15562ac41a183709a8f0b44218843315620b8c1b88343155520762ae80eb01b6085c52b80930092015402c802702b220746c74d438aae154c2dc85b70ce219fc2d885c11ab6031a125c5590aa606fc5448249049e1bfa0dfc25b01260124125814514a201a46b785af0b6619f433085990b1e16a46c28089037e29dc013805302b62a1c0ea8d89030a351c50541bf812601240df80530042008c5058d2300f62a1c0cc8d42837f2944034825b012606fc5438d2303aa282c0c28a7b8046351a0a2cd65028a076452a41459aca0514049804900d235bc2d785b30cfa19842c785a90b9a07645078a7b0046055c0294d65812605640d680009a8f037c0394a8b954235f454141458126012454580691ade16bc2d9867d0cc2163c2d485cd028a05640ab81d914f7154c2aa8a7b01fe06c40448147154a11ec2768aa88497096c2ae80eb04962a2c034855d01d601245458d6f0b5e19f42c785b30cc217340a2815702b216c433885b90142036c069881d1afe29ea40ecd871a8e29e440e8a7c828b024c02485530aaa000402981ad0362)) (q (ReplayFast.packedGroup 6 0x1520a2c0db00b21b4c68181c10092095c19a80890b52198430485a50cfe175c06281bd019e01d418c859f0006009c6ba8a79141205140b5459f80ae01643698d030382012412b83350112168c33e858f0b3e10c42d08a7305b601522d0c0590da6340c0e0804904ae0cd404485a30cfa16fc13080f68b3f01643698d0304ae0cd40e080490112169433f85d7019e03142d386710b52198430480750632033406d85b10aae154c21783b90b3e16840638a368b4303742678a1c8b3f01643698d03099e166651e8a031472337c2c0c0fd0bd1133e02480c68633037c5338a6301fa062c0b5425580b21b4c12b8335038203146818043007628342768a1280eb016436983350202095202bc0590da6340c0e0804904ae0cd404485a70ce216c42d1867d0b7e01d426b8581153a299c267849504de169433f86210b06168c33e86110b1e070406280590da6340c02480db01ba348c5138a790076009c6c2807d15320ca416b8319051a015c06681170021160612b807509ae01643698d030382012419a80890b4a19fc2eb82390b3205ac0c285808b33095c03a84d7047201643698d030382012419a80890b52198430480c501f21b4c19a82558296084c6ce82548b03075c06241d580b21b4c68181c10092095c19a80890b52198430485a70ce2186406282bd08f605440ea821304b60952276c049011216a433086090b4e19c430c85a50cfe175c16b826b057a11ec0a6815101f2084c0b58d9104a9135e02c86d309a31a6c6a28a60863b12ac18e449580b21b4c52980490929133e02c86d314ce294c0248a0d01be125651e8d6f037e092407843358366369203ac1c104ae01643698d030092155c2aa8323064e0cd4676832900ea2a8454c81bb062e022203ac269002e006c00e8074862f169c338861904d2007402482d71b3e0af203ac0590da6340c0e08049036602242d1867d0c2216642ae80eb062e29b4503802905ae0a2c03a8399017a287a18bc1b3038201643698d0300920c5c5218a03146a00a4690431780b21b4c68181c1009206cc04485a70ce216c42d1867d0b1e0c5c52c802905ae015218bcd6f0426052a0e0c257056a0164369804906c20d6426d8a6115422b046768ab5143608e453a8a4b01be06fa062c1c1154601640e080c5154a1394554425f8956159c49041c98aa6155424a400f836608e4006800f01b20c5c0b840c580b21b4c68181c1152a06cc02480890b4e19c42d881c114aa01643698a95047201242ad8a69147e028406281bf0426036c06e80df1452283c66c81a319bd070602c84e5038229ac12f80590da6093c0e08d030092154c2aa855914ea1fec04485a7149a299c1328671047223bc47486190956072212fc1c104be29aa0e4c7fb0092155c2aa84d914e232ec1938a6f04d209cc15e82d714d9071e02c86d3152e340c02485570aaa009c07e801102da09a42558d508383016436985570aa6156c2aa84e904ca093c0e081c7099e09740e48ab5152e134400e8101064e068c55784ab0fe9134602c8a570da6340c024814d0296124c1098aad14820d8468544cf80b215542a984e904ca07040e386d3049e156c2ac84d7099e298455084d10346040402c86d31b162984024814b0426095452585af0c0d133e02c86d31a0601242ab8555099e33940ad84ed029636846a9801d020212ac6c644ed80b21b4c6818049099e02242d486610c12168c33e85bf0aae1554109825904aa133434d8931019e03c226bc0590da6340c0248a57156a133c04484ed19c9133e2a98555099e135c4a441c78aaa154c27481c7038a160440b8ab48b0307140e38559100a07140e385550aa613a402c86d3102e362a0e0c0590aaa154c13286d30aae15642c081c1129a24cc475894502d2294c54b80d1019e094c6b58a3c83831b4c2aa855904ba07046868a968b03016436985550aa613a41278265009215742ad859f04ba160452b806f01be03ac0d287968b3f340c2a985550ab207444a688eb128a13746c58ab48b03097455a858106b60d7c1b08d4a8b03097452b80590da6340c0248ce3011213b60ad85a714fa19c466c8a410b62084c6b744db9a322af41ae8abe89a3097411c885684af139402c424f835606bc54b41d383a606e40dd8a8883a72a4c0db8ab4827b04f40a1405980b2144c28385530aaa15641118a41146a28ec0e9815902ae28fc51c8d7d147a08e45108a4b049e04fc44c84d91125093e02c8a3b03a6056451f8a21146a29040ab8a391afa28f411c825700d206dc51b80930092154c2ac84db049e134448e44db9496155c28785070aaa15640b889190bae125c33f8cbb0b4a291c1af808889a3016451d81d302b228fc5108a4b146a29040ab8a391afa28f411c8559049e133448d424f8aae143c28385551496125c2558cbb148d074e02c8a3b148228dc28985070446154c2aa81d3113a0c0c6af8257146a01a40db80930092093c2e786410b56165c044831506b60d8469f8a46849f06dc2a9855902820924127881483a7016451d8257146a01a452081b7146e024c2898507044601242ab85530aaa074c0a1847b09a213b451f8a4b08fa291465d8a4706be02242d185a50cfa19fc2cc85d70b3e28f411c84ab02e1134612b8a3500d229040de82651aa6288452584db0d01095e2aa855901f203fc0c18a3c83a7) (ReplayFast.packedGroup 6 0xbb62ab855505da230a181c5530aaa11f455d8a15065a22b426c88b285db235c18988aa838f071c2ce425f802a016a12bcd1d00ed095617b805e801f15542ac8217148a292c0e0800e810b000c2aa855913d2278404289fc837f2a8428785070aa62a6c24b81bf0ace2372127c305094a140c02f406580720192110c049011201242d386710b6233f20e0c1c1149507565538a9509562aa20e4c48d029906ae0d5824f152907062558a3c837f2a8423e8a8482e318542c7416f95122ad42ab850f0a0e155424b8aad08fa26e20b5c30305d905162ed865281b335a407b40d78362339a06aca851b0e282a065ca111b0e2a5a062c0891a0e031a04fc5571955021e2ae855b00de0cb41a985530aaa156447a88f909b223ca042c21700eb12ac44940599542361c50d405784ba23a2000c217000100c60d781b7150d003e23e8918800b008c03b40038aa61554001808b012e00145028a5f19da13a426b40058006024c0458a07012e29cc6768a7100b21b4c5338a2114ea12ac2ab85550ab229ac002823904da242c5368311068623d2002c0030126022c503809714e633b453880590da6299c5108a750956025453480851a061574289850714d608e451b80a1000a35dc53180e90202066c01e8cd91a6a0882002c049004e03f42c48170800701642ab855500ae000c52d8cbb0392135a001c00300ae01643698d030092155c2a985550ab2075412b8005010e32ec00780310b6e19fc2d28089061a352411c890d121606fc26e8a748063035406b80a104722902007c05900ae07543698d030092070403a8088800b095c001805700b21b4c68180490aae154c2aa8559019600140078cbb061a35240508239121a242c06c84dd0b7229d404f867101be0d5c18785850b62286c6b78ac111e200c466d400f957a29bc26d835b01be24fa002c0db0196095c02c805703aa000c06286d31a0601242ab85550112168c2d2867d0cfe163c2db85d70c4205ac0a28cbb001e028406c823914d62abc559831d000a0152007ca41148e003c18e4145955a08e40a240cb84ae016402b81d50da60704065416b94ea2ad45198239030a0364005816a819b08e42a985550ab2097a001c05700b2155c2aa800303aa05bc12a8087197607246a48239061a06fc066430d94960d7c52341bf809206fa043c05700b21b4c681804914de291404380a11a8509563698a9b039207020eac1d5036606d455681c9156907563698a971536072419a416f8006015c02c86d31a0601242ab85550112169433f85b70bae021c65d81c900ea05bc069800b014205c46828a4a82df000c03a85a70ce216c42d1867d0b7e155c2a980d10472075203ac5a70ce216c42d1867d0b7e01643698075152d021e5228a9b155a02846bc40038006095c04380cd8ff629d2043c0590da6015c0e08087019a033c06d80c51a06012406e80df02de0d6c1af893f148e28c450b8ab91a46337c5408185004e03f40b585d90ce216142c985b100220154267826905a20ee4163416f81be021c06680cf0aaa156404f8a3314360d5c18a830d030a066c56088f502de2a0c01885d9038f19c42c241c19a7a0d7c550400380b21b4c12b8003066a0c5a001c257019e036c02b80c500b21b4c68180490aae155404485a30b4a169c33e867f0ce2163c2df85b70bae18842d880cb028a32ec0018a7514d629c400784ab063605bc1948071030a02045034003819a033c06d80c500b21b4c68180490aae154c06e80df0382133c6b783b9042610bc21880f7038e000c2558261155d000e02c86d31a0601240b8889d00062acc02a41c784c22ad20e0ca1d1406348c2cc414581b629bc06e80df145e28546918cdf0b0229fa065c0590da6340c02480890b4e19c42d88057153628f46b782131ab1027e2ab855519b9015e02c86d31a06012412b81c100ae2984529809f036a022202bc05704ae016436985570aaa1564065814512162a5c55a81c709562aba0a2c0cb00ae01240a28a6b037e29020a2c0cd0289032e06580570382095c02c86d31a06012412a831900ae01643698d030b4a19fc2db80d50142290212ac0cb00ae070412b80590da6340c02480d104aa0c660448317952e06d455a425580ae155c2a985a30b4e19f433885bf0b6207565358a411ab6133a0e3c0590da6340c0e0804900ae095c55a8a97036a02242ab8555064e0c5c1398aaa8197032c0a2c0db00ae070412b80c500b21b4c6818049152e2ad453581b501ba037c0448a2b142216946918cdf0cfe29f40c285830bae071a02bc1c104ae01643698d0300920cd40448057013f070412b80590aae155426b8327062e09cc52c405780b21b4c68181c10092095c19a80890b4e19c42d885a30cfa16fc02b807500ae01643698d030382012412b83350112169433f85d70b6e031411c80d3001605ac0c281d680eb1254533405780b21b4c68181c10092095c19a80890b4a19fc2eb85b7018a036c0a28057143e01d411c84ed01b2002c04f816b145a061401f807a80eb299c06e8a2680af051406d805700b21b4c68181c10092095c19a80890b52198430485a50cfe175c2db80c50b3e08e403a80d906320034005825502d6061403d81d505b628622cfc0db00ae01643698d030382012412b83350112168c33e858f018a2a7c53382db01be28346918a79004e))) (q (q (ReplayFast.packedGroup 6 0x1b4c0d58a951542299c12e805d05e633fc533855d0aa603ac0b78a0c80bb1b4c54a8a6704ba02641af8d030aae141c2a985111536013c04485a30cfa16fc0428033019210bc02e83c6810b0d7c6818a9514ce026402780890b4e19c430c826f04ba15742ab85530aaa03ac506808501be10c43df87c1085e13641dc82be819b003c018826500ae1b4c03a80cd019708e4065805a819b154c54a8aa114ce2a7c12e84f30ace2532065c55d0aae156c2aa8559006a00cc68d8039143e0d543dc87bb06261eda02bc6d3000627b427280568063003c00180cb006227c2065c0cb000627dc018800e8197003c03a80310da6000c4fe80cd13d501d6272800e8063021c369855b03ae33a40d3400f80ea29440268a5d00da003c52b803114aa1a6c2aa855904ca293412e809914421344530835f0112168c33e85e5019605ac6728da3030a132c0c080f90279032e5308a5514ae144c2838a5f09e6088c065416b8006278c0aa8ca5149d01d603a800f155e01a45108d49154629ac04c8a89009a06b404485a50cfe175c55a800313e2062c0b6816b152d05b60d6800313e203fc255816d030e062453e8cf51421062e5518a6b01322a2402681ad156a09942aa8559156213cc0c5817f030606140818d5d19c5062e04c804d035a02242d2867f0bae155454b80ff095605b46b6884282d7156c2aa8559060a329402f8015006606a40c040f5806e017a065c5530ab223ac4a68253113d01d6510800f006201a428985070aa615542ac826500ea2a3c5538abf14e2013412e80990446291c6a98217110a228c11c84dd099a2a7437781d080eb003c1328a210a26141c2aa8559044601d40bf80cb033205ac5328a6914ea28dc531821702aa093407a416b830a144c283822302d600c4034818b04ba02646a983150382071c51d804b09e207420e3cd530aa601340e88ce5099a05544518217147107065498a83009a0554672418b8a26141c1118a871552363c13080f58aa603d203ac5130a0e088c13280310aaa15640e3818b14ca299c53a8a37042e01d20c5c16b00d2154c12e80991aa60c540e0804b011216a4330860903a612ac0c58a8483a72a4c55082170495071e2aa855903aa360467c41bf899a23aa0c5c21701eb159c45140c9886200cc07a80db019201f20b7c0df0ace1f02065c55b0aaa156467d817e80af000c2aa855913fa27ac4f284ab0472015a064c36d00bd021603485570aaa2a545068a6701be023c12e80f50f7e1ef42e283151ac1003e2aa8559001e295c52e8a5100da01340db8a2109a229846be8d8702fe060c1af8a4f140a061400a802b010a095c0468a4c810b000c4f1832f065a296417d8a5e801f000c2aa8559001e02144f880c901962a5a064c0851442352455a81d315123284557800313e2003c2558a6b01920bcc67f804d000627c40348a11011a02242d2867f0bae017c0b68037031629f2064c085001e2abc5108ab5095629ac00189f1019203565588aaf0aba156c2aa8a1106a603ac19680df0f99021e01b805a810b003c00185130a0e15542ac8a21010a27dc5478223148e085c0438a9d01970c3c0c14087957e154c2aa85590472226444984cd1129021651081d3001e157428985070aaa156411180851afa361c0c180eb061e01a400185570aaa27a44f089fd13ca279c4ee804d042e0d7c01580df011a1ebc69083130f4d02162898507044628840078085010e0bcc67f85130a0e088c042855d0aaa156407580cb0472035425587bb1a12287a06ac559152629d450d8a4b042e037c3d140cb8aa62a845428a0d147a299c10b80df0ace1eca043c085010e03260198254810f15742ad855906a603ac0658239010e035410b8a9114ca032450540d58ab228dc52480c91405032e54f8a67150a283451e832d01be085c3d240c981be0cb43db40878aae15542ac8893111e0c4c444400f80d2344c51084db03a6003c5578a89156a2ab4650826f1482028404384ab152e032c6be8a7d005600442c1867f0b4a02240468a6a810f141c5448a21156a2ab423e800313e2143c24b855d0aaa15640b78919019e1f9c02ccd0901d1003e2838a210a1e125c28985530aaa01640078a210a0e143c24b8d1300d2157428985550ab2088c04380c902ce35f46c3817f030603ac0c280f9037e093c5468a3b14ca035453b826f0142037c015808d0022071c039424f8006085c12789e0837f000c0df824f13d106fe127800313ea27744f2847d01be1eb2064c5070a1e125c1278084810f141c28784970006093c4fe400f8a0e288428784970a26154c2aa800f00b32a3c55f8d290446291c10b82b711ad003e51081d30a0e143c24b8513044601640378d87010e032400780cd01a9003e10b800f047228f2064c5550ab206fc03ac23900e9021600189eb04720212043c5070a1e125c26d8069000615742ab855b0aaa15644fe8a9314962b0455e8a751b16085c050809b1126223c44880c906260ae4444888705fe0d3202cc5070a1e125c26d8d130aba154c2ad835301d601641768a9114162994196808701be1e9412987d085db156c2ae8353061a0c0c17640598ab22a4c5258ac11436016410b832d0472222202cc069158201645458a75065a02440158d20861f005412a430d8ab615741a98553042e29245018a45065a021c23e825312f9) (ReplayFast.packedGroup 6 0x24fe28a81d4926f2c0458282d3160524ce1698af692630b5c63549218316158a48ec66d08d1246e1a08562921b1384127490b835a05ba47ccb3f065e2b42477cc2705b630a230dc51f09823252003c61b1a2a32c468b8007018d142628a8509078d23ae25484a708920852000c1b70001168623a85a091d317bc10148e7882a171246bc8d7180603845be48d781c603745b748c588e2158a2e5c385082a172a461c8ad15ae2b0c06f8ad4915b22b456380e115f522b607180dd158922ae21f84609147102c321489f85b60b845ec489d95ca0b4c571489b898632d244cc4c30ac50f7e1dd8be682e309ac0b842fb8b2a0bec1ef48939862056c626488f82aa055c59342f385e60a2a443c40d0ac52216261812d0bb2070242bc05b103b00540a548198a2a14640894817881a03ba0a1c0fb0372050a40ac4170415201600b801d1007322410647fb892618ca3fac33f0fcf09cc18f47d18a82093a3e6ccd302951f060d881468f7f0a9c02082148c7b0c6431e47bd8a5615dc2ba8425085a269a3ddc6cf0d2e02a439c47b997822f1c1dd8b9c8f6f078c0678cc88f6715642b147af870a151c28d47a7806a01823d1c3ef19a9195614384f98882118227bc4f709f219523cbc28508c11e560f580b1041d1bbe14882a1003d1b6601f80828da7110434dc4630bc6193a341c11b08d11a0609f81448cff0db421d467d85120afe15f8679866a0e6a33bc335057d19c6264824e8cdf0fb4105466d862217ca335c1df03f919a620783e30b89199e5d580df169519965b18b67042e2daa330c313095919762208169095d195e0b4831318be2fb410b8c4a8cab0e74329c1fd0c5f0d54317465186fe3232241c4830a35180e0b48241095e0c64301464b86221182324c11b0c1117fe22084628bf717fc2fd46438a46158a002c02300aa35c4002464181c603745b9463f81c22e0a31ac1090299044608781110a3518ce080814c8b1309c42c4462d820605ea311c44108cd1886196832b16ad187e17282e117ed186602080c08c2f02740508b46818b012c0624613808a007a307c19f00fd18360f682468c17106403c80ee8c1310fc231460786f60f2c1ce45f7861a1912061c40f041502fe0618013017d17a61c3820a85670d9c63f42a98552005c15945e5807e0cfc13982aa8bc70d540fd45d98a2e08522ebc409070e09322eac6270c8e118427d839a8b9f04b410745cb854607522e4c385041917161c2824c8b830a8c10a45bd8896074a2dcc44f089a007a2dbc509042916ce05b820e8b6305dc12a45af83c209022d6c10302f916ae036806b0b4916a6273824e8b4f19dc32d45a5888212c2281c37d080104ce0098132828b051423f407381e2140c03945a3807e01f22d0c209008204e22cdc59b0c2d167e22881d2857b104c077417180520b5c15e817100a900ce019807c8b3b14fc12745018072327a03bc091005a0cc403b447989761402180c30108f1166620a85210ac5164e20b856284fb09f413d851a8b130bbc1644587803202ea267cd23033600f403f8419099e03a22c2c4bd0495160e6808cf681a708e40694581817a030c05181c08ad70f941c28cd48aa309ac15d4513897e069a281c59b0b811406225824a89db078411e44e5882a093226fc205027113762a784a889b7007415644d78a3a158a268c271059d133e1048563098204d225cc4150ac5073e13582bc839b073c2be81cc84ef09dc13a851a896f00f40d0834b00fd12d60298cf104c112ae2fc85ec892b06842b144798a9e129a12bc06704ad0e0e0dc84de87030e041c1440580ce35ca1dbc041196d0016033800480a70124029405580920152069c06901a50506026814080ef019c03b42bd809e0af2039c06700e50aee02782ba828f01340a34143809a050a063c04b018d0ed633c866a876719e432443b18ce216b21d7c67d1a490d5630785f686a7183c2ea434d8c8618fa19ac6430c590c76321861e8637190c2de43198cca197218bc6650ca90c5633286228623199432542b78d060ada187c6830cad0c3634186508607183431a42fb8cc218ca137c67f04dd0bce33f861285db19bc28042bf8cda140215bc6670a0100462c3801084df160c00840cb8126012406540d7809a035a130c0a11281083e291820e84ab155425b424f8aa615aa121c5590485093629083b08497155425c42458aae101210ac51f08f1084629083b6841b14841d9420b8a420eba0eac5210769074e2aa84b483a3148c10641c78a4608420e0c523041506fe28e8550835f156412241ad8616003a0d5c0031a5d068e13c82c68333000c4fe418b800627ea0c4c00313f105be00189f682db000c4fa416b800627ca09ec00313d103e600189e681ab000c4f040cd8006277a065cd7b00a5032625e8562813317cc044c6650bc502160d7809904ba073203ac04d042e35ba02ec6410c15015e00189e113de08544f440318aaa15640c1400f801e1b4c01884e509a100c600786d30006156c2aa803100ae27c45578aa3152e139455a84ab00ba01d402f8035006e00cc68d81a31a56287c3ca407580060c144f8405d80ae2abc00786d3152e139455a84ab14d6000c4f88ce901a9015e0188265001e1b4c2a985550ab2015c5538a71153a097411c88ef11d213940df8abe80af003c018826500ae01d406680cb04ca)) (q (ReplayFast.packedGroup 6 0x181e313861c896735543178606864312cc1904af7819e3312534c09301e234cc02a4a0b83c6092410c45b18a42146c1d2820e82ef16c40bb8a0a8b6312fc2d845e9882229a22e0c4c10b810d4620485e8800f012c003434f86a215841a74af385c200a402a4ad7808632f405e4ad580860aaa562c183034d2b0601f804301cd2aa60f88aa895430a9c5504abf864a003a521c0430181151e2a38a42956304c4558418f82d2063a55ec297071207524f5c54313d508f60b4823c826700640994abb84e6007a55cc325089a09cc10a4ab785920f1a04fc09f001d2ad65928c6305ae31924d1c321048926164c289a313112ac664d8aa515612ace2a281f10a352ac605681d0955f0c3c2574a2f84e22a92515ca2f14552ab608c8160955704646a64aa98a8e27aa553c23703812a960f481eb003d2a8614b8aa083e307bc0f8801e95471c4c1ec8718954302dc386c795041e07a400f47038e061c3251fc4171912007c057824c93c7278c51f4a9f8e1a1bb411486ae953b104c26b4a9b8146029428d4a99897e15542b14a9782ee06ba54ac57519151c1620985628e071c0c1e787048f0f1cd41e787448f0b0f6c3a1856f0e7d1c3e2b787868ae71c3c2be85730f091c3e385856f0e1d2a4e39e83cf0e992a3e547874095230f6c39943398672158a4acc9550ade2562547c721079a1d42546ca670e192a2e48e81fa95132fd457982db17e51ef63de854a950f15242544a8584e20b2a541c44109592a062ba877c94ff15d42b6878494fb0df41bd89a090630dec4184a7b83be295a53cc6750a9515e62ba85790e1524b61be837b125929de2ba899487d30fa433f4a75873a29ce05380e894e315f438f4a6f882610ea536c7870ade1e0a535c23304c529a61f8867e8d070a1c3414a678afa1e0a4c2c37d06fe2612532c417049918f631e8c8c94c715ec4e846238c4607ea3c7c5430a36114e229878e94c333bc3044a5f879e1d1a52cc6470c4e17fc52c839c93a71d7c4e1c57b0edd15c64e185710af6274a1ffc3ff0bd9188e33686228d3714d40df82250d3516362c6864494bb0f9c2e24a5b887e176a52cc0a7022a083a50bc417142d1a9608d86a494af048c3694a55888614c42658a53827e11fa528c63d095928ee00e83968c5318a451d4a4f87e631fa526c27d059d292e144808d149313fc2344a4780760302522c37b057d28fe51f87129483290438c4a43871e146a1ffcccb07fd29061e68746947f0f44399463b816604c410746298c7618a40464a0383be04645014a3d807e03b2514c283198116ee4db857b13790cce5148766862b0ccc18a862a802316ec0084a3b86fa0ffa51bc015003a0aaa4c6c3d907b61c624c0c1c5031d0f5e3b3872107ae1d024abc1f5048d25464a88957145e1d024a8c951147628da4a8c981131a0f544a84a3b879e0f6c4a94a398e4615b43904a3792c20f344d44a35871228ce1c58c9a9463075c1324a2f87a60f7438a4a2d83ea090a515c71907aa1d1a0fac1f303ea007a514c57b0f05289e3a683130e4d19c633884ac944b15f43834a1f8aea1d9250ec5190485286e15182730641286608c81fa942f0e141f3820a8f2714f43c94a158ab2007c0f98792942709cc19247f382461fca508c01b002e02ea507c545141b115428d41498a2a142c0a484969417145c1234a0980860ab2503c5430a35281618886488cf30a1c32a86790c99268e1bd89a28c4b0a243124a03844e07ea4fec559192927ee02282ae93e70a242ea465393e618ac1cd43a18ca60e824fcc28908c127de2f983110c1127d60ef81fa8f6714743d949f3862213e24f8c03d0105276e1bd839c8fe7047c3f949cf86aa08020f6c1ed0485273601e807c89570864255866a9357047c304499b93820f2c4d54999851232fa302c2790641090630282409317262c2bd85751319262e4c58577132d2206440856f0ada265a440c9990aea266a43ec87d110215bc2b689ca910321f44e68575139d21f62b8857b0aee276a43dc88110f615bc43e48818ae215ec4404939927215f42bc893b8afe272a49cc93b0aee15d449c493b929615ec49d49698036005c06045a5863216922f7c0170271140e20884d689ff0cd432644d9819e140a0fec6750bde189c0fe84ff0739133626684d912d127be05486a093db007c0fa89eb8722146a312c37d0a0618941cd45af8b5e333c6a649e9876a196c25849e7850e33024f2c497094d220e097821490ff21fc2b785751105270e4e1856f137d08d611a826290ff22042b6887e92af0f5c1ec83cb12ad278e1eb83cb0e29169e2d384b08b07024c2c147af8a421eba202c023080919be207866e843b042c10e45bd897616f24f0c06900d616ba0c8c1230321093e29e824e93bf047c23149dd89921f424dcc1630c12191c2e8497d8032004c09c421d843a053a4b6c101029d25ae18f8478830f079c1214085830e02124b3c4b309cd1f0607f87c0929b1a4434783db0d3d18fe4a6863f180d2526207824c91271dbc39782890e7d1e7e3cf896b099625b23cfc4d3099a259a0a0c0fb036e05023c9c51b04ee1e3e22a801e8f1b122c164478b912605644a445838b0609823c4c7890f161e3c08f87928f17046408d879e8f131e243c681230f1502361be839a80e70234039494d81c603745ba494982ae30d24a2c4170b89) (q (ReplayFast.packedGroup 6 0x2d723f9c33106562d6a3cbc045056100160458004818b0314003800d05751b5e4f786d68d930d141b8427f8a2e081c10281e903d609fc33cc047003d198622186608ce30e14503439d86f60f3c1ce463f8c7e2e8a333c4131969198e1f6894887fb0c4c52883fc8cbf131464a45df831e05a455785de8cb7199c5cf465596ee2ff40708baa81332aac04c818e8ca703845bc464d91ae21da30ec01d003607da306c415054624fc2e045d58aa614f450645c789860a9c441459380fa069a2c6c5770aea233a2afc57b0ecd13d636484db8dba02a434644c78aee1aa225cc7f310d2046441c446180721d8222ac6d50ade1b5a213c43f031b33bc2304143837206340a143038606171a1f7c6150c210d0e1a185a287b3025c57943bd87b21d921a6c53114a508be6b18aac824b0c342f64039849e13843b18c01045e1b8c5da875f0d5200e409282b30d990ba62908592845f2ed43af86a900720ba408f822e85d300e4174822f8d9a08bc116893885d30ba45fa876285d32ed43af8039044a11042ff86450c9e0c3c1aa8d4d0dee18340b389dd095d0ace08f822703cb077c369413b89c218da01cca1f0ece147401c855303ca138409d87630ac60acc20a84090e520c4c3aa42b38a7a2ed43af8a1f0ece06fc1e4849d0e32079427087630e6e0fcc33c837d0699079650f86370ecd057e1e081a28277287c3b3849d0e32147401c8bb50ebe154c26484e10ec61104541865b076619543cb873709721ca2092c1250ec900e601c876504c6289201ccbb50ebe00e426286bd097a1d8c112813b0d9a295c0f081df0dee07b4371413b8eca287c3b381258466289201cc765176a1d7c29e85530e5200e439b828902be049438c836f055207941b3813b05d20f240df83bd05661d8a1dec6a90abe1d7c22884bf0a361af408d8c03040a04d2174c039176a1d7c3948737051204941b782a90eca1c641b3813b03ca1aa42ea8c7f0c3a153c1748c6902ba292c1a6c4270ea904ee39b813b149d049650f81248567109c2c6875482bf2ed43af872900721cdc0af838d0eaa04dc2c6876283cb1d9c3af87290e6e0a243b2871906de0aa44c683fb0565057e1bc8bb50ebe1ca401c8737051204dc3b186530277290452f8125893a1d9a01cc1250d9a00e41c387550e522ed43af853d026e1d8c22083130ce22ed43af84410cb60ecc4ef86a8824b00e41c387550a320de43948bb50ebe049405c80b719121a5409b8763098e0c4c12784c91506197c1a68c8d019e1bdc0b98246826f14f44864125826e14642b08211041e01141278c8909c20494263413787160e2428c85150a7a154c2d8824f09c2131c092812b003d00e63b28bb102760a0439485610eca127438c836f06ce04dc0218039008a09340af81e50d99057e5da875f08aa1d945da875f08d22c44323854f0cc630e4354815f044e13d44ee86e2826f2ed409d849d056a1ca43b2871906ce0dbc2b0855f0ebe14f42a982ad04e209dc09b83c9037e09342d082070d521e9c366811f063b2c4416e8c40826f1d9424e871906ce0a042b083ef049a0f9c3a384db026e04540f2c54f038d04de0f286e30a6607745da875f08d21914326831d05ce0ba42a781c70d5204dc0ce84bf0ec6110415b83bd17e2057c5f744db8eca1c641b38bb50ebe1b3422a84690c8e198c09c87650a9e30e43548061044e2c44371815f0fa2132427a4455823e1aa21f7cbb50ebe14f41d581bf0b42081c3548c47023e1b3215ac01509b504ee2b0855f0eca2ed43af853d0aa6082c0ea813b08aa041428d81e90d9a15d43b383ef056a1fcc601413b8ac2082c0ea8bb50ebe04ec60082b5897e1d8c22083c90e521d941f7871906de0a141b387970c9a153c18e8c690d521e9c17382e9056a05740af8c03033a2ad2600cbb10ec904ee2b081d504161d943af86bd180202dc05a86cd0276048c601849d1761300e39487650e320dbc14283671875300635e87290eca1a5403885750ece0fbc38c836f050a0d9c5c9803b01052fde00e814a97eb13843e84bb58eca12645d8c5750ecd2aa620a82a30415013e554801e80970124025804f15e92ebe5d78c4506b631025d7c35906c23122580c5210aae10242b141a58ac20692425c41716011fb642e884b023e1fb22c6c37d08820a2423083130b190f8e334840f07c6179e021820a839b010c05d418d831a023c69c85e703992eb620b81d496cf038c06e8b66941714c409f8a0a975310541084b6d96da038406e8b7a96db2db40718c0090ef21dc5ac485390a62d325d2c01700bd2e8e5af8ba901be2ed25d0cba301be2eba43bcbb101be2e92429cba101be2eb241fc575107d212642488770232214a424c11f02362122400c5751001204e2ba88128f8f009c02a43b784120eda32bc6570f8d2fce05080c685f30be421d4be797ce1a825f6ca9b01752f9e2b7869c97b304440bd4b83855a006c05d4b7d836e0eba5bac7210aea1c7a5b9c0710d892dae0098b6a96df0894131423f83c608fa5b4c06b00d22da25b5c01b0559250600e801b12812d8e34f85750d3925060fb827681b303644a04a9d897e2a7259fc10902952c9e13c82ce8c5f12ec3174b258096013410d4b038aaa12f426b4b019912082a1c8c391078d228e2ab88a295f713140ed421f843a0b3c526801d043e053a317c44b04a9) (ReplayFast.packedGroup 6 0x24f42be89d093df15dc4df462586261892293c52b0a4d278e2ff83110cf61ef24eec3ed1253103c108454799120752027c547009d0e561bf89288727155c28d83950726007a124c8e31296092449149cf8752329a1fec44309960ff24e5c11f139e0bb24d3c36f188d26361a485a2927f322c4e589b30796265a2cdc3cf0e7d01de03a859b00ed119621f811f08c9243634e80a90da9226636e86ed079e1b7a441ccb317e521de51587208c0f358c0b244ad86fe033c25642e7879a330430382e690af05d40894847871602ea2fdcaa90a2a17022cfc17508b2044a11fc29b094d08a611f85fb0451160e270859e84af024412b450981be160a196c2c90a11095e196835704ad20e62be8922847f092411f47158aee15d44d346718af625fa293c52d0a4e23022dac5b50e290d862908670845308a450543598aaa0d8203ac35900e91fee26288a28d9310dc36447f58aaa2a723e3c06716d10f8e1c283e28f27154c3c943d587aa2a3a1f4c41107d10696138827b03a9040e09a8139020606923e0c04119a1162e208843a83b307641eec3dd05ba0b6416a8b3683b307642c582e305be2cea2c5cc7b05ca2cca0ecc1d918f902be05a80af08a5118e21f83cf08c513fe21f858b09fe27e23c6c3e70b891c5666384c513f9118e2318cbe8e0307742ed46d1882232d2325c37d14e90d3621f834c88c7192c31541d983b23202100c4630cda0802275c4eb03a50f5636883d515211b4638983cf0e2918f64f18a410e6d18d620a820a8c67187413e417982f2044a100c1e10401185e08f861393ee080a2f5c4710949177e0e0850d037d021625d851907120e2c64d80850752083a256c3130c7a12b22ecc0cf047d17161c285c50416010c1568271078d16d625e89fc8b2f12ec042459583c6176a2c5c3cb133115462b688468a27152443e44df94e21c02176c43f0a5e0bb225ac1e1151512862468150886b2cdc1968b34855f010c4b482ae8057008c015802d16190e8e13e82c681fb005400c80bc81a71a6439d80a90da1004603480fd0022034a1c1c0eb007603a21b0c4bf09ad0d6e2dc812d02bd0cee01d807c85eb09f416542ab825a06d62b081b505331764107426184961fd40d3425d823e0974101425f954a083a12ec66d08c908861168262843f09cc19342138a8221f20f7ca950ece1d041e5875083cf147c44c41d987ba0b8459e41cf88a2112c25041c9898a0dca0dac297054e0eb438641b383d602b42e7417185322ea20afc4c3042905761e7899882930fe4126412b825602e410741418ab20ba2086c4cb0886177a085caff181e055c6044109867e284a080c19503ad03fe19d808081b3079c10740d789160b3204dc04508ea137c309409586b20b4c0e7408588960852035c5690a35014e21a8562809307bc0a48a0e8017024c02a4007800e0aea000c00116ba02540358b5900922d34005835b06ae2d845ad8279168a2d545a3821700a62b0c1308cb10b2a1e345798b5680a700045ae800b06ae2d6c0358b5900a62d7c17a815e80a701245a6800116ba2d545a282171692185c04a843300a60362005cb5500022d7404a808500162d12029c25b04ba07645a8400b80922d34026800116ba025402981b71a2e34e410b8147001617aa04ac09b1691021623d806b16b2021456182f700d62d645d282c8810b02140248b4d036e2d52042c47b00d62d64042858916ad02160008b5d00922d340268af30b1e014c1d7406b80d62d1203ac2d30aa101ae0008b5d06b201245a68b4901362d545a38617036e085c319405d86ee32441b9400180023504561400196aa2d140248b4d000201d45a3400180922d3410b81b70b6a32c402e8ceb0002055c0ac8b4b16a2075c0ec819304b62d245a78259012601ac07f87c10aca0e0c23d84eb16c100060248b4d042e00040a080d7012a2d2c5a788d716a1014e0348b468093012442b805316c22d140ae825f09260532024cb4500922d22029c1c9002a016c086404995860124049810b16c20724080810916962d3c01380530b2e162c0428b5482172b0c085802704422d2a085c0490126042c25a8b4680932d140d98171009106ce0a5801500b601220b8c883091a124c5b0815d96b2084c5a4887701361fec5aa4049968a01245a4410d96aa2d240848b4f158604040ae8b4b004e024c02985970b160216042810c82bb2d2c0ad810d8a262d42085c213167e2d3c0da806b029604045a5801502a2016c5618ce106c2124c5ac40499586024c5aa8049140227fc0ae821319b2052c59f81511696005400e810d02162d3c23d8493092212340ad851b16b22d845a88361036605c46988b570f8e0b4416e82db16be2d741d182ab03ae324c1bb415d9586024c5aa8a0113fe08845a5815b02ba2d445a9851316c21fec5ac8493029a20e410f4513891a075c27386350a251fee0dd8361168e185c319c0690bd50886561809316aa04043fd863316b212345b081bb06c208845a348d78326075a110c0a100d208820d9c06b0366345a309c2770c25220e12f814c90ef35045ae44838912120a434c49b098623aa3c6c2ef0f190f761ee8b3905b631fa1eec2d305ae2d0a1ebc3d7154626341ee873690730f0c1e28cd2890310fc24040f1812603c236bc6d70e851a2e35c868b01521aca310c62117b91fce3f98be3065e))))) (q (q (q (ReplayFast.packedGroup 6 0x209a498c12902622cda0eac7a701ea01940ea482784c6129c254824f0ece209c0d1848f001e235620785230c8611cc0ea8837840e0e8a413c827031306240b582d302d9209e0ec8449081e190c23981d5040e16c429e8a6c8ecf103c2388297054e11d4321870d0756062a127c24f0bbf1d9c1e88750849f093c53641c78f4e03d40e3424f87f2154c3c084a70f06093c254848d091616641b78c8703b2316c5a1847108ea286c5808c47190a055c2ef4599898216623cfc36f03b11e063d380f500ca083c28c820c89c71e7c38f43158af61d820dfca6b0e4229ac271870f09c606fc535841f09522a4418a87408bbf209c1898836862b1d44398875d06ce0a0c51483130629138e5358782899b15bc3b943f38ade23520dfc1bf04661e0c119855e837f1e04266887d0c7a0fcc0df85df0a1a14dc0e884e312621e7c63844cd8f0221f431e83f3037e177c286853703a2138c4988c71099a25c23c0c3f30f02328c2af478199461e0a33bc1e30ced0fc63bf877d04660fc41e48ca316990fc6119849d07e21df465184e318e21dd4269878087e30fc4442c8850ef9279e1438a4913cd1c263848a6b0efd27264ec857b139122162bd87628b0322140968581038d24c602080bd00360b2c63687a7094a2ca423a8930969f0a0c1734b4d8ade1e025a5c2ef078d268e14182b905cd221e2ab888684e70e1c4d1827304891da6195833117311186230876885570f3c15545b3854616ca5a4c40719690e7e27d839e94b30f3c43c4299999a0234053828105311c062a5867508821c0452c4adf88860df456f48878986147c4434b478aae221a155c12d055632fa55ecabd03aa0a9c386492d825a22140e0829105422a92155c39d0502029c155815e872b24b41ca45cf88820632155c5170b9d04ae155812d0256173c55e82a715492d162618642967b13044754b3b825a06cc2e7851703d21bbc0af49a3870e268a33fc40f0cfd2a8e096829d0255257e4af88849543047c4fa4a7988920d824afcaa30381243616283fb078d18364af82971561170614b8aa4889b243439f435b8b821134306412b8f2a0d6c0af8517025529862248a60939f2a842d943a9875229e213ac275139d25962ae80ea80d304ec4b2406780d2019a13fc51904fd27b62ac89ec8f1b14e43c64ab394be1de2558cab11565160602185808deb02dc4a246f38de60f3c37a4a0b8a86145c5058aa4967315d42cd4a53850e0a1439244538a7a154c22947438a3609dc1d48ad4853f0a7c33743db87b61d0a4f7c56d13dd114e2298a52966f08242a34a35884224e2505c2c5092d249e1bf8594871f0b141c74663879210ec0f74395872a249a14fc29f051e02c4644866293bb04a407e49498aee233a2d9c0b70b6628d45d644b787da105c05b8a0b1292277415e8511096e190a59ac6eb04561ab20cdc19b00fd166e2cd874e8fc315d43f04b33996a21f21cdca7d0735214e0ef88948c07110c301465390a62d9c3298bfe95e7110c56fc313115114ae294852a959f02dc4af81d1053e0a3c5524ac3870a0f1a1c7c38f078d2ace0e081c701662a9207ec1e901f922ee00b807a8f5315dc3d448a983c622a2295c52b0a5a22ea3efc5770fbd28ce20b80b7157a282c519824c955f13142cc4aa3852e07a40584a9d82d201c45c84a918a3e13043684a8f881e0fe2541ca9b0179088e2a08222877b0ef439f4a79814a290a2a8c5750aa11136226844f016129c6593834e94c311341964a5f8e760f3c3a54a3f851e28fa52bc4070ac5294e644851a94a314842ab83870a35293e2908c89156529162bb8038816302e405840af882e1454057824c8bcf179c12649ef8ea60f3c3a149e98aee27123f0c5770fc10f4e3b283d30e9d0ffe1ff8d54816302c400f49998aea27ba3c7c38f0f1d257603c88f9883203aa26fc4df00f21f02312c4110c4909060f18169048122a60b489e884830c4c1bf80cf048210021ffc0cf07fd1fe630780ea8fdf105c10880ef007e183a3e0c41701d910d621a88f906560cc456745a58b4a1fe226fc417049a08441c484de8b4b048c3f744df8f820ab2118c03f055904ee26f84a904c61094252813b0b4a1c7c2bd82308d971b2c34740fd81fa083a453c8a70aea22a2365c0a90d9518962628642846308c41198624914b10fc2978a608c4b189445245a58b4a258a4a9c57b12a5256e2628cb48cb715d432d487993e629e240fc4c509ad08a606782288cef110c33b462b88322c0a312c879103e0acc4ae45a58af6256a15fc16704a908ee220831306fa0a243128999057e18ac11d85a49477006451d42ed86fe0bb2520c0830db200f42cb4293852618d221ac435159528f616b8c52944b13042088642941f077c0ff4a0d86f616520eac1d5041d16ce05b85b30a322eb2505c0b70b6614641264a0797962b7c0ab8bba9403103c65a49ff887e29124fec15717d527e628c83c683ab14640ea49f789860ba24e8c0b704d5257e05b8bad0a320742231c28908c521d60ad8b1c8f83010c51e465b8aee257a32acbd904950fbe2bd8922851b078c0f0887484d7105c10840dd8a422a6c1d487c0812b025432d40c5818a038406f8bb2818b000406e8b80812b195407180dd16c901b60e98ac480130cc401682d304d602541f7828c800f0314004800680cf019c0368b70927b) (ReplayFast.packedGroup 6 0x145c06c817b04aa181443e841d159a0b4c41088a701f61f143e187b50cae1e42169c7850d5e253407dc0fb118502060af8081008d03f605582330106081c16980fd06b6032e51283fb01950d6e05580830466099410382d315ae129c43481d685a729e4253429598f20b8463942758a8632e41e3426985c6230a12cc0ab02620756094846f03a9093e09f869883ab129c4f5878f003d06fe3f384ea836b227c5ee82d717c106c644e8ae682fb1fcc3108bda828f1554228836081e32b640aa8ada8197148c59e8295054a2a9400f8a6113d6129a058c1b5157902ae11984a88107018c04140a1899a1dba041ca6b010600241fb80a10b6612a2050c00901060fdc05b83f9057a105c254812b157a04c403f408394d6020a04ecbfb0c3e2be2041c263001212a451983d50316186c5ba8009095228cc04184710a460f540c5870506de11d406d81f90142096c1b38b4317f6311c5f28027013a02ac1d885c301e230ba050c009095228cc1ea818b010611c4321840d197a148c38284a70166081c13a879310f9020e131800913a2020c5378951031612a430d8b750952129c00489d1010629bc4a8818b01b6096c29181d90926123c41180a10ac611cc058836718fe2d0c5f28c47185e00bc0ab80ca8163148c41b40a193a2254425381d9091e062c291856111d608141d14083895200244e8808307aa2b2a041c00913a225440c5836f083212a42608642802325bc4a7836912c100260df8263046600243c08a8f03a900260048011003a00541318233037e148c254812908e21c341d683ab0142122449040098022098c11984a9025206fc1ad83730022098c11980830012196c13182330952113c09482150ac210ea041c263046600242538011095204a40df8015003a1c340f48523074a175451c400984c600441198009025212a2004c1bf04c6004400e80150e1a00241d583ad046612a423880a10912020a050c233095211c43218555104d020e29189208013098c11981bf0012004400e84a906b60b1c012c37303b1002613182330952165c12781bf06b6004400a84a710d2020c475855b08f611ac22e801d0e1a07a429183f9074a16c424185d50922123c2a881d708720094004878b0142056416d8c628013009446a8a1302aa2ad459080091645004613181bf016200420a1c71f0e220da438c40fb812a055c32940f38aea2102058c23309520a9c23a829701621c32008c1bf0ece1e5413182330a4612a425388eb0ac22af405c820708a628e41318233094e148c0df84a90ece23ac2b08abd040e156c23580b91912146c248820b07f2286c058848304d20d6c434808308f6165c22e824f08720042050c02505ae0b845ca878b156a31040a18c828023177c01284310096096c0be81b10022028450980fb01e6085c0a385cd1b2e15b412c40f3965a0b4c59740a185ae0b8463a8b95182230b410b850880231f1c01281b101e623545958aff163e284c49b802b0142037c00840f391de024c07b85c30b7e34c41d780f3175d093e131822504b6093c384476784c6082411981bf095204c44988c8907f20832394c8d10af6238a246c2e505b62e5a1b3c48d0eca0d9c39444a1967e128431745df95121d9c4998af48913122443b45bd991218d22b2c575166912361b2836b0e5d122651585de85bf103c2b141cf96320b5458b41c7838e2c6c1718c52838f0b9416f8b16837f073c0df80f5038e019411985970951073e0e78565037e29ac25485970bca12ec1ea83f70aaa148c2b1833d15ae2b320e7c565037e29ac25484bb094e0f541fb85bd0b0612340e788751491073e53583f70a4606fc2aa85650952165c0e784a70b7a122454183d508f20404566c63f16c5068e0d1848b0b7915962b28264911f04fc329487590ea223c5898159186d21d6627887518652a0e0218a82950f2c4c62382db188529262a886ae8e4311d40ec465b8cb61c82411ca4916392086411856d1041292662a82e118b528f651e8b1b05b22c6251ec2dd05ca315a4b8ca3d163906e658e8c5905b6316a0d8c1b1037206dc6304025804a25c20dfc1bf04b62a0438445278aee1d8a1cdc575108506fe03181be817b006c00b80bc837f06fc2128a48837f06fc2a483d504c6089411685270a9619d43138a8707ee062c5248a25159a2ca414084710c86101c2a4857507362202594c54907ee23ac2b08b0186e610ea566ca49037e2a1c2a483f707aa062c0968a250262020c291826308ea081410484a7159a2c0429e83a30c7e07643474b018a920f541fb863f17cd2b360df854907aa0fdc5248a871597062c5128372949306fc2a484a7148a144a51ecc5505ae3162514c575115d16b619880048b03064c2d64267858e07620dfca6b095206fc112858104cd286e24783a28acb29ac50d44618aca1e0c2bd8460943712a409681d684cf075c1334a13961e2c545648b0916222c3423e800892e32c6c58b82d31631009601282e105b63142012ca3d18ad008e0128023000123565658ad105a62b3207bc09301ed1d9e17082d717f1093e0df8a6b049e1d9c13188270792103c108820909522cf41b980c30a22142c20781d511aa0762413c40f09520a8c23886431602284c0074767837e29ac1278263104e103c0ea84a90ece24c459e83729263103c4984827837e29ac127840f03aa)) (q (ReplayFast.packedGroup 6 0x222c446889108c622220e0c52b0a460fe40e0822b03ba1bcc0f5423f901220444058463100d07ae0f5854b0cea08fc1be88790bb610fc479423f91fe08fc47d41c18a460fe4379829f044a08ac0e08809101a201c08a8a4a853f1bcc295852307f2152c2ba8675120627cc47b429b8aea245a0f5c8fd120a296447841138a4601ac1fc8205097e154c096844b0b2e114c0ba81eb007e0a84148811304bd07ae0968597053607ac37784a6853704b4553420580d60814251423f86fe296a114c43f124d0816551812d001208dc11481c083d307a445f852f11b507a62988533136107563ab837d056e1db4221876a80d7128c035850903aa081413141d5853601ac0f5823f0a1200fc20f851903d21bbc3378517042a13040ea4241952224e211fc1eb03d2145c28685190aa6148c2cb836b0542129a114c3af0b2d04a629585770aea149c4c5858d0252243c4e28a7d0ced02e605c84c68413152c33a862702531c541ce898a817308ac2c6406b80d602e413140bd853a129a042c57911be251c11487e880d724e4251841f00d6142401f80b9038204a414f8553144a02f404281d5841209040ea877e841315941914085889612ec042824b064225aa0e8c1d11089074e11f85968173128c14d806b0412148c54882370172074c01f8225083e0c8c1e983f083a702f45488553089612ec2cb83690227074c54140b9807e082429187950172280414f85b9097605fc0a8811287fb0f2c46843d7887e1eda114c91f137608a44ea420f87961f720e8c57d103501ae251806b041e074414dc25506650746291847306d104363f5857b0fc501c6338897880d7083c08a807104aa1e0c16281d1044a08dc107811500d601c42a9862d04aa043414d83d6821b1e0c362810d007d0a6e0e882370982190c01f829b041e0fd423c8b27066e021c18443d78d8a1e0c01f81150aa6148c20d8563097604361f8857b021901c6251806b03a208dc12d82250aa6289403883230e120f4e12081d58d3e1de437e86ed0eba07543624323864615d41eb43238a56152c33a86390aea04c4540875b06261cba169c995062625ca038c06b03a208942a98a25041e27c44b6862d08f20c2c16983d70aea01c2169c9f112da0b4c038c7310d3e1bf4376875d00e21b12169c52b0a9619d431c857502631cfc3ad86fb09b21a72042c62d0c5d01ae212820f022a154c0358599064501ae0e88425041e0454112806b05a60f4c042406b83a208dc035803f084a083c112812902620a74644820d0792146c1fe410d907a271c48881c50219146e295854b0cea18e42ba85770fc2149c38a8977136a243c067865080d7083c0e88425022a01ac28d83d305a5146e11282d3010b14ac2ba854b0cea15dc323883b137e2714324886a80d7083c291862d0aa60214225806b0c5d052609481310a8e322414e81488a1315e4546423b927a299c4508925125e23b449a89470e0624ac299823a89bb154c30d44cd907223b2124c7eb1246092447185d9137907560f180cf03a90fb61f6867e895b0a0c395425984b225fa248c9b113260f2c4e3424b8c5a092a247c57d0af61c1a246cb6d17420002244c6ed0dfa078c244439590c222844a1892511da0e5449a89470a622bca244c6ed0e621de43a887410a62120e21f837b0cf90ff63c187310ef21d443ae877f06fe0ff223bc57d128509064ec897f11c626cc43987eb137a0904491446b899612b221cc93b129501c6038843888a712fc2c9824b002e0c7a0a1c367028510e6067866483a715a418f81d285ff0bfc105415d92f626bc0ae8990886305ec12544278aea23621fcc4bd0da10f4e2ba83d287af166c3c143d580562e2c0138ad2878330ac61782e1160d020e0418ad2853f02e414f43b189f222ac3ba43af854e17021d5c6df0dba1b9c36d86e509fe1b8a1d2c37b084d0e8e13c84ea8023321c008436b8b2e12ec55d8654853f322414f40c98aaa03221b4c55714ad0d8663c8b3105b631da14ac29516610d6e1e886e286470954169c783058b15ec4d4891111a227044db89c703c609fe1bf88a484b30a244cb42558aee287a01fc063007d08b61b588ae843f150c48641d58996180a0e3c0b701d103f6371857b0dd50366389871105121c6a01fc03f04c502ce2ba87f68157071c4114083891a2e6a01fc083084602cc055803f0466020c06c83fb016e172c26e40d98dea0f5c0c540b38156155c2aa80ad8646003a055c0ad007e186c05540ad8106108c01f80ab01b202cc11983fb015902ce4e7847705d102b60418233007e02ac06c80ad08ea083c28689f9158228ba056c523015a02dc059820715aa1e3c25340d9810608cc01f82650156036407e856101d103f607e8517040a085207ec523041e18ec0ea40d98166082447580cb8ac21fe201fc233045a00fc2aa8557001e32ec254821f0a1e141c2ad821519b228844f240b199760f1a040c76f050e1cfa036c2dd0c9900fe11980830a4600fc102825880a7094c350403f8466020c05580fd041e02c40f480cb0466020c13280ab01fa02c4107803f07f601b4291847100a501b628b8597042a0204307841d07820c8c13f403f845a03f410781e90296145c28680ab0162036411980830a4627e4253848b058a1674505808108e200fc2b1825500da0c7c20383d71599095628689f903d2) (q (ReplayFast.packedGroup 6 0x2342bb886a811b27a42bb89b5119e1a24343813f04560df429484bb0f7a19d433d86270c7216542e9808d053233340958445088e00bc08a80d104de05840b1859103860152095c4bb08960df420082990616092a079c009002201ac059898a816f112c01f817b036604b459d8597040e215c37740b3807e02dc4e7841714660f940a4406b80120044210803f096e154c2918705097614ac2618413016603cc03584270256297c11587bd0cea189c2ba8a7d14e904ae2ba899080d701ac09586e91452110c44c857510aa231c59a81690626169c3de412b84562a042ba8a7d025501ae035857512e501ae14d8a770aea110c4c1898700d62192079c4210aa6148c38284bb098602cc0e9825f082608ac2ba8909079e1ef433a862714e60e72059c81301e60a7c29581371002070429580b30aea210c5798834826f20b43f887fd105620a4221806b86260dfc45440119272002409b857900222a7c11b85530a46199c312817f15f601aa008c939002200240c681370af2108411d4011801205740c68579153e08dc0d18ab103a20fd40f78439093600441b78c6e83a3141424d821e8347002409b8579153e08dc2a9841303ce076c0bf806b80d607420c6c237159e1834254415d8946090451a8009046e183409b857902f6299c1ca4137826e057449c417b925a129a0aec0090a46199c25d84a2801310b4004414590be216c42e885906fa1c02098c575129214b42bb8527131621ac4e2890f136a2b7c4bb4113897e044c2c14009819e0024212847b08c1044e2018cb4821b0dac3e9837f0fa9033e2128254817305ec5ec8019072d02160d184a880e3109449c406b8f0613342be8861128e07140b48c5c801300240358085028a04c403888b7117e236c468810d11a613fc06787fb116101c60358009010a05140988229017227240f4811303c601c426288a3130a1dc4067893f08821244265868080e307a4107807104b1051604280b90226002403585530c4a1dfc37e81450ee2107c0c641458dfa148c2618369130a07a43bc8443028a081445f414583c604fc221814509961e0a042c08500122a54042858d0012044c05c8085026201ac0f5898b0a5608ac0f1815d0a961314451867306460752098c009017201ac2a984c3025a2d144ee8ac5131a16dc2d440858946154c03580b90012021401f8113041218942958523098604b44968369044a08fc09882491132152c33a862705560a6445c424984922acc3c3837d0255092609684c30a9619d433d8627062e0aac14c899d14aa2682098cb390aea14ac2a586750c72261c1698130847f04b4261852b1526152c33a86270e7a0a64155899e84131894379852b041208fc0e9824904bf15d444a42498456152c33a867b062e092448989f311e5092652a86fa847f240448a88f51232118c48342098a56148c261812d125a0da4112854b0cea19ec3138317041208fc1558299120908fe481888b14aa23fa104c9010556241a089c6af098e20042a9806b010a189405c8009073614ac01f8209047e20fc089824906f615d4419424983c6173c14486a6847f08fc40742098736148c261892d06d208944098113038204ac07941c186fa20c2095c4430b2a15d433a859b0f79044e2ba882e810b24e400480b900d6154c312841f0af207a44c28113010a0704221812b117e225c102c7b111c622c423588c8825713340f1812a838311dc4eb412b827e110c0a283b50996180412441138af20742004c06b094604ac551812d001208dc4af40b98a4601ac25f80b91692081408981c103d2082412f82c50642043445b43218a4612fc5a487fb00e3078c49f898b0af601c44e389a905120e92162c99b131d097e10481c103d2148c03584bf01722d2410281130e52148c25f8b490ff609660f1898b041e097c4eb89b304b227fa12fc57b00e2271c24189a8841f298c4e042098a4601ac25f80b9169208a40e0c20500d602e429184bf16922a5403580b90a4612fc5a4858d00d602e429184bf16920ebc0e0852b00d6081405c8523097e2d2408982090ff605762a586750c4e15d44cc89f302ba25d421f8a0c8413148c25f8b4913150706291806b097e02e45a481ea822712fc291812d089607042cb84a705420a442c9825f154a05d405383930a4a0ccc0f784a7125a089410440b9840a01ac0898321017208a43b883d3019e0b1410787e2858b0f4c086893f03d226142dd857b07ad04361fe88be819f08a41e98985021a1ca40f485bb019e1edc314843f08be0b144eb43d787ae271a1e9c1e9130a264c3ec88b707ae2622114c3ef122102e61028113152a01ac1028113064208a44cc80b906450ebe11584c6864714ac2a5867513160c8c3ef843f06d616543d4436b86fa0dec3ed43238a56152c33a86390aea29f41918595118e2bdc45e4323887e27a2190c4bf0a46070420d8cb48453044c0f5c5750aee243a0e9c5751205070609681d28227081429183f90226070437e8771031b1bb40f4898503c61224559843f031a1d0414487308383044c29183f9040a14ac0e081eb045222642b2829b10f228a214dc575116908a659c822904560a6c14fc57510490a6e2ba882f1066118c420422983c6152c33a8627045215d40ae8a7d14b508a62ba862702ba261c114898283d715d43b741c18a460fe414d823f0382) (ReplayFast.packedGroup 6 0x165c1928243030200943bf822f0072076c5c840258b2e0f241a8820b0a32090c0c083850a1614842a9849f09320bd4012868f047e1bc435b8711153a1c72012c3c9004909262fd84c109ba0a8c23782110f7e071a122c4550daa15ec21286cc84830d342fb88aa847f1c5c38e83130e2100e601c877e847703d4390422f8e622dcc34f4137826e08ba116c365045908de2b7877a839303ac1c181c8846b239446e84cb11c108be35f86cf02321aaa115c1510a7a1f32114c2cf0c3a293202ac4eb08521f9a006c2dd07760154006858e83930d1c0e4807e844709142174221867e168c4a285e4818f0bbc163400d8c2a340415d800d018d01d64418074843f1274167421388da2a6a107c3d9065609b417985908413289c3a241c7817e02ec052820a8337066c24f8a368373119c0d6c335073d017e1b0805f038d06ae62d8c6702b22d0a0ccc6cb0e25062623a82a88023004443a416b802a161a02fc2e505ba31d202bca3d0371006e00e814b002e017c00d85570a1e141c2aa813d1442066448581ad197606ac24b847d00ae1b9a00dc5530aaa13a400b805f17ee082400785570a1e141c2aa8017003600741858cbb157606ac24b818902d60b54180818a8413005c02f801d0296154c2aa84e90a1e141c2a985550332138c24b8279001d081e0b98cc6840b105c3c641fd870a0f9c29c8a17052e2ada0f8ca970b5107be4ac8955084a254a0f6c1c5027e08bc5014099838a02620f5c11f130217842f883b3143213f44ef4099823202620f4c4990275078e543831d05ca0b6458740e9882e03a208dc11b0b49070628f81c083b71b140b486fc824b2954092866a820b0f141e1810483ab2dac15a809a83a728ec08241b5866e0ce2008c1b503a607540aa801107762bba0eacb0f07762bb20e9c78b02b605641ef41b5836a0eec5f489fd15e107462b7874e80d3258c2b78068838f2cb416c8b2e8387093c34641c18982323a0dfc37703b106d60088c348367230c06282db0c9906c618382fe834b113436b84d301a503160628c05018a19045d341a38986165c562419b8986113c0938214831b155c205881e830f15ec4d2411b823e046c42641838d3a15ec34a4137826e1a8c08f86b282f728440d2417995b22eac0bac09514d105360da81b0829315ec3bb414589ca0ab4106413782461a92098c56f0dad04b636b856f089904ae51f884a825333544238170822f0b0c1d14113803a17ba084c1e110a502f60f980bc806700cc2d1830881b3294c06c40d1849a179c5c1820a817b11640bc40b9854616f2056c40904e502361138aa0810b154c174404f87120a4a024c55d0aa6155c217843b0aaa0db405640098af2012424d8009025a034453f404984ca01240278553010a27dc0eb4085825a002402787d1009215240428a4509cd0216209842107ee2c02027c5490092002451884c311d621f4261851f0e0a0da44b28109001d0126004812d0252112451884c302be168c03281a7009228dc0f681828093130c0d3844902be151428f85c7052e01240f88ac514a22ae44858111074e158a024c55902e6293a004c08d009e15242aa812d0a3e165c004829d08960a5c15381f10f5e0214527804909c221f2046c5490b2e02f4004c009009e0232004c44b0b2e12ec096800909360a8414881f11462044c4438117029a088c05c41138976013c28f85490226106c59941138b2e0024150812d052207c428f844b146212ec2c98175009e152410983928173013c28940098b2e32f42aa8009148602e408981e70b2e112c25d840d028a0982089c549009e12ec28f8b330172013c2a484a70a3e106c089887c817312ec28f85550ac604b42cb8cbd0012290c0278549017210340f6814881730fec5208acc809f05ec09681370976155428f844b0b2e04ac150829103e20da405c8117084a013c4f740b98a3e155425d859702560da4148812d0262150421081ed017225aa098c4bb0256126c22585970a3e0da40df412b8a9204dc25d8597094e04c40954137826e05ee25d85550a3e0b7a09bcb6f084a12ec2aa851f0e0a00242a4857510fe2204226813682bb0bf417c4149889612ec51b87e708610516073819504c904de27b81fd0a9504c62c1841f0fcd04b62bc80090a9208d2095c56d07b61c8a094c549094d00262a4800882432f345708157177900260048a6d001229fa08bc17504c103ce51d8cd280e333a46a0834e80130024110807081a315042d440b784ce04ea01fcd41087500e63ae83130e6100463c58b1902aa2c8a004c187085600243c18009084a157a004c5650a4600440048039083203242a9865f007e034405b858d08320fa41f6836d0dd2198c3de89e30cea189c079811b0ffa192c3ff40f390a2192c42740b781a2148c00880090072106406485530c36197c194803f084a02dc26380f30a4e023422081e30a5a0b443de89e30cea19cc08d8121022e191c32c85950bf213e42d58b25070215dc43340f3898e14b4293808d028a046c4f140d1801200e42a9861b084a266205bc419038d01ae01e819a807315dc212803900d502ce2bd88cc811b15d41de406b8946004401f849b002200fc004806b0166023405b8b3b014e16a429f8128816f02340358009002202cc098408d80d6002400880b3007e0b4425080b7098e07ac0798575077a)))) (q (q (ReplayFast.packedGroup 6 0x384119844d094a130c0d38055003e043c2cf80318b5204c200fc2630a721294530815f0986069c29d82330a3a00c464e8941003d01562528a6102be130c00a82a5158a10b402a40898d16091408c80890be6280c26d40898112260422640e1870a172464e83c6815314ec0a840438a760544004801300860384054406d84c608cc29c806d019a135c13182330a7201b4364814d03b502a629d82630a7208cc11283c706f214641c682450386090c11783ff0151039e07d81c281c3004c131823301ce018c07040e794220b22070c263046614ec0098043019a00242c485390a3a03840b080e704c9058629d81c303b61234134863e81cf06bc16481951175038631982c881531d6409f86e080a7014c3464043801214e40098263046614740218065027a02a4175827101c2097c0e640e180ca2b6c5ea8bd305ca076a054c26300ca14e4119806d15b62f545e882dd03b5010e00982630466010c03181cf03b501b656180be8087018c0ed82c914222f3c56d82e317a90026166853b0dbe1d2c09f815103de002403181ce8013098c1128233048a004c29d86df00da19ac2f983110e9614c409f823d050211943a4815104c6019429d86df03de08cc09e80a900122b6c16e8bd08013284405f83ad008600243a98253145a08ba054c51d17aa02fc2a682a3031d01b63a5853b04c61b7c09f80130d2608cc12281ef014e02a4399806301ce038403680b1068605445c780e31849039e1658a85100901b600980630e9614ec36f813f00da038629d81ef02a2015a036c1ef0d26018c29d806d068602c60a881ce80db029c03688ac813f01943d38210811f047c14481ff0be617d418881b88027027c12c80b10a72004c0c38a308027126424e826304660814154808f002625f403080e103960582047c53b04c608cc24e8499040a018c13280e1011e1264154851d0396058430c80e682c30dbc0ed836702c1072e1b784990552047c03481d9091618dc0e540e7899e039a0e5c11f0ae1066e58a8b1109e62c2a0b7c13502dd05de0ec81da82df0dbc0ed8367026e05865888c3b05c6311a058c0b1013e1ddc18a8421046d040e1598762813f027c058849d0e95027e1318233044a14ec081862b013e058428e8419168e135c2a9842e813f040c29d816f0a06006c04f416f820614ec131862b046608940b0c4c50982091436f86bb0e9229ec3a6410383de02c413182330a761d2c24c82450dbe1c9c01d874881fb077c03f40b18a76147423d80b102c2040c252895d098605bc17480630e0a066c07e410382c2096429d810282c302c40b08a3081fb053c07e416188f6129429d81fd12ba066c0a78063084603f61b78161027e03f20b0c1db08f6015c64e80aa81630964058849f02c21b0c12c849f04c602c429d822505a2058435a80070d7d058613182250a760584091817714322aac0ee86e5045e07ac0b3824682ef048c2f983110c921b920b0c6eb140617cc18886490edd040e3a786df02461aea059cbd300022f4403b8bce8163096413182250a7614742a6849f02c2040c059876f01621bac08f847b112612d412086fb099205dc31b8d0e8167098c0b0849f05a2096411280b3000e06ee2b7842d0ee5061e28e80b18cbe18ac64c818d016102ce29d8187016614ec1f940b3884202ca0c3c47b0a7610fc4ef8645061e15bc0c38425083a25743fa86e9119622cc11a8660830f14ec1334161893e0b440e8874f04b2098c112853b0a3a09841378007135a199c0c34007827e077c298843f023e277c322864f0bf20c341a98219043611fc2408161037613540e5800684df1474460866704cd098629d826111821094133c57b0dc5098625f825904c226b4212818684c310fc4ef8645061a29543a642098032004c66189ec82df14ec2aa855700360c94031820902dd02c6058800e84bf0cb454d41a980c6062a081c53904bd00de0d480370205097e50b825d85de2b0a12cc2630466091212ac34106dd089e1e689da839f25c40e782e305ba31420bdc227141d056e05486dc82b305ec16340f1940e03c40ad8159176d007e1c8801e812f1dac34b888f0dc9024647381d50b91022e045809701222b1a045cb0501162e02127cb7b17020cac5bf424b8a021e9c2e442498f3a1e8c3cd423f97262e6c1718ad0847b077c255422f845e1bdc2bd86fa845f08bc21286fe845f15bc37d421383da07e628e8411098a2a64281836908ba07e40b48063023e03e40898327001d07b6361856f084a1b1a0d6c11f040609740d685f483b71c7c2b7857b0e46109438c41c78af61cda0c8c7bb05a203620c7c043142202ec1098a0882d31ab42b7857b0d6210943544123844e07b2038c50100e1045e22b811681c3104c1f58b00811f15542ab801b157d00be091844103c205a46a685af0c4617cc2f6802f01120c642fe8191031e12bc25884ed011e038419781bb06be347a0c0c1e1024635342f985ed063217f432e8567047904263038d4c81d3071408c8607143101fe08f84690cda07fa01dc285023e247404640398be60c441d88570804b091401287470eaa1bdc3b0828d04fd00962bd82030e9e1d6c3bb810906aa0bb2004c3c904920024290889b01d202d403f80ea801314840048553118900261e4824904220d441058a11038e145428c80150b8e010401d80350012) (ReplayFast.packedGroup 6 0x66427a81df01d2009c0c882870426071a013c013000a002c00085370932127429d82630a3a08cc001800d0046089427a81df023e2a2a000c005093a018c00980050016003413182250a6e047c00188e90ba205940e282330a3a127424c8023017e0e3c56c80cd026a27ec5718027103e1314208802b00da2b94000807706ee2b9a015c2630466147429b849d0932000c0068023017e047c11288e90ba2059424584f115d5009e00182630466147429b849d0932003401180bf071e047c56c89fb01b22b8a011c11f044a092c01180a715860edc474848b0926121407c85d116122a6c0b280bb037a009c1f1836f0335008e1c2838f11ce1724334814505020dbc0228469078e2c44327848b06a62c542798164801b000c08f82630a6e0e3c24c849d0466147438f800d070a092c01180a711ce1724334814506de01141b38b108047092c38f811f044a23a42e8816302ca009c01182850e5d009e1c288e7082a2b0c1db85e7090a34dc5f64023849617142ae8023076e063c586402381222b62006c263044a1c7c11980268007047c29b8499093a098c11982250a761474001800d0e3e1bac0ef86d300761df43978023004f113439f80810359008e228838f070a239c0a384150bce05ac54d81f503ed003624e81db0006047c29b8499093a098c11982250a3a00341c2802304ea029c1db81dd014601fc05d828105c60b841f18635134d008e1c28003023e0e3c11285c905020f1c2348caf0c9e07742f1400d84c608cc112853b023e0034234864f06aa080c4fa84da801b126424e82d7050e0b8c52986dd05661cf425e800d03f2071a006c451023e04d435c8c4303d6122c15f400b800a127413182250a7607bc12c800b001a047c36f81df03f600ec2f98727062211a4140828717521cca006c00509321d22005c53b04c60894002849904b2029c00582810dbe03f43a4400b84c6004c0028499076e12743d382331422029c12c81ef044a14ec006800b0dbe1d240ef807f05ae0b8c007c2c71885003600282590932047c3a4400b96262c3416a82c7161d002605f803502510016004849f0009001e1a28308800b098c00280090466089429d82d1048a1b7c3a58749000e1d3a002c009002600142b5800f06760024002856b0a72098c29d8013001e2b0c17783510466284418f816b029e0bc417b849f076e0e641688225001600340118c1b182e0cc41274023804e008c12286990d3a1a340038696801b098c119801300120b4424f80050a7615ac29c800f15860bdc17782f102d6053c1a88a11063e002c1db8385073208940068027004609243d287c90f96001c3e74027970a2b245c38b890052083a011c02b01be2bf4606810b041e302a006c0671826022c60d8c1718322ddc1ab802d04da3054145800d0c21002e1cc85490016007e122811f0e55002e21a8157004e007c01182fb0015008e60f8b79065e308a00fcc550ed2316a007c3850a72003a006c04d16f9001629d8263008e08cc00980bf0062002424f853905a208942a4825b006e09141178d5503c217cc18885d3001a061400f800102a2008c17782f1000a1dac372813f15b62f3c2d68bd2800b000408f8053000a023c304873a80a705940de8264804700041e3809706f20e340118adb1186070a011c1e1000a101404783ff0e690086000802b02f1007e1318233017e033429c853b00420bc41e3838d003e01540cf842309ae0d1420d401f8342007a010c263046602fc066849f0a3a0084089803d092a008c18483490561008e28e82630466127c01e8105027100860378263046609141128d550bea0c6c29d805502a20404090842d00a6039411c8bc915ba055c5dc400d85a204d409b8ad9178e2eac5ce8093004600345e2843307c20c0c07b400d85e201ec07f8bc100422f0c1ae800c80472eac168802302e900de1318233002602fc0188009093e14e4112853b19d2140418282f7078e144401b8135012a1e245df8bc1178a2e7c03a8b9c806f00040c281510166031401b813f0f32185c3d5405582a203c2023c013006200241318233017e011c02e82c105de0bdc24f85390a3a2a5c132820900aa022202ec53900b900de02887d70fca1eb43d0811f11d2077c2e8808f02ca1f2c0de84c5006e207a062c64d091a01dc0624095826a04dc04a40478486098c24f8233026a02fc29d80430a72147402381ae811306bc0b981010cf1017650e83c680ab16040d740478a32145c0f983c705ee0bbc16080f113da0404023404382a6087412340318012127c168801304c608cc112853b014e00c42e480d309ea11343dd800704b100c6004849f0026098c119853b050200c406984f50f760904264859d034900c629c825d0011003e5a585c88013004c13182330a7614740048043014e02a400780f500621724069819909ea04fc09e80ab039e0b2402e8cd6806311d4252401f939a0d1426b400f814e14e41318233003e0154132819f094a0224226800f0b2e00c2007c98d0442003c26b408994ba26342e4405584c6007c05382330a760154069868b048a136c091844c80ab172447386d8803f029c29c82630466089429d8265037a007c07080d30d1609140448167035e08bc55585f30ba61134556812302b6070a00fc0a904c614e4053823301c2113400f81f10261007e1318539014e)) (q (ReplayFast.packedGroup 6 0x45c03e801902fa007c010400d84c608cc004800300020ee42078437093e044c3cb821f0611002600083b904c608cc024849f001204d426b800b833a0992004c03f093e002400083b90092098c24e81690466089428e815d001e02a40088563084a003405381d71532065c07581af017e030c1bc800b048a028411781e113961b4c3ba400f893a14ec0a8803f001200041dc804902d214740088563033e075a006c929057a05a400082630466002c09687b88017091408f80a0801310ec0018d56800f1ee427a80d30f7604fc4dc400384c608cc1228001077214ec0018411000e207c21d8d4106da001400d82c6800f000c2f4800304c6003c0058007001214ec000841102d208cc1128027017e04dc3dc84f50f76077c581800c804f009c001826300c6003c00580090a7600042088169046600a4108816b03ae052c00840298002000c20880050a3a246a013c58b0005003e13180010772002c00380030a7610440b48233044a147416682c702b214dc00d827d03ba03240ed813703f617d419a800d0f76089c39c400d83f617cc18881db03da1b4c341873c8017000c00083b904c608cc29d851d0bd229bc00582c7009e006c4b48705068e0af2005c001000610442f48a6f00c6147400281c90e09001e001849f00c600041dc8499059a001a004c0010772098c11981350932127c16680f5000f0704002c18b01aa0eec0b6400384c608cc003800b0006127c09a4003800e075c005849f093a001c0028009000614ec1318233000205a409b8225001e003427a8026801b00344fa83cb0be61ce435c8a050e75003e0b4800104c608cc112853b005204643458bd702aa2f5424f8043001d00a65e38c370d160714226400b800600240028007001600041dc82630c7a08cc031802909320ddc0ed813716262f1c62381e3089a0b8427780d71afe30fa014c009000e00041dc8263000618f4002800b00c605a4119853b02a2076c1bb82cd03c6015c08c81570d162ba2005c0010772098c1198cd7026a1264165802a800f002c0038001077200a424c82cd0057076c1bb823a8053001c00083b90006098c00580870466044c4fd82c7005606fc09d400b8012002c0038087022a15740c68005000605a400083b904c608cc29d851d0a9a127c24e81d312fa25b409c809b007a00a418481b5005618dc13284e7012e064c0d78585045e10f40f0869a80570634015402985e229c2003c18d098a001c6748063034e00a4015c6f9000100a631b8071093a259a003c00b0aba06340c2800302d200041dc853b0a3a10bc6548023000e18dc31e81db06ee035c02f804b03c6076402b811d06920cf40ab81b701062d0412b8b42800f00041dc818d00060024002800b0aba10bc24e849f0a3a14ec1318ca9004605a411985a9152e08bc11481e1000e025c07d811f021a229434c4007931a001a011c0f3029500663dd84f50bba047c0f2400b831a00041dc851d12b610ba002c0090c16000c00284190a76098c000851d0b6a18ac0048169046608940058137045e078400c86bf0da61b0200cc22f00321db404c876e803335342f685fd13c20784442802f0882060434d8684801704d41dc851d001e288c5e387b90c7a087c13d82790c6614d41114009800605a400082630466089428e80a7017e25a431584190b6a0024002800b004600a400780f909ae00ac52383470696006405280a3061232b42a6845b153500ae0018263046623e405f40298a3a197c03c89648047016405f400f8232047c25c87ed0966218a005c00304c608cc05f8005001210644b48001077218f415787a70316207c09b8b13187a00a416b800e800b00041dc8005093e18f2004c0bf0c322574099400384c608cc001802302d6002405c80410bf50026131800300460edc004841502d20004119853b0a3a076c015811f026e1b9454c802d001500ae0ed80010772105404f804f058e0ddc0f1402384c61054004809f009e00041dc8233049a084428882a3103e04d401187b303b604dc12a82c703c5008e20a8211049a144440f82a30502000413185d7000608cc112822f026e35342f985ed0622332c234869715ee1d5a001c00314ca09ac3e0834b192d000e00080030c5600240b4802b0046076c016c3d102061d7a011c02b03be029c131851d0b6a105400080030c56002404f8169046608940058135004604dc2998b1302f617cc2f6822f062200b43b786bf01321db2016c631040211a427d82d7077d008e1318233026a029c0b4822500d2046c011807e8057029c001862b04c600240b480010466089429d802b0016212410185f306221b942ff86e880570d6c0ed4009882a05a400082630466089429d849f093a05c466a80a706f2144440f80090c5600ac013853303be05ec2f985ed06220adc016876b0bfe1dd2016c1df1396110c3b6402b8232047c424887110de04944364029987a008e06d825b162600a45348c1c8013098c24f8233082a3354288881f02e2127402780090045009e37286130dcd008e1318233026a0004131853b046605ac0a783b902d2075c009c2cf002100363b0876502461af2005caaf0a22062c3d187a6800b186c24f81a88007186c2888aa8800305a412c800b000a000424c81bb0edd000629d8263000a14dc0058499093a004c11982250a3a000c00680230002) (q (ReplayFast.packedGroup 6 0x98c004849d001a000c0008005093205a4119853b001e00041dc80090932098c24e80f500060014154800706de08cc08980b70016205c217400d801212740318263000a05a400380010772002424e863d001a126400182a907aa0dbc119853b04b605bc0ed8143001e06141e0823f01b601ca006c0090006001c24e836f093200141548001077218f429d8ce90019002e0028009093212743d38001077214ec001800706de0aa431e800b001b076c0a18295013a0f7405582170019002e1318233000a002424e80010772001c31e81a90a6e14ec28e8487153620740604009800a001c001816900020ee429d8009093e18f41b7800b03b6050c37180110ec1002e29d800102d2000c00380050012127c1dc863d001615ec38f836f02861ddc008c13f0572316c6ac8c80801714ec004849f0dce000c00280010a7615ec38f88b5115e08b44d1400984c608cc122853b000205a40018007000a0044004853b04c608cc00081690006001c00289c30015004629d8263046600040b48003000e00140a4800b848a1d843af8009877226ac3278355011a0eaa002c0110012001440a838906a200041dc8417000e000c005849d06de027c00c400b8012001413580b504c608cc4258011014e0d44005853b00020ee420b8007044a05440098359017a04dc01289d28027002c0048005102a09ac05a884b0a76054440c820700160024002881504d602d4425853b02a2206428882e9071200041dc81691a1205fc0cb80128023001c0028009102a127c00083b90006105c04f8389002a076a002c00900020ee42808011093211c4268800505d1004629d8011002e12740a840178a760044001801a8023098c0008003003a12740048499002e15340578b6b082e14742ac801f0a32179c50a82710282140400581690196004200fc74304ee08c40774017801200740018499093a02bc5b582b504c6153429d80010772001c11982250a3a07dc5288017010a10ba00bcb6b056a07dc140855b002e1d0c26f8136803b098c280854d0502002c00480010772105c003800302d208cc112851d09a2001400882e908e21fbc2f580a7016a0ea4147812b0222255c00b8137153216a443d822f0072355200bc245045e12d44e9400b8012105c005801708ea082a00bc00b0012144423982e8801700241318233026a005c40a851100160ba200cc0b7085d005e1318233022604d40048001082e000c28e804502720ab4083854d0a020bbc00280dd092a03b200ac49905961e7a004c007000600041dc853b0a3a00242ae8409085e006400b8151092608ac0a5849d03d20e9c00a837100c2076200cc00700121024654826300020ee421780030466089408a808704ca0dd40eb88d7035e00640898023048a08bc00f89d3050212d200cc49908ea049c09785a9100628444b5401784ca098c1198021003a005c5088019100500860038009081232a41318001077210bc0eb800306ea08cc011802102d6342419d83ad003e12640f881a2804300041dc8023000e0024204842f04c6000c1ba853b037a15840b48233044a006410685150a320854121801f00a233a4031849d048a08bc04b811f0211007e18480b68033001c00181690a02168c07d8182801300041dc82630a76001c001816904661474004851107120e1c21780230032158c31b837503ae067c0f38a99033a139c24e809f016e04ec1d481e30366007c346824500761a5a00cc0090712098c119853b003233640a5802102d6084200cc0010772001c004838704c608cc217850b07120e2c28880030a3a009c12880190422079c54c81d5093a16a2013c0010772008c0b48021002234241084023843e0b1a010c001077214ec00181690a02031c00881510932127400dc2b50295006609a825108ea0842004c263046600041dc853b000605a410585e7049a284405d816b001202b41ac81330032006c04f80d11afe1284008401b8772127410f814f0362004200cc35903ad002613182330bce093405d816b041600041dc853b000e000c0b4851d195210bc2a985010b42063c54d849d093e0bbc661814f06b2075c00840078012103c003800316010026003800914de000c1b94009800e000c0b4800104c608cc29d80090932003e15480bf048a076c007801b00321b7200dc3cd17be294c25640198e4a00ec39c400f848a1eec27a811f13ce00ec3924009800e00041dc82cd04c608cc00380030002089429d800901a609140ed872d0dce1cec0ef8283079a0e82004c263046602fc003800302d2000429d800906c6003c0ed801905720a0451b800d05ce053c09f869117a22e340718c208033001c0318363000605a4000853b03b60ae4006813f0161003e0318363000605a4000853b068601f400a814f03b60ae40e7813f001b1b6c5a786dc8013001c001800919d2168c0bb400984c608cc05f8007000605a429d800900ca28dc0a781db00ae06240734009800e076c03181d8800f0024007849f0a7600041dc8263001a33a40288233081e104c05f8407093a000c0b48225086e140402d8017059e0c7c00380bf048a007c08f87bb02f9003e043800d884a098c1198009081e104c05f84070aba158424e800302d200041dc82250a76147412d800d086e153424f8023001e00cc07d8be6801f09141dc80bf05a22c9c16784d1002e) (ReplayFast.packedGroup 2 0x1842500021d942bf800480030004247400580021c2a001c5730003000c00082628007000c0678a7e8003153c000400386661e0c212870e8003002424e8063001200042498003000e12741b78499000a0aa40bb40018012000c003849d06de00041dc80050c7a05a400680f5001601ac0a181aa8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20920 : (runProg 6 (evenMask 217) (s20920,get4 s20920 0) p20920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h76 h79 h84 h94 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u80 := (R u111 (R u79 (R u71 Z740 71) 79) 111)
  have u77 := (R u111 (R u79 (R u71 Z746 71) 79) 111)
  have u75 := (R u111 (R u79 (R u71 Z749 71) 79) 111)
  have u95 := (R u111 (R u79 (R u71 Z751 71) 79) 111)
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s20920 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5099 u84 84) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6032,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7299 u77 77) u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3593⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5416 u120 120),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1712,Z6380,Z1712,Z1712⟩,⟨(R Z2637 u52 52),Z7823,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3875⟩,⟨⟨(R u65 Z840 65),Z5547,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1861 116),(R Z6785 u80 80),(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R Z1074 u69 69),Z5754,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2100 57),(R Z6941 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3317,(R (R Z4900 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R Z5136 u84 84),Z35,Z35⟩,⟨(R (R Z1390 u75 75) u95 95),(R Z6112 u80 80),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R u111 Z2433 111),(R Z7416 u80 80),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3663⟩,⟨⟨(R u1 Z398 1),Z5441,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1754,Z6492,Z1754,Z1754⟩,(R (R u116 Z2713 116) u120 120),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z880,Z5583,Z880,Z880⟩,⟨(R (R Z1920 u69 69) u103 103),Z6831,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨Z1121,(R Z5793 u120 120),Z1121,Z1121⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7055 u77 77),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3378,Z4947⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5184 u84 84) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6200 u75 75) u95 95),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z7547,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩,⟨⟨(R Z490 u76 76),Z5480,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1793,Z6688,Z1793,Z1793⟩,(R u126 Z2815 126),(R (R Z4780 u12 12) u76 76)⟩,⟨⟨Z938,(R Z5644 u120 120),Z938,Z938⟩,⟨Z1962,Z6870,Z1962,Z1962⟩,(R u121 Z3057 121),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨Z1193,Z5841,Z1193,Z1193⟩,⟨(R u111 Z2220 111),Z7088,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3470,Z4990⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5245,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u64 Z1616 64),(R Z6292 u77 77),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7659 u95 95),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3823⟩,⟨⟨Z657,Z5505,Z657,Z657⟩,⟨Z1831,(R Z6739 u95 95),Z1831,Z1831⟩,Z2862,(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R Z992 u52 52),Z5691,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u7 Z1996 7),Z6900,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3207 126),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R u57 Z1242 57),(R Z5964 u75 75),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2267 u12 12),Z7153,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3530,(R Z5039 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5105 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1328,Z6048,Z1328,Z1328⟩,⟨(R u126 Z2380 126),(R Z7312 u77 77),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3610⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5420,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1729,(R Z6416 u95 95),Z1729,Z1729⟩,(R u116 Z2644 116),(R Z4663 u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z5556 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1866,Z6793,Z1866,Z1866⟩,(R u121 Z2955 121),(R (R Z4834 u12 12) u76 76)⟩,⟨⟨Z1079,Z5766,Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z6954,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3325,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5148 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1399,Z6128,Z1399,Z1399⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z7463 u80 80),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3710⟩,⟨⟨Z459,Z5452,Z459,Z459⟩,⟨Z1759,Z6532,Z1759,Z1759⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R (R Z4761 u12 12) u76 76) u84 84)⟩,⟨⟨Z899,Z5609,Z899,Z899⟩,⟨Z1924,Z6844,Z1924,Z1924⟩,(R u57 Z3020 57),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R Z1128 u94 94),Z5800,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2171,(R Z7064 u77 77),Z2171,Z2171⟩,Z3386,Z4959⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5193,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1554,(R Z6216 u75 75),Z1554,Z1554⟩,⟨(R u121 Z2535 121),Z7560,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3778⟩,⟨⟨(R Z519 u15 15),Z5486,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6717,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,Z2825,(R (R Z4784 u12 12) u76 76)⟩,⟨⟨Z958,Z5649,Z958,Z958⟩,⟨Z1968,(R Z6886 u80 80),Z1968,Z1968⟩,Z3071,(R (R Z4870 u12 12) u76 76)⟩,⟨⟨Z1200,Z5848,Z1200,Z1200⟩,⟨Z2242,Z7095,Z2242,Z2242⟩,Z3498,Z5006⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5292,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1659,(R Z6308 u80 80),Z1659,Z1659⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7743,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3835⟩,⟨⟨(R (R (R Z701 u77 77) u80 80) u94 94),Z5517,(R (R (R Z701 u77 77) u80 80) u94 94),(R (R (R Z701 u77 77) u80 80) u94 94)⟩,⟨(R Z1844 u52 52),Z6744,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R (R Z2875 u87 87) u103 103) u120 120),(R (R Z4809 u12 12) u76 76)⟩,⟨⟨Z1032,(R Z5699 u120 120),Z1032,Z1032⟩,⟨Z2044,(R Z6920 u77 77),Z2044,Z2044⟩,(R u111 Z3254 111),(R (R Z4888 u12 12) u76 76)⟩,⟨⟨(R u121 Z1270 121),Z5980,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2273,(R Z7204 u75 75),Z2273,Z2273⟩,Z3548,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5110 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1340 u94 94),(R Z6068 u95 95),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2388 126),(R Z7378 u77 77),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3632⟩,⟨⟨(R u7 Z338 7),Z5426,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1741,Z6432,Z1741,Z1741⟩,(R u116 Z2648 116),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z5570,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z6801,Z1876,Z1876⟩,(R u121 Z2959 121),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5780 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),Z6976,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3352,Z4925⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5157 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1427,Z6148,Z1427,Z1427⟩,⟨Z2454,Z7494,Z2454,Z2454⟩,Z3716⟩,⟨⟨Z476,Z5462,Z476,Z476⟩,⟨Z1763,(R Z6584 u95 95),Z1763,Z1763⟩,(R (R Z2744 u54 54) u61 61),(R (R (R Z4767 u12 12) u76 76) u84 84)⟩,⟨⟨Z910,Z5628,Z910,Z910⟩,⟨Z1937,(R Z6852 u95 95),Z1937,Z1937⟩,(R u57 Z3033 57),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R u7 Z1141 7),Z5809,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2185,(R Z7075 u80 80),Z2185,Z2185⟩,Z3425,Z4964⟩⟩,⟨⟨⟨Z141,Z5214,Z141,Z141⟩,⟨Z1564,(R Z6244 u77 77),Z1564,Z1564⟩,⟨(R u121 Z2544 121),Z7605,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3784⟩,⟨⟨Z618,Z5492,Z618,Z618⟩,⟨Z1818,Z6726,Z1818,Z1818⟩,Z2829,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5665,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1973,Z6890,Z1973,Z1973⟩,(R Z3120 u128 128),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨Z1206,(R Z5860 u120 120),Z1206,Z1206⟩,⟨Z2247,Z7100,Z2247,Z2247⟩,Z3509,Z5011⟩⟩,⟨⟨⟨Z267,(R Z5300 u120 120),Z267,Z267⟩,⟨(R u65 Z1689 65),(R Z6328 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2598 116),Z7765,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3854⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z5534,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R u116 Z1850 116),(R Z6753 u75 75),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u64 Z2887 64),(R (R Z4814 u12 12) u76 76)⟩,⟨⟨Z1049,(R Z5706 u120 120),Z1049,Z1049⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6926 u77 77),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R u121 Z1277 121),(R Z5996 u95 95),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2285,(R Z7252 u75 75),Z2285,Z2285⟩,Z3566,(R Z5063 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5124 u84 84) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1363,Z6084,Z1363,Z1363⟩,⟨(R u126 Z2394 126),(R Z7405 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3645⟩,⟨⟨(R u7 Z342 7),Z5430,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1749,Z6464,Z1749,Z1749⟩,(R u116 Z2694 116),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z875,Z5577,Z875,Z875⟩,⟨Z1893,Z6811,Z1893,Z1893⟩,(R u121 Z2963 121),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨Z1108,(R Z5787 u120 120),Z1108,Z1108⟩,⟨Z2136,Z7023,Z2136,Z2136⟩,Z3372,Z4937⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5172 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1461,(R Z6180 u75 75),Z1461,Z1461⟩,⟨(R u111 Z2485 111),Z7526,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3735⟩,⟨⟨Z486,Z5473,Z486,Z486⟩,⟨Z1773,Z6632,Z1773,Z1773⟩,Z2770,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R Z914 u84 84),(R Z5635 u120 120),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1953,Z6859,Z1953,Z1953⟩,(R u121 Z3047 121),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u7 Z1148 7),Z5828,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z7083,Z2189,Z2189⟩,Z3445,Z4971⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5225,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1578 u15 15),(R Z6264 u77 77),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u121 Z2551 121),Z7614,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3803⟩,⟨⟨(R Z625 u15 15),(R Z5500 u120 120),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1823,Z6734,Z1823,Z1823⟩,Z2836,(R (R Z4799 u12 12) u76 76)⟩,⟨⟨Z976,Z5679,Z976,Z976⟩,⟨(R u7 Z1984 7),Z6894,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R Z5869 u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2254,Z7145,Z2254,Z2254⟩,Z3521,Z5019⟩⟩,⟨⟨⟨Z293,Z5356,Z293,Z293⟩,⟨(R u65 Z1698 65),Z6356,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R Z7787 u95 95),Z2611,Z2611⟩,Z3861⟩,⟨⟨Z811,Z5541,Z811,Z811⟩,⟨(R u116 Z1856 116),(R Z6760 u75 75),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2941 57),(R (R Z4822 u12 12) u76 76)⟩,⟨⟨Z1067,Z5736,Z1067,Z1067⟩,⟨Z2083,(R Z6933 u80 80),Z2083,Z2083⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z4896 u12 12) u76 76)⟩,⟨⟨Z1288,Z6012,Z1288,Z1288⟩,⟨(R Z2293 u76 76),(R Z7273 u75 75),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3572,(R Z5076 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5101 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6036 u75 75),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u111 Z2323 111),(R (R Z7300 u77 77) u80 80),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3594⟩,⟨⟨(R Z298 u69 69),Z5417,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1723,Z6400,Z1723,Z1723⟩,⟨(R u116 Z2640 116),Z7826,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3881⟩,⟨⟨(R u65 Z843 65),(R Z5548 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1862,(R Z6786 u80 80),Z1862,Z1862⟩,(R u121 Z2950 121),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5758 u120 120),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u57 Z2102 57),(R Z6942 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3319,(R (R (R Z4901 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5137 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1393 u75 75) u95 95),Z6116,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u111 (R u79 Z2434 79) 111),(R Z7417 u80 80),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3675⟩,⟨⟨(R u65 Z421 65),Z5442,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1755,(R Z6500 u95 95),Z1755,Z1755⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨Z882,(R Z5584 u120 120),Z882,Z882⟩,⟨(R (R Z1921 u69 69) u103 103),Z6832,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4848 u12 12) u76 76)⟩,⟨⟨(R Z1124 u94 94),Z5794,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2164,(R Z7060 u77 77),Z2164,Z2164⟩,Z3382,Z4952⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5187 u84 84) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1496 u77 77) u94 94) u95 95),(R Z6204 u75 75),(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R (R Z1496 u77 77) u94 94) u95 95)⟩,⟨(R u57 Z2518 57),Z7548,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3763⟩,⟨⟨(R Z492 u76 76),Z5483,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1794,Z6713,Z1794,Z1794⟩,(R u126 Z2816 126),(R (R (R Z4781 u12 12) u76 76) u120 120)⟩,⟨⟨Z940,Z5645,Z940,Z940⟩,⟨Z1963,Z6874,Z1963,Z1963⟩,(R u121 Z3058 121),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨Z1194,Z5842,Z1194,Z1194⟩,⟨(R u111 Z2226 111),Z7089,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3471,Z4991⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z5271,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R Z6296 u80 80),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7707,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3827⟩,⟨⟨Z663,(R Z5506 u120 120),Z663,Z663⟩,⟨Z1833,Z6740,Z1833,Z1833⟩,(R (R Z2872 u103 103) u120 120),(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R Z994 u52 52),(R Z5695 u120 120),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2030,(R (R Z6901 u75 75) u77 77),Z2030,Z2030⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z4885 u12 12) u76 76)⟩,⟨⟨(R u57 Z1248 57),(R Z5968 u77 77),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2269,Z7158,Z2269,Z2269⟩,Z3531,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5106 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1336 u94 94),Z6052,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2382 126),(R Z7314 u77 77),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3611⟩,⟨⟨(R u7 Z335 7),Z5421,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1734,Z6420,Z1734,Z1734⟩,(R u116 Z2645 116),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),Z5562,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z6795,Z1871,Z1871⟩,(R u121 Z2956 121),(R (R (R Z4835 u12 12) u76 76) u120 120)⟩,⟨⟨Z1082,(R Z5771 u120 120),Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z6955,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326,(R Z4905 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5149 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1403,(R Z6136 u95 95),Z1403,Z1403⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z7464 u80 80),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3712⟩,⟨⟨(R Z461 u12 12),Z5459,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1760,(R Z6572 u95 95),Z1760,Z1760⟩,Z2735,(R (R (R Z4762 u12 12) u76 76) u84 84)⟩,⟨⟨Z907,Z5615,Z907,Z907⟩,⟨Z1925,(R Z6848 u95 95),Z1925,Z1925⟩,(R u57 Z3021 57),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u7 Z1132 7),Z5805,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,(R Z7068 u80 80),Z2177,Z2177⟩,Z3388,Z4960⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5194,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1555,(R Z6232 u75 75),Z1555,Z1555⟩,⟨(R u121 Z2538 121),Z7572,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3780⟩,⟨⟨Z605,Z5487,Z605,Z605⟩,⟨(R Z1815 u67 67),Z6723,(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2826,(R (R Z4787 u12 12) u76 76)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5650 u120 120),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1969,Z6887,Z1969,Z1969⟩,(R (R Z3095 u52 52) u58 58),(R (R Z4871 u12 12) u76 76)⟩,⟨⟨Z1201,(R Z5850 u120 120),Z1201,Z1201⟩,⟨Z2243,Z7096,Z2243,Z2243⟩,Z3501,Z5007⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5295 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1663 1),(R (R Z6316 u80 80) u95 95),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2587 116),Z7744,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3837⟩,⟨⟨(R (R (R Z702 u77 77) u80 80) u94 94),(R Z5518 u120 120),(R (R (R Z702 u77 77) u80 80) u94 94),(R (R (R Z702 u77 77) u80 80) u94 94)⟩,⟨Z1845,Z6747,Z1845,Z1845⟩,(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R (R Z4810 u12 12) u76 76) u120 120)⟩,⟨⟨Z1044,Z5701,Z1044,Z1044⟩,⟨Z2047,(R (R Z6923 u77 77) u95 95),Z2047,Z2047⟩,(R (R Z3259 u95 95) u128 128),(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R u121 Z1271 121),Z5984,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2274,(R Z7216 u75 75),Z2274,Z2274⟩,Z3550,(R Z5054 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5112 u84 84) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,Z6072,Z1341,Z1341⟩,⟨(R u126 Z2390 126),(R Z7398 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3633⟩,⟨⟨(R u7 Z339 7),Z5427,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1743,Z6448,Z1743,Z1743⟩,(R u116 Z2649 116),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z859,Z5572,Z859,Z859⟩,⟨Z1879,Z6802,Z1879,Z1879⟩,(R u121 Z2960 121),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨Z1103,Z5781,Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z7011,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353,Z4931⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5162 u84 84) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1433,Z6168,Z1433,Z1433⟩,⟨Z2472,Z7497,Z2472,Z2472⟩,Z3729⟩,⟨⟨Z483,Z5463,Z483,Z483⟩,⟨Z1764,(R Z6588 u95 95),Z1764,Z1764⟩,Z2761,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R Z911 u84 84),(R Z5629 u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6856,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3034 57),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨(R u7 Z1143 7),(R Z5814 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,(R Z7077 u80 80),Z2186,Z2186⟩,Z3427,Z4965⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5216,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1566,(R Z6248 u77 77),Z1566,Z1566⟩,⟨(R u121 Z2547 121),Z7607,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3786⟩,⟨⟨(R Z620 u15 15),Z5497,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1819,Z6727,Z1819,Z1819⟩,Z2830,(R (R Z4795 u12 12) u76 76)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5673,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1974,Z6891,Z1974,Z1974⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4875 u12 12) u76 76)⟩,⟨⟨Z1207,(R Z5861 u120 120),Z1207,Z1207⟩,⟨Z2248,Z7102,Z2248,Z2248⟩,Z3512,Z5012⟩⟩,⟨⟨⟨Z268,(R Z5310 u120 120),Z268,Z268⟩,⟨(R u65 Z1692 65),(R Z6332 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2599 116),(R Z7772 u95 95),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3858⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5537,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1851,(R Z6756 u75 75),Z1851,Z1851⟩,Z2888,(R (R Z4816 u12 12) u76 76)⟩,⟨⟨Z1054,(R Z5714 u120 120),Z1054,Z1054⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6927 u77 77),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u64 (R u62 Z3268 62) 64),(R (R Z4893 u12 12) u76 76)⟩,⟨⟨(R u121 Z1279 121),Z6000,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2290 u76 76),(R Z7265 u75 75),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3568,(R Z5066 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5125 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1365,Z6100,Z1365,Z1365⟩,⟨Z2396,(R Z7406 u80 80),Z2396,Z2396⟩,Z3647⟩,⟨⟨(R u7 Z343 7),Z5435,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1750,Z6468,Z1750,Z1750⟩,(R u116 Z2695 116),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z877,(R Z5578 u120 120),Z877,Z877⟩,⟨Z1894,Z6813,Z1894,Z1894⟩,(R u121 Z2964 121),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨Z1114,Z5788,Z1114,Z1114⟩,⟨(R (R Z2157 u46 46) u58 58),Z7027,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3373,Z4940⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5175 u84 84) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1464,(R Z6184 u75 75),Z1464,Z1464⟩,⟨(R (R Z2506 u80 80) u128 128),Z7541,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3737⟩,⟨⟨(R Z487 u76 76),Z5476,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1787,Z6636,Z1787,Z1787⟩,(R u126 Z2803 126),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z915,Z5636,Z915,Z915⟩,⟨Z1954,Z6864,Z1954,Z1954⟩,(R u121 Z3048 121),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u7 Z1149 7),Z5833,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,Z7084,Z2198,Z2198⟩,Z3446,Z4975⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z5227,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1606,(R Z6268 u77 77),Z1606,Z1606⟩,⟨Z2556,Z7623,Z2556,Z2556⟩,Z3805⟩,⟨⟨Z652,Z5501,Z652,Z652⟩,⟨Z1825,Z6735,Z1825,Z1825⟩,Z2837,(R (R Z4802 u12 12) u76 76)⟩,⟨⟨Z982,Z5687,Z982,Z982⟩,⟨(R u7 Z1987 7),Z6895,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3197 126),(R (R (R Z4880 u12 12) u76 76) u120 120)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5872 u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2256,Z7146,Z2256,Z2256⟩,Z3522,Z5021⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5400 u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u65 Z1700 65),Z6360,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z7798,Z2613,Z2613⟩,Z3862⟩,⟨⟨(R u1 Z814 1),Z5542,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1857,(R (R Z6764 u77 77) u80 80),Z1857,Z1857⟩,(R u57 Z2945 57),(R (R (R Z4823 u12 12) u76 76) u120 120)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5744 u120 120),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u57 Z2086 57),(R Z6938 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3278 62) 64),(R (R Z4897 u12 12) u76 76)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),Z6016,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2294 u76 76),(R Z7283 u75 75),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3574,(R Z5088 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5102 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1316,(R Z6040 u77 77),Z1316,Z1316⟩,⟨(R Z2346 u77 77),(R (R Z7302 u77 77) u80 80),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3595⟩,⟨⟨(R u7 Z305 7),Z5418,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1724,Z6404,Z1724,Z1724⟩,⟨(R u116 Z2642 116),Z7833,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4045 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z5551,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1863 116),(R Z6788 u80 80),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2952 121),(R (R Z4829 u12 12) u76 76)⟩,⟨⟨Z1076,Z5759,Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z6951,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3321,(R (R (R Z4902 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5145 u84 84) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1394,Z6120,Z1394,Z1394⟩,⟨(R u111 (R u79 Z2437 79) 111),(R Z7419 u80 80),(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3707⟩,⟨⟨(R u65 Z422 65),Z5447,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1757,Z6508,Z1757,Z1757⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R (R Z4752 u12 12) u76 76) u84 84)⟩,⟨⟨Z895,Z5606,Z895,Z895⟩,⟨(R Z1922 u69 69),Z6834,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3018,(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R Z1126 u94 94),Z5796,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2166,(R Z7061 u77 77),Z2166,Z2166⟩,Z3384,Z4955⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5190 u84 84) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1497 u77 77) u94 94) u95 95),(R Z6208 u75 75),(R (R (R Z1497 u77 77) u94 94) u95 95),(R (R (R Z1497 u77 77) u94 94) u95 95)⟩,⟨(R u57 Z2521 57),Z7551,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3775⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z5484,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1805,(R Z6715 u77 77),Z1805,Z1805⟩,(R u126 Z2818 126),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z941,(R Z5647 u120 120),Z941,Z941⟩,⟨Z1965,(R Z6884 u75 75),Z1965,Z1965⟩,(R u121 Z3059 121),(R (R Z4868 u12 12) u76 76)⟩,⟨⟨Z1195,(R Z5844 u120 120),Z1195,Z1195⟩,⟨(R u111 Z2232 111),Z7090,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3472,Z4994⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5274 u120 120),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R Z6300 u80 80),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7713,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3830⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5507 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1836,Z6741,Z1836,Z1836⟩,(R (R Z2873 u87 87) u120 120),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R Z996 u52 52),Z5697,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z2041,(R Z6918 u77 77),Z2041,Z2041⟩,Z3211,(R (R (R Z4886 u12 12) u76 76) u120 120)⟩,⟨⟨(R u121 Z1265 121),(R Z5972 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2270,Z7163,Z2270,Z2270⟩,Z3545,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5107 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1337 u94 94),Z6056,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2384 126),(R Z7315 u77 77),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3613⟩,⟨⟨(R u7 Z336 7),Z5422,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1735,Z6424,Z1735,Z1735⟩,(R u116 Z2646 116),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z5565,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1873,Z6798,Z1873,Z1873⟩,(R u121 Z2957 121),(R (R Z4836 u12 12) u76 76)⟩,⟨⟨Z1088,Z5772,Z1088,Z1088⟩,⟨(R u121 Z2121 121),Z6964,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3341,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5153 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1421,Z6140,Z1421,Z1421⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z7469 u80 80),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3713⟩,⟨⟨Z472,Z5460,Z472,Z472⟩,⟨Z1761,(R Z6576 u95 95),Z1761,Z1761⟩,(R (R Z2740 u54 54) u61 61),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120)⟩,⟨⟨Z908,Z5617,Z908,Z908⟩,⟨Z1928,(R Z6849 u95 95),Z1928,Z1928⟩,(R u57 Z3022 57),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨(R u7 Z1135 7),Z5806,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,(R Z7069 u80 80),Z2180,Z2180⟩,Z3415,Z4961⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5196,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1557,(R (R Z6236 u77 77) u80 80),Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z7581,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3782⟩,⟨⟨Z606,Z5488,Z606,Z606⟩,⟨(R (R Z1816 u67 67) u103 103),Z6724,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,Z2827,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5651 u120 120),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1971,Z6888,Z1971,Z1971⟩,(R u116 Z3106 116),(R (R Z4872 u12 12) u76 76)⟩,⟨⟨Z1203,(R Z5851 u120 120),Z1203,Z1203⟩,⟨Z2244,(R Z7098 u95 95),Z2244,Z2244⟩,Z3503,Z5008⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5298,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1666 1),(R Z6320 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2589 116),Z7750,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3840⟩,⟨⟨(R (R Z703 u77 77) u94 94),Z5519,(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨Z1846,(R Z6750 u75 75),Z1846,Z1846⟩,(R (R Z2877 u87 87) u103 103),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨Z1046,Z5704,Z1046,Z1046⟩,⟨Z2067,(R Z6924 u77 77),Z2067,Z2067⟩,(R u64 (R u62 Z3265 62) 64),(R (R Z4890 u12 12) u76 76)⟩,⟨⟨(R u121 Z1274 121),Z5988,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2279,(R Z7232 u75 75),Z2279,Z2279⟩,Z3563,(R Z5059 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5114 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1349,Z6076,Z1349,Z1349⟩,⟨(R u126 Z2391 126),(R (R Z7402 u80 80) u95 95),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3642⟩,⟨⟨(R u7 Z340 7),(R Z5428 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1744,Z6452,Z1744,Z1744⟩,Z2658,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z864,Z5573,Z864,Z864⟩,⟨Z1885,Z6805,Z1885,Z1885⟩,(R u121 Z2961 121),(R (R Z4840 u12 12) u76 76)⟩,⟨⟨Z1105,(R Z5783 u120 120),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z7017,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355,Z4933⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5169 u84 84) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z6172 u75 75) u77 77),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u111 Z2481 111),Z7515,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3732⟩,⟨⟨Z484,(R Z5470 u120 120),Z484,Z484⟩,⟨Z1765,(R Z6600 u95 95),Z1765,Z1765⟩,Z2766,(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R Z912 u84 84),Z5630,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1951,Z6857,Z1951,Z1951⟩,(R u121 Z3045 121),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R u7 Z1145 7),(R Z5820 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,(R Z7078 u80 80),Z2187,Z2187⟩,Z3428,Z4967⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5219 u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1574 u15 15),(R Z6252 u77 77),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u121 Z2548 121),Z7608,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨(R Z621 u15 15),Z5498,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1820,(R Z6732 u77 77),Z1820,Z1820⟩,Z2831,(R (R (R Z4796 u12 12) u76 76) u120 120)⟩,⟨⟨Z971,(R Z5677 u120 120),Z971,Z971⟩,⟨Z1975,(R Z6892 u95 95),Z1975,Z1975⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5864,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2250,Z7103,Z2250,Z2250⟩,Z3515,Z5013⟩⟩,⟨⟨⟨Z269,Z5320,Z269,Z269⟩,⟨(R u65 Z1694 65),(R Z6348 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2602 116),(R Z7777 u95 95),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3859⟩,⟨⟨(R Z782 u15 15),Z5538,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1853,(R Z6757 u75 75),Z1853,Z1853⟩,(R (R Z2901 u52 52) u54 54),(R (R Z4817 u12 12) u76 76)⟩,⟨⟨Z1056,(R Z5722 u120 120),Z1056,Z1056⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6928 u77 77),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u64 (R u62 Z3275 62) 64),(R (R Z4894 u12 12) u76 76)⟩,⟨⟨(R u121 Z1280 121),Z6004,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2291 u76 76),(R Z7267 u75 75),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3569,(R Z5069 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5126 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1369,(R Z6104 u75 75),Z1369,Z1369⟩,⟨(R u111 Z2428 111),(R Z7407 u80 80),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3653⟩,⟨⟨(R u1 Z389 1),Z5439,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1752,Z6472,Z1752,Z1752⟩,(R u116 Z2700 116),(R (R (R Z4748 u12 12) u76 76) u120 120)⟩,⟨⟨Z878,Z5580,Z878,Z878⟩,⟨Z1897,Z6814,Z1897,Z1897⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4845 u12 12) u76 76)⟩,⟨⟨Z1115,Z5791,Z1115,Z1115⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7039 u75 75),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3375,Z4941⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5176 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6188 u75 75),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,Z7542,Z2507,Z2507⟩,Z3738⟩,⟨⟨(R Z488 u76 76),(R Z5478 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1788,Z6652,Z1788,Z1788⟩,(R u126 Z2806 126),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R Z916 u84 84),Z5641,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1955,Z6865,Z1955,Z1955⟩,(R u121 Z3055 121),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨Z1182,(R Z5835 u120 120),Z1182,Z1182⟩,⟨Z2204,(R Z7086 u95 95),Z2204,Z2204⟩,Z3456,Z4983⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z5229,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1614,(R Z6272 u77 77),Z1614,Z1614⟩,⟨Z2560,Z7633,Z2560,Z2560⟩,Z3806⟩,⟨⟨Z653,Z5502,Z653,Z653⟩,⟨Z1827,Z6736,Z1827,Z1827⟩,Z2839,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z984,Z5689,Z984,Z984⟩,⟨(R u7 Z1990 7),Z6896,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3198 126),(R (R Z4881 u12 12) u76 76)⟩,⟨⟨Z1235,Z5956,Z1235,Z1235⟩,⟨Z2259,Z7147,Z2259,Z2259⟩,Z3524,Z5027⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5402,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u65 Z1701 65),(R Z6368 u95 95),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z7799,Z2632,Z2632⟩,Z3866⟩,⟨⟨(R u1 Z817 1),Z5543,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1858 116),(R Z6765 u77 77),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u57 Z2946 57),(R (R Z4824 u12 12) u76 76)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5746,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u57 Z2089 57),(R Z6939 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 (R u62 Z3279 62) 64),(R (R (R Z4898 u12 12) u76 76) u120 120)⟩,⟨⟨(R (R Z1311 u30 30) u58 58),Z6028,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z7293 u77 77) u80 80),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3589,(R Z5092 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5104 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1317,(R Z6044 u80 80),Z1317,Z1317⟩,⟨(R u126 Z2377 126),(R (R Z7303 u77 77) u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3609⟩,⟨⟨(R u7 Z316 7),Z5419,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1726,Z6408,Z1726,Z1726⟩,(R u116 Z2643 116),(R Z4661 u120 120)⟩,⟨⟨(R u65 Z847 65),Z5555,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1864 116),(R Z6789 u80 80),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u121 Z2954 121),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨Z1077,(R Z5765 u120 120),Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z6953,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3323,(R (R Z4903 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5146 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1396,Z6124,Z1396,Z1396⟩,⟨(R u111 Z2439 111),(R Z7461 u80 80),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3708⟩,⟨⟨Z440,(R Z5451 u120 120),Z440,Z440⟩,⟨Z1758,Z6512,Z1758,Z1758⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R (R Z4757 u12 12) u76 76) u84 84)⟩,⟨⟨Z897,Z5608,Z897,Z897⟩,⟨(R (R Z1923 u69 69) u103 103),Z6835,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u57 Z3019 57),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨(R Z1127 u94 94),(R Z5799 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2167,(R Z7063 u77 77),Z2167,Z2167⟩,Z3385,Z4958⟩⟩,⟨⟨⟨Z87,(R (R Z5191 u84 84) u120 120),Z87,Z87⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z6212 u75 75),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u57 Z2522 57),Z7557,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3776⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5485 u120 120),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z6716 u80 80),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R Z2821 u120 120),(R (R Z4783 u12 12) u76 76)⟩,⟨⟨Z943,Z5648,Z943,Z943⟩,⟨Z1966,(R Z6885 u77 77),Z1966,Z1966⟩,(R u121 Z3060 121),(R (R Z4869 u12 12) u76 76)⟩,⟨⟨Z1197,Z5845,Z1197,Z1197⟩,⟨(R Z2239 u75 75),Z7091,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3475,Z4998⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5285,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6304 u80 80),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7723,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3833⟩,⟨⟨(R (R (R Z699 u77 77) u80 80) u94 94),Z5513,(R (R (R Z699 u77 77) u80 80) u94 94),(R (R (R Z699 u77 77) u80 80) u94 94)⟩,⟨(R Z1839 u52 52),Z6743,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R Z4808 u12 12) u76 76)⟩,⟨⟨Z1023,Z5698,Z1023,Z1023⟩,⟨Z2042,(R Z6919 u77 77),Z2042,Z2042⟩,(R u64 Z3220 64),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R u121 Z1268 121),Z5976,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2271,(R Z7202 u75 75),Z2271,Z2271⟩,Z3547,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5109 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1339 u94 94),Z6060,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2386 126),(R Z7324 u77 77),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3620⟩,⟨⟨(R u7 Z337 7),Z5423,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1740,Z6428,Z1740,Z1740⟩,(R u116 Z2647 116),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5569 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1874,Z6799,Z1874,Z1874⟩,(R u121 Z2958 121),(R (R Z4837 u12 12) u76 76)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5777,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),Z6967,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3351,Z4921⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5154 u84 84) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1424,Z6144,Z1424,Z1424⟩,⟨(R u111 (R Z2448 u103 103) 111),(R Z7479 u80 80),(R u111 (R Z2448 u103 103) 111),(R u111 (R Z2448 u103 103) 111)⟩,Z3715⟩,⟨⟨Z473,(R Z5461 u120 120),Z473,Z473⟩,⟨Z1762,(R Z6580 u95 95),Z1762,Z1762⟩,(R (R Z2741 u54 54) u61 61),(R (R (R Z4766 u12 12) u76 76) u84 84)⟩,⟨⟨Z909,Z5623,Z909,Z909⟩,⟨Z1931,(R Z6851 u95 95),Z1931,Z1931⟩,(R u57 Z3032 57),(R (R (R Z4856 u12 12) u76 76) u120 120)⟩,⟨⟨(R u7 Z1137 7),(R Z5808 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,(R Z7074 u80 80),Z2183,Z2183⟩,Z3422,Z4962⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5212,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1560,(R Z6240 u77 77),Z1560,Z1560⟩,⟨(R u121 Z2542 121),Z7584,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3783⟩,⟨⟨Z609,(R Z5491 u120 120),Z609,Z609⟩,⟨(R (R Z1817 u67 67) u103 103),Z6725,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2828,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5661,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1972,Z6889,Z1972,Z1972⟩,(R u116 Z3117 116),(R (R (R Z4873 u12 12) u76 76) u120 120)⟩,⟨⟨Z1205,Z5852,Z1205,Z1205⟩,⟨Z2245,Z7099,Z2245,Z2245⟩,Z3505,(R Z5009 u120 120)⟩⟩,⟨⟨⟨Z247,Z5299,Z247,Z247⟩,⟨(R u1 Z1672 1),(R Z6324 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2590 116),Z7759,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3841⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5520,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u116 Z1847 116),(R Z6751 u75 75),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u64 Z2886 64),(R (R Z4812 u12 12) u76 76)⟩,⟨⟨Z1047,(R Z5705 u120 120),Z1047,Z1047⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6925 u77 77),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u64 (R u62 Z3266 62) 64),(R (R (R Z4891 u12 12) u76 76) u120 120)⟩,⟨⟨(R u121 Z1276 121),Z5992,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2282,(R Z7243 u75 75),Z2282,Z2282⟩,Z3564,(R Z5061 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5123 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1358,Z6080,Z1358,Z1358⟩,⟨(R u126 Z2393 126),(R Z7403 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3644⟩,⟨⟨(R u7 Z341 7),Z5429,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1746,(R Z6460 u95 95),Z1746,Z1746⟩,Z2665,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z868,(R Z5574 u120 120),Z868,Z868⟩,⟨Z1888,Z6810,Z1888,Z1888⟩,(R u121 Z2962 121),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨Z1106,(R Z5786 u120 120),Z1106,Z1106⟩,⟨Z2131,Z7018,Z2131,Z2131⟩,Z3357,(R Z4934 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5170 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z6176 u75 75) u80 80),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u111 Z2482 111),Z7518,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3733⟩,⟨⟨Z485,Z5471,Z485,Z485⟩,⟨Z1770,Z6628,Z1770,Z1770⟩,Z2767,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),Z5631,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1952,Z6858,Z1952,Z1952⟩,(R u121 Z3046 121),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u7 Z1146 7),Z5821,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,Z7082,Z2188,Z2188⟩,Z3443,Z4968⟩⟩,⟨⟨⟨Z164,Z5222,Z164,Z164⟩,⟨(R Z1577 u15 15),(R (R Z6260 u77 77) u95 95),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u121 Z2550 121),Z7613,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3801⟩,⟨⟨(R Z623 u15 15),Z5499,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1822,(R Z6733 u80 80),Z1822,Z1822⟩,Z2833,(R (R Z4798 u12 12) u76 76)⟩,⟨⟨Z973,Z5678,Z973,Z973⟩,⟨(R u7 Z1981 7),Z6893,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4877 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R Z5866 u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2253,Z7124,Z2253,Z2253⟩,Z3519,Z5016⟩⟩,⟨⟨⟨Z270,Z5321,Z270,Z270⟩,⟨(R u65 Z1695 65),Z6352,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,(R Z7778 u95 95),Z2605,Z2605⟩,Z3860⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z5539 u120 120),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R u116 Z1854 116),(R Z6759 u75 75),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z2940 57),(R (R Z4819 u12 12) u76 76)⟩,⟨⟨Z1058,(R Z5735 u120 120),Z1058,Z1058⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6932 u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u64 (R u62 Z3276 62) 64),(R (R (R Z4895 u12 12) u76 76) u120 120)⟩,⟨⟨Z1282,Z6008,Z1282,Z1282⟩,⟨(R Z2292 u76 76),(R Z7268 u75 75),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3570,(R (R Z5070 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5131 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1376,(R Z6108 u77 77),Z1376,Z1376⟩,⟨(R u111 Z2430 111),(R Z7415 u80 80),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3658⟩,⟨⟨(R u1 Z392 1),(R Z5440 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1753,Z6476,Z1753,Z1753⟩,(R u116 Z2706 116),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z879,Z5582,Z879,Z879⟩,⟨(R (R Z1919 u69 69) u103 103),Z6821,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4846 u12 12) u76 76) u120 120)⟩,⟨⟨Z1118,Z5792,Z1118,Z1118⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7054 u77 77),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3376,Z4946⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5180 u84 84) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6192 u75 75),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z7545,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3739⟩,⟨⟨(R Z489 u76 76),Z5479,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1791,Z6672,Z1791,Z1791⟩,(R u126 Z2807 126),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z926,Z5643,Z926,Z926⟩,⟨Z1957,Z6869,Z1957,Z1957⟩,(R u121 Z3056 121),(R (R (R Z4865 u12 12) u76 76) u120 120)⟩,⟨⟨Z1187,(R Z5840 u120 120),Z1187,Z1187⟩,⟨(R Z2210 u47 47),Z7087,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3469,Z4987⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5231,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u64 Z1615 64),(R Z6276 u77 77),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2570,(R Z7654 u95 95),Z2570,Z2570⟩,Z3808⟩,⟨⟨Z654,Z5504,Z654,Z654⟩,⟨Z1829,Z6737,Z1829,Z1829⟩,Z2842,(R (R Z4804 u12 12) u76 76)⟩,⟨⟨Z987,(R Z5690 u120 120),Z987,Z987⟩,⟨(R u7 Z1993 7),Z6897,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3204 126),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R u57 Z1239 57),Z5960,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2266 u12 12),Z7148,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3527,Z5037⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5415 u120 120),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1706,Z6376,Z1706,Z1706⟩,⟨(R Z2635 u52 52),Z7808,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3868⟩,⟨⟨(R u1 Z823 1),Z5546,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1860 116),(R Z6771 u77 77),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2947 57),(R (R Z4825 u12 12) u76 76)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5750 u120 120),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u57 Z2095 57),(R Z6940 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 (R u62 Z3280 62) 64),(R (R Z4899 u12 12) u76 76)⟩,⟨⟨(R Z1312 u58 58),Z6030,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z7294 u77 77) u80 80),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3591,(R Z5094 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20920 ok20920)
