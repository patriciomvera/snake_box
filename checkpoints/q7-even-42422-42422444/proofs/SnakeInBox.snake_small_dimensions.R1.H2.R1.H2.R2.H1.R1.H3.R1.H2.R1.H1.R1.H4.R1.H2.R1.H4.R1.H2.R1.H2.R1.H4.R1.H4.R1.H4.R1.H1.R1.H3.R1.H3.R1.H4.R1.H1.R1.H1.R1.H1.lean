import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s35571 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440973) (lf 8560289140584953397286) (lf 90117)) (node (lf 12013854883) (lf 1035953265466703912) (lf 12013854883) (lf 12013854883)) (node (lf 1908935) (lf 1053968765098475622) (lf 1908935) (lf 1908935)) (node (lf 9076870067985174806694) (lf 5682263784414951669772) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187977) (lf 102263909990440) (lf 8781623065464292442182) (lf 1187977)) (node (lf 58827026571307) (lf 126455917625396) (lf 58827026571307) (lf 58827026571307)) (node (lf 5839167571) (lf 138004279394326) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268774) (lf 6125012668180596998164) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12013756563) (lf 1117010364661170262) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 8633995063081749282874) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043093) (lf 1130525564072607792) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056413) (lf 1044936275599491094) (lf 2056413) (lf 2056413))) (node (node (lf 8043618171440365453450) (lf 1008892086894460956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823216705583) (lf 16644030584) (lf 69823216705583) (lf 69823216705583)) (node (lf 123160269373598) (lf 7305604282303086018568) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178785) (lf 7969741127546529169444) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335429) (lf 3473755) (lf 7231979457584931782704) (lf 1335429)) (node (lf 125906229502117) (lf 100067101294636) (lf 125906229502117) (lf 125906229502117)) (node (lf 50032947060803) (lf 1130500272620437512) (lf 50032947060803) (lf 50032947060803)) (node (lf 136904835916005) (lf 738667307118805004) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 80999653353768227677749252) (lf 1035922481624170540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 9150593965840568942644) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 1130493677161185312) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 8560036929110215540756) (lf 811059) (lf 811059))) (node (node (lf 12147925125) (lf 126452293746699) (lf 12147925125) (lf 12147925125)) (node (lf 34638441930791) (lf 123158993305676) (lf 34638441930791) (lf 34638441930791)) (node (lf 2040025) (lf 1130514570298343492) (lf 2040025) (lf 2040025)) (node (lf 991329) (lf 6125039693076896153626) (lf 991329) (lf 991329))) (node (node (lf 103914654638229) (lf 1080958476085461032) (lf 103914654638229) (lf 103914654638229)) (node (lf 13624713411) (lf 9150621005030519259220) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 8560027915313891016712) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 7305766427282834440228) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 7969849224932702535736) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 136350985551916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 1130500272888872972) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1126030764498763978) (lf 7305649320498383061004) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 81605370723245044590002182) (lf 12483387450) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 119858981978166) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 1130507971080994852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9224480056518695862450) (lf 8191327227616722354196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14564139157) (lf 7822194192156302082076) (lf 14564139157) (lf 14564139157)) (node (lf 1107989974220161190) (lf 123159664394326) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029675162) (lf 1130534363923857512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227913) (lf 7969822186842263846938) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 963872580610506792) (lf 6375612447) (lf 6375612447)) (node (lf 13758931139) (lf 1026938371241181270) (lf 13758931139) (lf 13758931139)) (node (lf 1603338648727339076) (lf 6789194527430081380360) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359031) (lf 6789194543922755797030) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3424627) (lf 8560181067388035842110) (lf 13221666949)) (node (lf 31338833174537) (lf 1026915281496997932) (lf 31338833174537) (lf 31338833174537)) (node (lf 6375989323) (lf 1130514567077117972) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929839) (lf 8560081960708442816524) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879456909) (lf 15301959780) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 8634112154473037873206) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068102) (lf 1130534359494672422) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577781943) (lf 792724797103849494) (lf 16577781943) (lf 16577781943))) (node (node (lf 85231410240267290920763402) (lf 116558702215196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 128657893703776) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 747672307484508168) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 972865486348173344) (lf 3195157) (lf 3195157))) (node (node (lf 10625756950164884652048) (lf 1008922871206674472) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687883331) (lf 8634103170363527299168) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808136231) (lf 8560145008904202862600) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178821) (lf 7453340380972290916390) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286727) (lf 3391829) (lf 1044931877552914474) (lf 286727)) (node (lf 29139809902627) (lf 1053968763756265512) (lf 29139809902627) (lf 29139809902627)) (node (lf 1777861) (lf 9150666053121420951658) (lf 1777861) (lf 1777861)) (node (lf 57731273498665) (lf 666609713483513868) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 352267) (lf 126453166161960) (lf 8191327257303536304202) (lf 352267)) (node (lf 58827831861283) (lf 12080627764) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107619411) (lf 1130494776270176282) (lf 6107619411) (lf 6107619411)) (node (lf 16040935654) (lf 8559982885914686996500) (lf 16040935654) (lf 16040935654))) (node (node (lf 46732801187861) (lf 1053962168901124186) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 8486484160886587736122) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711885015) (lf 1130512370469748792) (lf 16711885015) (lf 16711885015)) (node (lf 1941725) (lf 1044939574134423574) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236557) (lf 1035913684658733084) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251522628260181950494) (lf 8634085144969901506636) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018337) (lf 6051252706886319079432) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359011) (lf 855774093314965540) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1335431) (lf 3244383) (lf 8781505959779352690736) (lf 1335431)) (node (lf 1026919682631049378) (lf 8043618180232095678508) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 58829979607107) (lf 1130514566271811592) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712016103) (lf 1044912086343401484) (lf 16712016103) (lf 16712016103))) (node (node (lf 6346382602072256233604) (lf 12080734260) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 1053941277307781172) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 1130504672277626912) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 8560081965106489327636) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957683957892) (lf 128652189614186) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 131955086458956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558297154224275482) (lf 1130522267014070342) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195139) (lf 8560009910810986151962) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 963869282075574312) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161600707) (lf 1117009264277127252) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 6789149491433807593480) (lf 15504023779) (lf 15504023779)) (node (lf 3326251) (lf 8191237164420267802660) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3441003) (lf 8560172056890246201400) (lf 4630618117)) (node (lf 100066766635142) (lf 918828890439909420) (lf 100066766635142) (lf 100066766635142)) (node (lf 1495237412451287052) (lf 1130525561656688652) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726061) (lf 6494001588452941152268) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302667) (lf 1035930178205564986) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 128655075131446) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 1130531060825522212) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007221) (lf 747682203089190934) (lf 2007221) (lf 2007221))) (node (node (lf 14564139145) (lf 8486276978811053899804) (lf 14564139145) (lf 14564139145)) (node (lf 66524279136297) (lf 131955757547606) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305051) (lf 6124949611188743929864) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 8191210137324945391642) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 102263037575208) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 9150666042126304673878) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727093284) (lf 8191147077034557440008) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178809) (lf 8191147093527231856678) (lf 3178809) (lf 3178809)))) (node (node (node (lf 319495) (lf 3187075) (lf 8191327250706466537534) (lf 319495)) (node (lf 26940786647049) (lf 1080958477025542188) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 137999446966294) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833871) (lf 7969849200743446724620) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187977) (lf 16107233392) (lf 1187977) (lf 1187977)) (node (lf 3959873587) (lf 112162668904506) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 138001863180330) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 891803990382395414) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 87421711769747) (lf 125354795368476) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126004373065261210) (lf 126459138850916) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 69825364451415) (lf 855758700152012808) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 8560145022098342395936) (lf 3227927) (lf 3227927))) (node (node (lf 123705863954589) (lf 116556688949288) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504384708614) (lf 1035951068054077536) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407277777063) (lf 7453376393276635529224) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 8781505954281794551846) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3408215) (lf 999917870841004074) (lf 548875)) (node (lf 29139809902597) (lf 128651317035048) (lf 29139809902597) (lf 29139809902597)) (node (lf 15637979273) (lf 1130480481410842632) (lf 15637979273) (lf 15637979273)) (node (lf 66528037642341) (lf 7231790286609372577804) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1663115) (lf 9329164328) (lf 8560289168072744091736) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 9150539922645040398388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 1130507970409906202) (lf 14430150867) (lf 14430150867)) (node (lf 16175194349) (lf 8560009907512451268628) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537312403) (lf 1035951066443415563) (lf 10537312403) (lf 10537312403)) (node (lf 101716973625493) (lf 8486529196882861523002) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930389) (lf 1130534360702631992) (lf 136904298930389) (lf 136904298930389)) (node (lf 8523735135) (lf 1044943972181000214) (lf 8523735135) (lf 8523735135))) (node (node (lf 1279038238836817932) (lf 11543085096) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819316894) (lf 1053954471447314508) (lf 12819316894) (lf 12819316894)) (node (lf 123710025212065) (lf 8560009900915381501960) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211559) (lf 7231916400593078714404) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3514795) (lf 8560181059691454447664) (lf 1597579)) (node (lf 1026919682631049348) (lf 112161729380396) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99740291233317385788735498) (lf 1103463281961631756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712081641) (lf 7969687071156861091852) (lf 16712081641) (lf 16712081641))) (node (node (lf 7527046286980775231620) (lf 837769595577647158) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877965025420) (lf 8412553067204515938358) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1531272257522401300) (lf 1130514567882424352) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023635) (lf 7969849205141493235732) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044238822162438) (lf 774704900767809564) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669479) (lf 119860995244116) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350219) (lf 1130522267282505802) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 7010510430214329516058) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939732) (lf 98964502642728) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8338874188302428700867) (lf 981902374967394390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 7969741112153366380552) (lf 15772475619) (lf 15772475619)) (node (lf 3260721) (lf 8560199067492894195748) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9463472261) (lf 3244399) (lf 8560199078488010473528) (lf 9463472261)) (node (lf 1035927981061849222) (lf 8265105209906579554348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980237) (lf 1130488178797658132) (lf 13758980237) (lf 13758980237)) (node (lf 15906676941) (lf 8560036924712169029644) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140957193) (lf 1116994971498381370) (lf 1140957193) (lf 1140957193)) (node (lf 91882494582086001678942224) (lf 8265060179407863906358) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 1103483074916057126) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 855771894291628054) (lf 8523800631) (lf 8523800631))) (node (node (lf 118759605043336) (lf 8412526031313100505116) (lf 118759605043336) (lf 118759605043336)) (node (lf 136901614297269) (lf 125358956118106) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305045) (lf 7969624018563054534664) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 8191327230915257237530) (lf 3293453) (lf 3293453))) (node (node (lf 12819112095) (lf 15033172008) (lf 12819112095) (lf 12819112095)) (node (lf 14295801989) (lf 9150593986731289870426) (lf 14295801989) (lf 14295801989)) (node (lf 9003074085041039229092) (lf 7305739390291907379208) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506491) (lf 7305739406784581795878) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 85771235426332) (lf 8191246189211708604484) (lf 1630343)) (node (lf 57727112224777) (lf 8043600170231632674868) (lf 57727112224777) (lf 57727112224777)) (node (lf 16175079629) (lf 138000520839190) (lf 16175079629) (lf 16175079629)) (node (lf 69826438291503) (lf 7969903243938975268876) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 1106046) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 123157785346106) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987498068) (lf 138003608223786) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1121531563521933496) (lf 118753161723926) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120407060603027) (lf 136349911810076) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107373) (lf 15301853284) (lf 12685107373) (lf 12685107373)) (node (lf 105785658228184424664121374) (lf 972852292208476168) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162395) (lf 8560181050895361425440) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 1117010363385823272) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 9150621013826612281444) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941351) (lf 8781541966586139164680) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293511) (lf 8191246172719034187814) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 7305739412282139934768) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 8264952087519248678956) (lf 99517413499043) (lf 99517413499043)) (node (lf 1044953874094915720) (lf 1130491476527284232) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13282196222757368004648) (lf 8191020978444014092300) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 42333143965709) (lf 11543085063) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 8634058110177997701172) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 1130522264061280282) (lf 14698602707) (lf 14698602707)) (node (lf 16175177905) (lf 8191093040436098662420) (lf 16175177905) (lf 16175177905))) (node (node (lf 117108525670547) (lf 1117018061242564708) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 8855491099955487916090) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885013) (lf 1130522266477199422) (lf 16711885013) (lf 16711885013)) (node (lf 1040505) (lf 1044953867785797654) (lf 1040505) (lf 1040505))) (node (node (lf 103914386186389) (lf 1008900880973791272) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 8855446078252865290324) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961569) (lf 6789140484234552836104) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326247) (lf 8560081973902582349860) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 8560289146082511536176) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 123156845821996) (lf 30239724216359) (lf 30239724216359)) (node (lf 981896882577490058) (lf 1130491476795719692) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224444023324234498250) (lf 7969714092754625363980) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 647185) (lf 1035927979182309430) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 837769594705231926) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 1130534359092019232) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056371) (lf 7969885233938512265236) (lf 2056371) (lf 2056371))) (node (node (lf 12416458901) (lf 1026906483658653724) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925158) (lf 131955623329876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 1130525566756962392) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 8191102050933888303130) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 981884780365135912) (lf 1302559) (lf 1302559)) (node (lf 11953868503918561476612) (lf 9150593984532266614870) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772442787) (lf 855758700152176648) (lf 15772442787) (lf 15772442787)) (node (lf 3424565) (lf 8781695104366632828964) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 8191237178713918963774) (lf 10000375941)) (node (lf 57727112241189) (lf 981879285223211052) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832738445) (lf 137998641741844) (lf 14832738445) (lf 14832738445)) (node (lf 1957999) (lf 972854491231895564) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 14227767307) (lf 3288473609) (lf 3288473609)) (node (lf 11879678096) (lf 981884782781349942) (lf 11879678096) (lf 11879678096)) (node (lf 135804653068487) (lf 1130512369261789222) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 90162772344854) (lf 16712130791) (lf 16712130791))) (node (node (lf 32437539397651) (lf 7527109337371195686940) (lf 32437539397651) (lf 32437539397651)) (node (lf 1531963) (lf 136354072559706) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 8191020976244990836744) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 7969732118148251156512) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 16643981352) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 1053962168028708954) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 7305766411889671651336) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 8560118003799113007142) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740061023700435124228) (lf 94567328481320) (lf 8560199086184591867974) (lf 9740061023700435124228)) (node (lf 57728185999369) (lf 117659824472116) (lf 57728185999369) (lf 57728185999369)) (node (lf 1843345) (lf 138001997414422) (lf 1843345) (lf 1843345)) (node (lf 110621361578709332299202606) (lf 693635708220522516) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5570224147) (lf 1117004867103031372) (lf 5570224147) (lf 5570224147)) (node (lf 12550824099) (lf 131953878499386) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248956297302) (lf 1130507971886301232) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2056427) (lf 972874282441244694) (lf 2056427) (lf 2056427))) (node (node (lf 120409073868947) (lf 8265105201110486532124) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684992669) (lf 136355146301546) (lf 12684992669) (lf 12684992669)) (node (lf 123710025162911) (lf 6125012661583527231496) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293467) (lf 6494001601647080685604) (lf 3293467) (lf 3293467))) (node (node (lf 87650737709102135901454371) (lf 1026943867054456872) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14564253893) (lf 9150666049822886068324) (lf 14564253893) (lf 14564253893)) (node (lf 9076870068535266394278) (lf 8560262102494514708488) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244363) (lf 8560199068592405823526) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 8781650069469870669862) (lf 155653)) (node (lf 15235080355) (lf 1080989262411497512) (lf 15235080355) (lf 15235080355)) (node (lf 1630345) (lf 9150666050922397696102) (lf 1630345) (lf 1630345)) (node (lf 1908841) (lf 5903624713299868942348) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 1138728) (lf 8560289158177139441734) (lf 1138699)) (node (lf 32438613270563) (lf 128654940913716) (lf 32438613270563) (lf 32438613270563)) (node (lf 6107603027) (lf 138004682096662) (lf 6107603027) (lf 6107603027)) (node (lf 131957436268774) (lf 693635709294297108) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14161240211) (lf 1035947770123173978) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112869924) (lf 8043744288718243676218) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14564384981) (lf 1130531061630828592) (lf 14564384981) (lf 14564384981)) (node (lf 2056381) (lf 891817184522125334) (lf 2056381) (lf 2056381))) (node (node (lf 8043618172539877081226) (lf 9150611967044938924060) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732412989545260630046) (lf 954875279644983372) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123160269340830) (lf 7453178234893030866952) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211553) (lf 8191102056431446442020) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597573) (lf 3490139) (lf 7305766433879904206896) (lf 1597573)) (node (lf 125905692565637) (lf 8264961094718503436332) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829040083011) (lf 1130504670667014152) (lf 58829040083011) (lf 58829040083011)) (node (lf 15638257893) (lf 76968632696844) (lf 15638257893) (lf 15638257893))) (node (node (lf 81000833945388945089052676) (lf 1080958477897957420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 8855464075059188760628) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 1130494776672829472) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 972858889278406676) (lf 679987) (lf 679987))) (node (node (lf 14295408773) (lf 126453166358630) (lf 14295408773) (lf 14295408773)) (node (lf 34638441930775) (lf 125358016593996) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 1130525565414785092) (lf 1794139) (lf 1794139)) (node (lf 925793) (lf 720660605593452570) (lf 925793) (lf 925793))) (node (node (lf 121506840682645) (lf 1116987273641295912) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161584323) (lf 1035944470984310868) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 8781388844198808289288) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 8560145024297365651492) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3539303) (lf 8191210153817619808312) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 11543756844) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 1130507969470382092) (lf 1679437) (lf 1679437)) (node (lf 16175177963) (lf 7969732107153134878732) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187979) (lf 981886982408585274) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 123157516910646) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 1130512369127571492) (lf 1761367) (lf 1761367)) (node (lf 2040053) (lf 8560262109091584475156) (lf 2040053) (lf 2040053))) (node (node (lf 12416458889) (lf 7895981168451274506268) (lf 12416458889) (lf 12416458889)) (node (lf 1515577) (lf 125358687682646) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 5460866824533992112136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260681) (lf 8560117997202043240474) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 1008908577555300392) (lf 2080595991) (lf 2080595991)) (node (lf 14295802051) (lf 8634112172065223917654) (lf 14295802051) (lf 14295802051)) (node (lf 1603338648727339044) (lf 7010555456314998652936) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408183) (lf 7010555472807673069606) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3539315) (lf 8781541996272953114686) (lf 13221798021)) (node (lf 57728185999399) (lf 9150620983040286703660) (lf 57728185999399) (lf 57728185999399)) (node (lf 7449731147) (lf 1130525562193559572) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574823) (lf 7969822179145682452492) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187981) (lf 15436177510) (lf 1187981) (lf 1187981)) (node (lf 3691421747) (lf 1035927978309894198) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621101254) (lf 138000520839210) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16577650871) (lf 828753594659684374) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590831888008332066826) (lf 117658213859356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 131956428636256) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 74769609441288) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 7969786161343779700768) (lf 3227925) (lf 3227925))) (node (node (lf 10625756950164884652048) (lf 1026937269984591912) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687948871) (lf 9150612004428334268512) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 8781505937789120135176) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 7969849215037097885734) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3424597) (lf 1044936275599491114) (lf 548871)) (node (lf 55528088969251) (lf 1080990361923141672) (lf 55528088969251) (lf 55528088969251)) (node (lf 1908933) (lf 1080992561886003306) (lf 1908933) (lf 1908933)) (node (lf 66528037642343) (lf 6493920523659648335884) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 614411) (lf 128652189450280) (lf 8560262138778398425162) (lf 614411)) (node (lf 90067113590792198824411146) (lf 9150503893848021368884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839151171) (lf 137999044395034) (lf 5839151171) (lf 5839151171)) (node (lf 1974385) (lf 720657307058569236) (lf 1974385) (lf 1974385))) (node (node (lf 10182836931262867980292) (lf 1117012563684425818) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387139475112755220) (lf 8634058113476532584506) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1777879) (lf 1130514569493037112) (lf 1777879) (lf 1777879)) (node (lf 1941693) (lf 1071961172301299734) (lf 1941693) (lf 1941693))) (node (node (lf 15944730714125) (lf 1053928083168247836) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309471) (lf 9150593979034708475980) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338081) (lf 6125039683181291503624) (lf 6510338081) (lf 6510338081)) (node (lf 3195173) (lf 1044925280483098660) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3277151) (lf 7305793455477668479024) (lf 1597575)) (node (lf 1026915284114751620) (lf 8633913990591875072044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 1130525561388253192) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803301) (lf 6125012663782550487052) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7526974222789667537028) (lf 1026919680415924276) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 846773498580074636) (lf 102266795671606) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1531272257522516036) (lf 1130507970812559392) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007251) (lf 8560117993903508357140) (lf 2007251) (lf 2007251))) (node (node (lf 47832446984211) (lf 1117024658312331376) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104703966975552176150) (lf 136353133035596) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558297154224209946) (lf 1130525565549002822) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3219847) (lf 7969732114849716273178) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 1008905279020367912) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 8412697199984778100822) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 7010510420318724866056) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 8560181053094384680996) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3457387) (lf 8560181064089500958776) (lf 2483200005)) (node (lf 126455045701766) (lf 9150539918246993887276) (lf 126455045701766) (lf 126455045701766)) (node (lf 13758980293) (lf 1130531059214909452) (lf 13758980293) (lf 13758980293)) (node (lf 16175177957) (lf 6789149493632830849036) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302663) (lf 1053944576446644282) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 131953610063926) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 1130534359360454692) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 855768595756695574) (lf 2023543) (lf 2023543))) (node (node (lf 101165808386184) (lf 9150359765465805717532) (lf 101165808386184) (lf 101165808386184)) (node (lf 66524279119913) (lf 136353804124246) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853205) (lf 6493884492663606050824) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 7969885237237047148570) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 14227767336) (lf 6375596055) (lf 6375596055)) (node (lf 14295867589) (lf 1080981566769725526) (lf 14295867589) (lf 14295867589)) (node (lf 128108474179749) (lf 8560081958509419560968) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 8560081975002093977638) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3219847) (lf 8560262132181328658494) (lf 581639)) (node (lf 57727649128485) (lf 1116987274044571692) (lf 57727649128485) (lf 57727649128485)) (node (lf 1843405) (lf 137999715434518) (lf 1843405) (lf 1843405)) (node (lf 69826438324303) (lf 8560145011103226118156) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879587985) (lf 16107044875) (lf 11879587985) (lf 11879587985)) (node (lf 12282405043) (lf 116560715481146) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 138001997414442) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456441) (lf 972868784883023894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 102815008792731) (lf 126454307012636) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126003273486450842) (lf 128658162139236) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364451407) (lf 882780298318888968) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 7969876233336327274528) (lf 3277079) (lf 3277079))) (node (node (lf 15100813471) (lf 1008923970718318632) (lf 15100813471) (lf 15100813471)) (node (lf 12027736550504854511622) (lf 1117015861346893920) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 128108608413863) (lf 7969885227341442498568) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 7305793449980110340134) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 1044953867785797674) (lf 286739)) (node (lf 55528894308389) (lf 1117024657037197352) (lf 55528894308389) (lf 55528894308389)) (node (lf 1908953) (lf 1130484879457419272) (lf 1908953) (lf 1908953)) (node (lf 62129454227497) (lf 7305577262904345001996) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1155085) (lf 819749693805658123) (lf 8781695132953935151192) (lf 1155085)) (node (lf 1417261) (lf 8265105214304626065460) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 1130511268944838682) (lf 14698586323) (lf 14698586323)) (node (lf 16175194345) (lf 6789140490831622602772) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147925139) (lf 1117015862219309152) (lf 12147925139) (lf 12147925139)) (node (lf 103915996881045) (lf 8634112156672061128762) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272277) (lf 1130511271360757822) (lf 15101272277) (lf 15101272277)) (node (lf 8523735103) (lf 1071965570347876374) (lf 8523735103) (lf 8523735103))) (node (node (lf 88521223397525) (lf 954857684640038952) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819284126) (lf 8486466160781729382484) (lf 12819284126) (lf 12819284126)) (node (lf 15101321433) (lf 6125057697579801018376) (lf 15101321433) (lf 15101321433)) (node (lf 3227943) (lf 7305703376888051138596) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3375461) (lf 7969903263730184568880) (lf 1335443)) (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 1130484879725854732) (lf 120410282221763) (lf 120410282221763)) (node (lf 1925227) (lf 8559982881516640485388) (lf 1925227) (lf 1925227))) (node (node (lf 139271) (lf 12214255627) (lf 139271) (lf 139271)) (node (lf 1062952877763625100) (lf 8486340043499488362550) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307530437) (lf 1130522264463933472) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023603) (lf 8560145015501272629268) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044239291965446) (lf 810733698323644444) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642841255) (lf 123159530176596) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510733439179) (lf 1130525565817438282) (lf 121510733439179) (lf 121510733439179)) (node (lf 3285391) (lf 7305658335394219212826) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939724) (lf 837769590141796392) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 8412724221582542372950) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 8191102041038283653128) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 8191327236412815376420) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3260783) (lf 8191327247407931654200) (lf 10000343173)) (node (lf 26940786663461) (lf 963864886713696300) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849541) (lf 1130491477332590612) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676909) (lf 8781397853597086302220) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 102263642112058) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 918834387998048310) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151174) (lf 1130504672680280102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 891800691847462934) (lf 7986798679) (lf 7986798679))) (node (node (lf 118759605141640) (lf 9150395794262824747036) (lf 118759605141640) (lf 118759605141640)) (node (lf 16711622839) (lf 126458467762266) (lf 16711622839) (lf 16711622839)) (node (lf 15101305037) (lf 8190984947447971807240) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 8560262112390119358490) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 15301640232) (lf 14966595743) (lf 14966595743)) (node (lf 15369543813) (lf 1026940570264436826) (lf 15369543813) (lf 15369543813)) (node (lf 9003056068993060733092) (lf 7969822176946659196936) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522875) (lf 7453313359374526644262) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 1026906486276390940) (lf 8560181070686570725444) (lf 1122313)) (node (lf 31339370061833) (lf 102266661453876) (lf 31339370061833) (lf 31339370061833)) (node (lf 15101173905) (lf 138001057775638) (lf 15101173905) (lf 15101173905)) (node (lf 110621361578709332567834670) (lf 8191327223218675843084) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1543675923) (lf 1032203) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 125356808634426) (lf 12550856883) (lf 12550856883)) (node (lf 1549291054346977364) (lf 138004279394346) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1121531563521802424) (lf 828759092217905174) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120409073885339) (lf 10470015004) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 131956831289446) (lf 12685107357) (lf 12685107357)) (node (lf 105785658223678075989245982) (lf 999873890375352328) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195163) (lf 7969903254934091546656) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 1053962166686400552) (lf 2617548835) (lf 2617548835)) (node (lf 15503909063) (lf 1035953267077333092) (lf 15503909063) (lf 15503909063)) (node (lf 131407143297191) (lf 7969903241739952013320) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342663) (lf 8560181054193896308774) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 7969822198936891752496) (lf 1106053)) (node (lf 125905692565667) (lf 8855247897879028072492) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 1130493675550572552) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044840) (lf 8559955859918876213260) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 42334217707533) (lf 11543863340) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 9150566944242804670516) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 1130525562596212762) (lf 14430134467) (lf 14430134467)) (node (lf 16175145137) (lf 8560027921910960783380) (lf 16175145137) (lf 16175145137))) (node (node (lf 10537312389) (lf 1053968765970890854) (lf 10537312389) (lf 10537312389)) (node (lf 9002857884217955877012) (lf 1053944575842664506) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950553) (lf 1130525565012131902) (lf 16711950553) (lf 16711950553)) (node (lf 1040497) (lf 1071975465952673814) (lf 1040497) (lf 1040497))) (node (node (lf 103914386186381) (lf 1026915279751708712) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730115) (lf 1008922873220038740) (lf 5033730115) (lf 5033730115)) (node (lf 15101304993) (lf 7305649318299359805448) (lf 15101304993) (lf 15101304993)) (node (lf 3408169) (lf 8781442902787499622436) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1089541) (lf 3506533) (lf 8781695110963702595632) (lf 1089541)) (node (lf 56628540153895) (lf 125355869110316) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053954476615417994) (lf 1130493675819008012) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1126030764565946594) (lf 8560009903114404757516) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 647179) (lf 1053942377691824182) (lf 647179) (lf 647179)) (node (lf 4228259887) (lf 112162400469046) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 1130494776941264932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1859795) (lf 8191246162823429537812) (lf 1859795) (lf 1859795))) (node (node (lf 14563942549) (lf 6641602571436743295004) (lf 14563942549) (lf 14563942549)) (node (lf 1107989974287311026) (lf 136353669906516) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122610245001371) (lf 1130534362850115672) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 972862187813290010) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 1116992771199516712) (lf 2214846491) (lf 2214846491)) (node (lf 11953940561512599404548) (lf 1008923972731666518) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8634112179769926238370) (lf 891787497708011528) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473717) (lf 828753594659717158) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 8560172060188781084734) (lf 11074117765)) (node (lf 31339370061863) (lf 8412724198492798189612) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906480269) (lf 1130500273425743892) (lf 15906480269) (lf 15906480269)) (node (lf 62129856929895) (lf 1044912086343565324) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288604689) (lf 14630871130) (lf 3288604689) (lf 3288604689)) (node (lf 16107577516) (lf 8412724203990356328502) (lf 16107577516) (lf 16107577516)) (node (lf 9076798002144061571270) (lf 1130514568285077542) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 792723697592205334) (lf 16712130775) (lf 16712130775))) (node (node (lf 50029725442067) (lf 8043618171436002656284) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576050203) (lf 14630764634) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 693629111150755848) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 8560027928508030550048) (lf 3293455) (lf 3293455))) (node (node (lf 999903581619609754) (lf 1032232) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125908377182341) (lf 1080983765792981082) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 7453340364479616499720) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 8781478932684030279718) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1188972292462395396) (lf 98965375057960) (lf 8781560015069509140550) (lf 1188972292462395396)) (node (lf 89464347826477860678582308) (lf 119858847760436) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1974417) (lf 138002265882646) (lf 1974417) (lf 1974417)) (node (lf 110621361574202983892762670) (lf 747678904554274836) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10403094675) (lf 1117009265149542484) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 136351925076026) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248956297300) (lf 1130512369932877872) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2056411) (lf 999895880608120854) (lf 2056411) (lf 2056411))) (node (node (lf 6862900449933387776138) (lf 963856090620674076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 851282596235411612) (lf 15704506474) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 122610245099679) (lf 693629112224530440) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440925) (lf 6789149506826970382372) (lf 3440925) (lf 3440925))) (node (node (lf 11208532131) (lf 1035951066443415592) (lf 11208532131) (lf 11208532131)) (node (lf 15637995717) (lf 1080989263351119972) (lf 15637995717) (lf 15637995717)) (node (lf 8781695141208057757862) (lf 8560289124092278980616) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260747) (lf 8781559997477323096102) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3539277) (lf 8781695105466144456742) (lf 286725)) (node (lf 1017911383462019235) (lf 1117018059967332392) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14564253833) (lf 1080990362862747750) (lf 14564253833) (lf 14564253833)) (node (lf 62129454243941) (lf 6051198665889813790732) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 106507) (lf 125353654517800) (lf 8781650087062056714310) (lf 106507)) (node (lf 58827831877675) (lf 131953475846196) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933443) (lf 1130491477735243802) (lf 5704933443) (lf 5704933443)) (node (lf 16108085482) (lf 7010456383720266088468) (lf 16108085482) (lf 16108085482))) (node (node (lf 945853788618653843) (lf 1035947770391609434) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1387139475112869908) (lf 963872583295090746) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 136904298930391) (lf 1130534360165761072) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007261) (lf 972881979022753814) (lf 2007261) (lf 2007261))) (node (node (lf 1286173) (lf 1026906485403975708) (lf 1286173) (lf 1286173)) (node (lf 11732696719070832476190) (lf 8265105227498765598796) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610177982622) (lf 7969687068957837836296) (lf 122610177982622) (lf 122610177982622)) (node (lf 3244321) (lf 8560036937906308562980) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1138823) (lf 3539291) (lf 7969849220534656024624) (lf 1138823)) (node (lf 125906229436549) (lf 819749698637578284) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979623499) (lf 1130507969201946632) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803303) (lf 792710503452557324) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000834017446539126980612) (lf 1116987273641295879) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 1026919679543509044) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369429) (lf 137999447048224) (lf 48933972369429) (lf 48933972369429)) (node (lf 1666396739890462770) (lf 7010555462912068419604) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14295670933) (lf 1080992562758418538) (lf 14295670933) (lf 14295670933)) (node (lf 31339772698647) (lf 126457528238156) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909840411) (lf 1130534361507938372) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 7010483408616565243930) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 94566456066088) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235326147) (lf 1053958869493825620) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 747672307753074696) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 8781505953182282924068) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 8560145035292481929272) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 8265060173910305767468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 1130512367516958732) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726117) (lf 8191093036038052151308) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187975) (lf 981886982677020730) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 125356540198966) (lf 4228243495) (lf 4228243495)) (node (lf 48934106587207) (lf 1130514568150859812) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007269) (lf 8781695095570539806740) (lf 2007269) (lf 2007269))) (node (node (lf 14563942537) (lf 8043555121041219354652) (lf 14563942537) (lf 14563942537)) (node (lf 31339772813353) (lf 126458199326806) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224362949183415074970) (lf 630578716099051528) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293449) (lf 7231979445490303877146) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 1035930175722176552) (lf 4228112411) (lf 4228112411)) (node (lf 15369543875) (lf 9150621006130030886998) (lf 15369543875) (lf 15369543875)) (node (lf 13134550210374361710628) (lf 7305703361494888349704) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473719) (lf 7305703377987562766374) (lf 3473719) (lf 3473719)))) (node (node (node (lf 73735) (lf 3252619) (lf 7969903271426765963326) (lf 73735)) (node (lf 57727112241161) (lf 1035922480751755308) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989319) (lf 1130534358286712852) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574799) (lf 8560117989505461846028) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805715081) (lf 15704342535) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 9150666024534118629430) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568553951430) (lf 138001057775658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117028512710705334) (lf 855775192826560534) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 85232590957989897477251082) (lf 119857237147676) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126004373065261234) (lf 136354475212896) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690001999) (lf 792708304429301768) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162391) (lf 7969849211738563002400) (lf 3162391) (lf 3162391))) (node (node (lf 1297089471455674384) (lf 1035944469373550632) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12027664488512300269574) (lf 1026943868799320160) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108203214755541699262988326) (lf 7305793433487435923464) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227973) (lf 8191210143922015158310) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3490133) (lf 1044939574134423594) (lf 155659)) (node (lf 29140078370853) (lf 1117019159478976552) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613961) (lf 1117021358905032810) (lf 1613961) (lf 1613961)) (node (lf 62129454243881) (lf 6789068428839538032652) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1155211) (lf 136348770959400) (lf 8781623067663315697738) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 7896161325630509187124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107586627) (lf 1130500273828397082) (lf 6107586627) (lf 6107586627)) (node (lf 62129856913457) (lf 7010483405318030360596) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182981046450943836164) (lf 119855828156506) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 99517816152213) (lf 8855419042361449857082) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885015) (lf 1130525564609478712) (lf 16711885015) (lf 16711885015)) (node (lf 1810621) (lf 1044942872669356054) (lf 1810621) (lf 1810621))) (node (node (lf 18143888187405) (lf 1080949680932519964) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015844192414) (lf 8634103159368411021388) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510288929) (lf 7969714090555602108424) (lf 6510288929) (lf 6510288929)) (node (lf 3227941) (lf 6789194542823244169252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3318163) (lf 7969885249331675054128) (lf 1204363)) (node (lf 1026919682161262724) (lf 9150422824656682041388) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291179273090748661770) (lf 1130531058946473992) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145189) (lf 693631311247785996) (lf 16175145189) (lf 16175145189))) (node (node (lf 7527046280383705464964) (lf 1035926879670681652) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062952877965025444) (lf 8043618185729653817398) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1531272257522515988) (lf 1130511269347491872) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056439) (lf 7231979442191768993812) (lf 2056439) (lf 2056439))) (node (node (lf 10256632915856606773254) (lf 136348502573176) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 13691240524) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558295504352788506) (lf 1130531063107223622) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227907) (lf 747682203357724698) (lf 3227907) (lf 3227907))) (node (node (lf 6936696433977169445004) (lf 1080962874132037672) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161633475) (lf 8634058128869695373398) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 7305658325498614562824) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 7969903257133114802212) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3506539) (lf 8781541992974418231352) (lf 4630683653)) (node (lf 1035927981061849222) (lf 954857687458938924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832738507) (lf 1130534357749841932) (lf 14832738507) (lf 14832738507)) (node (lf 16175177933) (lf 7010510422517748121612) (lf 16175177933) (lf 16175177933))) (node (node (lf 86871083401350) (lf 1053944576715079738) (lf 86871083401350) (lf 86871083401350)) (node (lf 62125695672361) (lf 136351656640566) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 137999849701414) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 972862187813158934) (lf 8523800679) (lf 8523800679))) (node (node (lf 118757994430600) (lf 774704906270769180) (lf 118757994430600) (lf 118757994430600)) (node (lf 1405154423445291048) (lf 14362329174) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14832853197) (lf 7010393326728413020168) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 8191246166121964421146) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 14362001448) (lf 6375858207) (lf 6375858207)) (node (lf 15369609413) (lf 1117010363788755030) (lf 15369609413) (lf 15369609413)) (node (lf 130307497435301) (lf 8781442887394336833544) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391803) (lf 7010591501604692099110) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3416479) (lf 8560289153779092930622) (lf 1122439)) (node (lf 31338833158153) (lf 6863008549512073887796) (lf 31338833158153) (lf 31338833158153)) (node (lf 1974477) (lf 137999849668630) (lf 1974477) (lf 1974477)) (node (lf 69826438324271) (lf 8560181039900245147660) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1319057) (lf 16107266160) (lf 1319057) (lf 1319057)) (node (lf 12550840499) (lf 117660227125306) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 138002265882666) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 999890383049900054) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120407194837147) (lf 128653330300956) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004372998078618) (lf 131956697071716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418639) (lf 891787497707847688) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293463) (lf 7969885240535582031904) (lf 3293463) (lf 3293463))) (node (node (lf 15100813469) (lf 1026938369496236072) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 8634112179761805312100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 8191246156226359771144) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227975) (lf 7453376409769309945894) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3211609) (lf 1044957166320730154) (lf 548883)) (node (lf 55528894341157) (lf 136347898544168) (lf 55528894341157) (lf 55528894341157)) (node (lf 1777801) (lf 137997836271624) (lf 1777801) (lf 1777801)) (node (lf 66527500738601) (lf 7453151215494289850380) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 24740152582149) (lf 837764092583575559) (lf 8781695136252470034526) (lf 24740152582149)) (node (lf 26941055131685) (lf 8634040095779488186420) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 1130512368456482842) (lf 14295916739) (lf 14295916739)) (node (lf 132507192074417) (lf 7010501419716539875348) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295408787) (lf 1035953267949748324) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424759972) (lf 8855473085556978401338) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885013) (lf 1130512370872401982) (lf 16711885013) (lf 16711885013)) (node (lf 8523604031) (lf 972888576092618774) (lf 8523604031) (lf 8523604031))) (node (node (lf 88521223397517) (lf 963864884028997672) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015844192414) (lf 8855401042256591503444) (lf 105015844192414) (lf 105015844192414)) (node (lf 123710025179297) (lf 738665108498317320) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260711) (lf 7969786163542802956324) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3391845) (lf 8191327243009885143088) (lf 1597587)) (node (lf 30239321546787) (lf 117659287601196) (lf 30239321546787) (lf 30239321546787)) (node (lf 129207314784459) (lf 137998104707084) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 720652909012058124) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 12214951990) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 8633913996089433210934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 117112149942421) (lf 1130525562998865952) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056419) (lf 7969876226739257507860) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546408279781031942) (lf 10469310492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 125358553464916) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733373595) (lf 1130531063375659082) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 7453232287984164061210) (lf 3293443) (lf 3293443))) (node (node (lf 8117414155484147122316) (lf 12214255656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 8634085150467459645526) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 8560036922513145774088) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 8560262117887677497380) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 8781695115361749106744) (lf 11074084997)) (node (lf 31338833174565) (lf 8634058105779951190060) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713566560397) (lf 1130493676355878932) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 855760899175432204) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 102263910547514) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 8486466144289054965814) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881991) (lf 1130507971215212582) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 972865486348091414) (lf 7986798647) (lf 7986798647))) (node (node (lf 972878685320413320) (lf 100066027552796) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16711622837) (lf 128657491050586) (lf 16711622837) (lf 16711622837)) (node (lf 15101304989) (lf 8559919828922833928200) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 6125057710773940551712) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 15704342568) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 8634112174264247173210) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 8560117987306438590472) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211583) (lf 7969822193439333613606) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9740061023700435124228) (lf 1035913685531148316) (lf 8560262135479863541828) (lf 9740061023700435124228)) (node (lf 57728186064937) (lf 9150422829054728552500) (lf 57728186064937) (lf 57728186064937)) (node (lf 16174915729) (lf 138001460477974) (lf 16174915729) (lf 16174915729)) (node (lf 110620845065368920025317422) (lf 8560262104693537964044) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812111379) (lf 1138814) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 126456320278586) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987498068) (lf 138004682096682) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 9187586568371679461560) (lf 855780690384781334) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 120407194820755) (lf 954848891365916700) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685058221) (lf 15436071014) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195735) (lf 1071931485487022088) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244315) (lf 8560262115688654241824) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 1117012562409111592) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575395639430) (lf 8855491123045232099428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805189808295) (lf 8191264170624869285896) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162443) (lf 8781541983078813581350) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 8560118009296671146032) (lf 1138821)) (node (lf 125906229436579) (lf 9150395803058917769260) (lf 125906229436579) (lf 125906229436579)) (node (lf 50033081294923) (lf 1130494775062216712) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860028456) (lf 8781316788803793485836) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 42333143932933) (lf 981879286095626284) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915728511141) (lf 8412724202890844700724) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 1130531060154433562) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 6789149498030877360148) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12147990677) (lf 1080990361923141643) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424645268) (lf 1080966173606936634) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843417) (lf 1130531062570352702) (lf 1843417) (lf 1843417)) (node (lf 1040481) (lf 1044957166320730134) (lf 1040481) (lf 1040481))) (node (node (lf 121506572230797) (lf 1035922479140667432) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033746499) (lf 8486529211176512684116) (lf 5033746499) (lf 5033746499)) (node (lf 15101272225) (lf 7969732104954111623176) (lf 15101272225) (lf 15101272225)) (node (lf 3457321) (lf 7010591500505180471332) (lf 3457321) (lf 3457321)))) (node (node (node (lf 872488965) (lf 3539301) (lf 7305766438277950718008) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 128654404042796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053962173263995018) (lf 1130494775330652172) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1126030764565946570) (lf 6493992581253686394892) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 647199) (lf 12482723847) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 116560447045686) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 137999715483684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1859763) (lf 8560181044298291658772) (lf 1859763) (lf 1859763))) (node (node (lf 12416360585) (lf 6715389547731715719196) (lf 12416360585) (lf 12416360585)) (node (lf 1107986675685277862) (lf 14228111444) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 120410684874907) (lf 1130531064717836382) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 7969786158045244817434) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 100064014286888) (lf 2214846487) (lf 2214846487)) (node (lf 11953940565910645915652) (lf 8486529212276024311894) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 972852292208640008) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 909818389160345638) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 7969885257028256448574) (lf 13221601413)) (node (lf 26940786663433) (lf 1008900882987483180) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 1130507970007253012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574827) (lf 7010555458514021908492) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9731940489) (lf 15033491552) (lf 9731940489) (lf 9731940489)) (node (lf 131953275011216) (lf 9150593966940080570422) (lf 131953275011216) (lf 131953275011216)) (node (lf 999917878962176198) (lf 1130525563401519142) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16712130743) (lf 891802890870751254) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738724379) (lf 8633913981795782049820) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 125359358771296) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8265136760400524181660) (lf 720650709317632008) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326223) (lf 6789149504627947126816) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 112158642372648) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 1117012562812010586) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 7969849198544423469064) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 7231979452087373643814) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188972292932182022) (lf 100064886702120) (lf 8191327255104513048646) (lf 1188972292932182022)) (node (lf 89464347826474012186542088) (lf 123157382692916) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 131956429389968) (lf 138003205521430) (lf 131956429389968) (lf 131956429389968)) (node (lf 132507192090855) (lf 972858889278242836) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013707411) (lf 981902375571374166) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 12483280954) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709622509781) (lf 1130514568956166192) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056379) (lf 855785088431357974) (lf 2056379) (lf 2056379))) (node (node (lf 8043492070650799079562) (lf 8265123215508996046876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 136355548954736) (lf 1564735) (lf 1564735)) (node (lf 123160269373654) (lf 6493947543058389352456) (lf 123160269373654) (lf 123160269373654)) (node (lf 3490077) (lf 7010510435711887654948) (lf 3490077) (lf 3490077))) (node (node (lf 12013838499) (lf 1117015860944044072) (lf 12013838499) (lf 12013838499)) (node (lf 13356277897) (lf 8855491124144743727206) (lf 13356277897) (lf 13356277897)) (node (lf 9076843046387410583718) (lf 8781695088973470040072) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293515) (lf 8191327237512327004198) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 855780690384781354) (lf 548869)) (node (lf 1351717) (lf 125352782102568) (lf 1351717) (lf 1351717)) (node (lf 15637995657) (lf 1117019159881777254) (lf 15637995657) (lf 15637995657)) (node (lf 66527500755045) (lf 6124985642184786214924) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 221195) (lf 126452897726504) (lf 8781695123058330501190) (lf 221195)) (node (lf 58827831894059) (lf 136351522422836) (lf 58827831894059) (lf 58827831894059)) (node (lf 5704933395) (lf 1130493676758532122) (lf 5704933395) (lf 5704933395)) (node (lf 16108085478) (lf 7969687075554907602964) (lf 16108085478) (lf 16108085478))) (node (node (lf 1220629) (lf 1053962166686400519) (lf 1220629) (lf 1220629)) (node (lf 11363446580124630417428) (lf 8265123232001670463546) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15101272279) (lf 1130507972423172152) (lf 15101272279) (lf 15101272279)) (node (lf 2007229) (lf 999903577189629974) (lf 2007229) (lf 2007229))) (node (node (lf 18143888236565) (lf 8634112140179386712092) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719070564040734) (lf 8412724216084984234060) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843297) (lf 8191047997842755108872) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 8781397866791225835556) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 3211615) (lf 8560145030894435418160) (lf 1204359)) (node (lf 810742502000967812) (lf 102266124582956) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979639883) (lf 1130512367248523272) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175145191) (lf 972854491231731724) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552966797) (lf 1116987274916986924) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 9150639001836842729524) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734814781461) (lf 1130500274231050272) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023669) (lf 7969786154746709934100) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626117) (lf 1117021359777448042) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 128656551526476) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 1130514570432561222) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3187075) (lf 7969714100451206758426) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 12080021544) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624729795) (lf 1080980467258097748) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 6494001586253917896712) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 7969876235535350530084) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3359083) (lf 8781505964177399201848) (lf 2483134469)) (node (lf 127005875298467) (lf 9150503889449974857772) (lf 127005875298467) (lf 127005875298467)) (node (lf 182524098199620) (lf 1130514566540247052) (lf 182524098199620) (lf 182524098199620)) (node (lf 15906726093) (lf 8560027917512914272268) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302673) (lf 1026922978950807610) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 126456051843126) (lf 7449468967) (lf 7449468967)) (node (lf 48934106587159) (lf 1130525563267301412) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007253) (lf 720660604922314774) (lf 2007253) (lf 2007253))) (node (node (lf 14564139169) (lf 8412490002516081475612) (lf 14564139169) (lf 14564139169)) (node (lf 66524279136309) (lf 128657222615126) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 5682227753418909384712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 7969849208440028119066) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 1116994970222805032) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1053959969005453398) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 7969786148149640167432) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522871) (lf 7969786164642314584102) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3449251) (lf 8560199081786545356862) (lf 188423)) (node (lf 31339370061861) (lf 9150638997438796218412) (lf 31339370061861) (lf 31339370061861)) (node (lf 7449731143) (lf 137999044263958) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 7305766414088694906892) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456905) (lf 15704612970) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 1116992771602710582) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 138001460477994) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 882796790993436694) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 123155772080156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224227824150620029082) (lf 15033417824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 828737101985136648) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211543) (lf 8191210140623480274976) (lf 3211543) (lf 3211543))) (node (node (lf 10805829789) (lf 1117009263874179112) (lf 10805829789) (lf 10805829789)) (node (lf 12027736546106338197510) (lf 9150621011627589025888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777095) (lf 7969876220142187741192) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342661) (lf 8560145025396877279270) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3539285) (lf 972888576092618794) (lf 286731)) (node (lf 55528357437477) (lf 1080992560946429992) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564237449) (lf 1117024657439916144) (lf 14564237449) (lf 14564237449)) (node (lf 66527500754985) (lf 7010429357724455305228) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1269899) (lf 8456044555) (lf 8781695125257353756746) (lf 1269899)) (node (lf 90068884532267570048622602) (lf 8265096207105371308084) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107586579) (lf 1130504671874973722) (lf 6107586579) (lf 6107586579)) (node (lf 7584161841) (lf 7969714097152671875092) (lf 7584161841) (lf 7584161841))) (node (node (lf 10182981059645083369476) (lf 119856096591962) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916265447589) (lf 981886981804605498) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272277) (lf 1130531062167699512) (lf 15101272277) (lf 15101272277)) (node (lf 1126034063100707004) (lf 972886377069330454) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1279039888305635348) (lf 810742494416699432) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819316918) (lf 1026932873683042380) (lf 12819316918) (lf 12819316918)) (node (lf 15101321437) (lf 8191075019440519381000) (lf 15101321437) (lf 15101321437)) (node (lf 3162407) (lf 7010555471708161441828) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3342687) (lf 8191246178216592326704) (lf 1335435)) (node (lf 8412526040113556504708) (lf 837764097147093036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385855918090) (lf 1130534357481406472) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712016101) (lf 7010456379322219577356) (lf 16712016101) (lf 16712016101))) (node (node (lf 7527046286980976582794) (lf 837769590141796359) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693858444) (lf 8264979114614571089974) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531270608053633044) (lf 1130512368859136032) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023651) (lf 7305766418486741418004) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 136348771008632) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 117661971955796) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350227) (lf 1130534361642156102) (lf 122610379350227) (lf 122610379350227)) (node (lf 3252619) (lf 6789149501329412243482) (lf 3252619) (lf 3252619))) (node (node (lf 8117288054694580748428) (lf 1116991671687872552) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235375299) (lf 9150566962934502342742) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 7453232278088559411208) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 8191264186018032074788) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 7969903268128231079992) (lf 4630814725)) (node (lf 126456052375686) (lf 8043744281021662281772) (lf 126456052375686) (lf 126456052375686)) (node (lf 15906480331) (lf 137998641578004) (lf 15906480331) (lf 15906480331)) (node (lf 16175177901) (lf 7969741114352389636108) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 1080966174479351866) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 12214845494) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 47834326425623) (lf 1130500274633703462) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 999883785980035094) (lf 8523800663) (lf 8523800663))) (node (node (lf 118759605141652) (lf 98966515908636) (lf 118759605141652) (lf 118759605141652)) (node (lf 12416639157) (lf 123159932829786) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 7305541231908302716936) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 7969903251635556663322) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 14630469672) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 8412724223781565628506) (lf 15369674949) (lf 15369674949)) (node (lf 9003074085041039229124) (lf 7010591485112017682440) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440955) (lf 7231952430489609371686) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3383707) (lf 8781695118660283990078) (lf 1368199)) (node (lf 57728185999397) (lf 100067638165556) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679505) (lf 16844668950) (lf 1679505) (lf 1679505)) (node (lf 69826438291535) (lf 8781541968785162420236) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1450129) (lf 16644137080) (lf 1450129) (lf 1450129)) (node (lf 12148170915) (lf 119859250413626) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 138003205521450) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521933528) (lf 96760244813846) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 102814874558611) (lf 131951865233436) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107381) (lf 136354743648356) (lf 12685107381) (lf 12685107381)) (node (lf 105784551419033653416149022) (lf 909801896485765128) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 8191246169420499304480) (lf 3326231) (lf 3326231))) (node (node (lf 1008894837821505680) (lf 1080981565829988392) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14430036163) (lf 8855473108646722584676) (lf 14430036163) (lf 14430036163)) (node (lf 127008828350631) (lf 8560181037701221892104) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260743) (lf 7969885243834116915238) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3227993) (lf 7010591507102250238000) (lf 548899)) (node (lf 88255274378863047984037892) (lf 98967589650476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1908873) (lf 1130488177992351752) (lf 1908873) (lf 1908873)) (node (lf 66528037642281) (lf 7969660049559096819724) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 24740957921293) (lf 837764098019508268) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 9150548929844295155764) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 1130514567479771162) (lf 14295916691) (lf 14295916691)) (node (lf 16175194289) (lf 7969732111551181389844) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516339626131) (lf 1053967666459263076) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 1035930177333149754) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777877) (lf 1130514569895690302) (lf 1777877) (lf 1777877)) (node (lf 69826438225983) (lf 999917870841004054) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86322065875085) (lf 981879282806915112) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 963886876946251860) (lf 1597507) (lf 1597507)) (node (lf 15101321377) (lf 6493992579054663139336) (lf 15101321377) (lf 15101321377)) (node (lf 3309863) (lf 8191147092427720228900) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3424613) (lf 8560262124484747264048) (lf 1597603)) (node (lf 56627600613411) (lf 119858310889516) (lf 56627600613411) (lf 56627600613411)) (node (lf 129207314768067) (lf 1130488178260787212) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098570) (lf 7010483400919983849484) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385041) (lf 1026920779927552054) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 8855274924974350483510) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 1130531060557086752) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056403) (lf 8191237155624174780436) (lf 2056403) (lf 2056403))) (node (node (lf 10805747849) (lf 963856087935942684) (lf 10805747849) (lf 10805747849)) (node (lf 855785096552530086) (lf 128657088397396) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610245066955) (lf 1130534361910591562) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 7969741122048971030554) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615890572) (lf 963870381587218472) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042021381) (lf 8855446079352376918102) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442819) (lf 8781397851398063046664) (lf 15772442819) (lf 15772442819)) (node (lf 3391797) (lf 8560289139485441769508) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 7305793463174249873470) (lf 13221568645)) (node (lf 22542605918217) (lf 9150566939844758159404) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758931085) (lf 1130494775867523092) (lf 13758931085) (lf 13758931085)) (node (lf 8855504637150434525356) (lf 909804095509184524) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2214731785) (lf 14227767303) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 8634058111277509328950) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 1130511269750145062) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 747687700647411734) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (node (lf 136351858475188) (lf 131956025983066) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832804045) (lf 666607513118081032) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 6493992592248802672672) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 16107044904) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 1035947769519194202) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 8781478916191355863048) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244351) (lf 8191183122324250886182) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1188959098322862084) (lf 94560953106443) (lf 8781695121958818873412) (lf 1188959098322862084)) (node (lf 57727649128457) (lf 116560312827956) (lf 57727649128457) (lf 57727649128457)) (node (lf 1974497) (lf 138001863180310) (lf 1974497) (lf 1974497)) (node (lf 110621361578709332567638062) (lf 8781695091172493295628) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812127763) (lf 1035940073810214988) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 128655343566906) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248486510676) (lf 1130504673351368752) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1121530463204868280) (lf 891809487940616214) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 120409073901723) (lf 8043744272225569259548) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058205) (lf 131957099724906) (lf 12685058205) (lf 12685058205)) (node (lf 123710025195679) (lf 6051225685288554807304) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 8781695102167609573408) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 119855223881768) (lf 2886000675) (lf 2886000675)) (node (lf 1630405) (lf 1053967665586847844) (lf 1630405) (lf 1630405)) (node (lf 9076870068535266394310) (lf 8191327221019652587528) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195211) (lf 7969903258232626429990) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 8781478938181588418608) (lf 1204357)) (node (lf 99517413499013) (lf 810742499382820908) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829174317131) (lf 137997836435464) (lf 58829174317131) (lf 58829174317131)) (node (lf 132506789404901) (lf 693631310174011404) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 42334217805837) (lf 1026915282369413164) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 8634085131775761973300) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1130534358689366042) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 7010510426915794632724) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 1117019160754192486) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 116561923440716) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 1130534361105285182) (lf 16711950553) (lf 16711950553)) (node (lf 991345) (lf 1071984262045827094) (lf 991345) (lf 991345))) (node (node (lf 88521223348365) (lf 1053936877918584872) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 1026937271729553492) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764448) (lf 8191093033839028895752) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162411) (lf 8560118002699601379364) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3408231) (lf 7453340390867895566392) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 131952938975276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058123378647646346) (lf 137998104870924) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1126029664987136202) (lf 7010501415318493364236) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 647215) (lf 12482723851) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 117659958689846) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 1130500274499485732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1728691) (lf 7969903248337021779988) (lf 1728691) (lf 1728691))) (node (node (lf 14563844233) (lf 94568469331996) (lf 14563844233) (lf 14563844233)) (node (lf 1107989974287311014) (lf 119861129461846) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9224371956933029675210) (lf 1130534363252768862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 7010591495007622332442) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 12482723880) (lf 4228128799) (lf 4228128799)) (node (lf 11953940565911115702276) (lf 9150611998930776129622) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 57731139018789) (lf 999873890375516168) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 999890383049932838) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 8191246185913173721150) (lf 11074183301)) (node (lf 57727649128487) (lf 8855464070661142249516) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 1130512368053829652) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929871) (lf 7969786150348663422988) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805715085) (lf 15033171979) (lf 10805715085) (lf 10805715085)) (node (lf 16107577488) (lf 1008906380545622070) (lf 16107577488) (lf 16107577488)) (node (lf 1108007568621101266) (lf 1130531060959739942) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16577781975) (lf 972867685371379734) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707987) (lf 112160655638556) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414164371814629402) (lf 126458870415456) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 738665108095549448) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 8560036935707285307424) (lf 3178773) (lf 3178773))) (node (node (lf 1297054836638056464) (lf 963886874261880872) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1630279) (lf 8486529217773582450784) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 8191210127429340741640) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 7305766428382346068006) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122437) (lf 102263641554984) (lf 8560262136579375169606) (lf 1122437)) (node (lf 32438747504683) (lf 125356405981236) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 138003608223766) (lf 1728595) (lf 1728595)) (node (lf 131957436268774) (lf 1044916484389912596) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14161191059) (lf 981902375839809622) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 8043699252721969889338) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 1130522265537675312) (lf 14564384981) (lf 14564384981)) (node (lf 2056429) (lf 972878680487821334) (lf 2056429) (lf 2056429))) (node (node (lf 8043618172539944263818) (lf 981870489130188828) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823216705591) (lf 16107159664) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708973726) (lf 7010456377123196321800) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3522845) (lf 7305658340891777351716) (lf 3522845) (lf 3522845))) (node (node (lf 15235063971) (lf 123153758814248) (lf 15235063971) (lf 15235063971)) (node (lf 1777863) (lf 9150639029324633423974) (lf 1777863) (lf 1777863)) (node (lf 9076870068535266164902) (lf 666609712141336588) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342667) (lf 8560262118987189125158) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p35571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc15686fd14120e541978c7318e2099c6354a09806644e401b86fb0df207642208c7118d6319c63d8c7f052a18d42928a54939343f463749c580421c0c37f808d055a09fc8848247220227244e28c6f22ae02b4221808d006e1bec37c8441006644e464581c3004201bc05480cd030a07640e890fc9393008404686f9141228443318a0f01c6452a4e2c6fd050a272433389c4a2031be44cf89a50cce267287ecca519c6322c6788ced01b60af404380f7001711a4292800a84ff1bf41c7915304fe332c67a81f5063e320c03391431972446c8b7812d0ece1cac3948089011a45cc880804f008243f469251018df61be400c8397087e34dc1cd839d220234928b9c1f50112115c2288d251a6e013c1cd8018a2e317641f6516f81e203dc89c8c9ea2db1bf4197838ea26f09fc6658ce1226e095c12c8c2f082e350289bc6fd226e06e41c8513799c233d415f827f199607cc37e911d03aa320c64f80f7071e01a418f9136a2d71e54399c7330ed604b289ec2b900d21bf406087570e5e0e3c3c9831f047909fe8a9827f0dfa0a7c67a8d0501120adc88e81b903b207540e88d3f1906327c65c910d00ce036c06087570e5e1e4c8b58ce1227a44648b2c31f071d44f606d825d04b630bc6889165227945ae88e81b922a609fc67a8089053e341415b81d91a7e4434641806703a232e406d80c10eae1cbc3b481d5193e03dc06581fb22d309248b3c31f025944be897878ea2cb050c09e8cb9030e31928b1c1c3025945860ca9148a2bf00fc03a515d90d21e3a8a9d153019244728a9cc4d228632e406980850e061c0467a9153223a032c0ec81d51a7e320c64f81b3031203dc033910d22361be489e80c1057e3384124831f025a1d943b387270e561e043b981e102c605842b182871315454e88e8c4d04fe450c65c80332272327c0c48cf50e061bfc15981fb19c20afc034803701a6446c04286fb0df207642208d3f190634dc88680f70a4a454a8adc86b0ee5456638186ff0561455e37e80c7072109fe8a1827ea2ab21a43f4515382c603048a8c773113b21ac3aa400b82c61dcc3bb872b0e661d543fd80c1001610aa13fc89d19ea022465c911b223a031c06481d903aa34fc6418c9f221a444407b827f01a6035c6268c2f00a202b4221845108ae34dc69285250736058c21582818eee21543fd427f81ee019c04486fd0df61be489e80c104fe0a0458d816116161dc42b187270f02078289ec0f700ce44f28a7c089056e036c8a6c1df0182444c3c0514b88da02b28a4c6fd0df6451e047817ea22344440c4808d1899451606382d8a2871bf48a0c1d1072144fe07b80c1227b1d4c3aa87570e4e1cac39787810ee61da40f081630ac204ba89dc05b011a1c0c38080dd044e02a4019813d036244e60ea90f8a26f04b411e91358ed621543ca5133825a01d4898c765225f21a439e512b869e4422527c86b0ec1250e34d82dc913b447444e8943225525161a78228913b1bec44e911f0df21adc35680c703b207540e88d3f1906327c07b89451a6e432469784e509a2293a896c86f10b944ae37d86f90d6e1ab40ec81d51a7e320c64f85251a6e432469784e509a2294a894c4510879449e3b681f7047a449639b879692871c0c38086fb0df21adc35680c7019207640ea81d11a7e327c65c85690a4a444469b90c9087a13944a184510365448e86484e4a2431e5c06087370eb508a611480210461447e0dc911d8dfa0e4288dc1bd190544660fb823ca22f0b3c88ac0c10f56444e4348752928b327c65c9111221a021c38187010df614944a28163036606c43bb8059015a1ccc22187fb08560e6c22b8d24a22306140c3818918ca3134887c0590151443637d86f908ca1184885cd2f219234da884c6fd071d441e8818cca932f1bec35b86ad134a265c2b48563132a266428384dea20b01bc881c1fb049144061fb8d2ea1ff01bc0fd824aa1fb103461750fb804600dc11350f98dfa1bec87bc08f030543d637c86888f8f1b1c1e5855709751cee39d87c6a1c343843e550f38d8e140437950f18402080c36050ef8d86145431486eea1db05740c750eb90da1eda874c6c905d60c5a873d0bb007143961b9811d21c91f0643787c0a1cb1b0c1768355062d438e36384910a06156408f84bca1c321bc3da50df890612b286ec2e304760ca2430c8610d49202e433880aa1b7208c41887d0a1b3201c40ec86f1039435e36186250ddd435607582d8a1a71b0c31886ee86d31bf41b4477b8ef61ee643387b8a1a31b142e787090975433e24084aaa19b07f486150cb874e10e2864c091074e1102863c2d1218b1e3c43487aa86d71bf41b8836aa1871bf41b550c18fde42fe42a876aa17b0dbc1768314a17707f40ff86c0a17301c437786d90db60fd285bc6af0d76137a85ac1d30afd42ce36c86f4a16329041b88afa8def146c37b50af8d861bda856c0eb05bd138e0898219007110e6048843889bb138c35884dc8b37166c387458f8b1e1c3a855cc290a4a30aa854c3f709b9429604883a12149429e0e985970b0142962258438a147089410e8038a143156c1bc870ea13f156c387483590da20d284ec4250a59426e23c80cca133040c0be4b998d761ac412485fc972b2e545cc84eb176d2e5627684ef1729125e24a84970071198632f86610181425e2b084890a4d) (ReplayFast.packedGroup 6 0x119c8ea472b80d209fc15e808901821d5c39787930eaa1cac3d081f70dfa0a3431a91d50bc2459412251f18df61be467690c919d544f60fb913ca3df1bec37c843d2392110c01e80a2a3db01a488c82430bc233aa8f5c0d901aa30428f4c0d9238218d461451e78df21ad435689a52202267c2fc86250cba26828f2c29b052e32f28acc7030e02007c028805500a644e48ac8c39036632846298c8503160a6c1298930a3c71e148f0c8650e81475637d86f918524324613515f80d209748af49c98016477c8e886fb18da27240de81cb23aa328a8efc0891999474606d91d1194527260058c6d2396019c13f91d9057a1bf44e451dd8c6a336a8edc18503bd476637d86f908c6119c8ebccdb219233628ead0a719b9474e03380c1223604d28e8c0d9028630728e5c0f101ee472a8e7c30321c20d7a3e5c86f0f95473606c80d5225230428e5d1391911472637d86f90122432421e845118892ff62ed8bfca38f036c06c8c18a38b2de48e1c71916f5470606d80d9194a46fe0a18c1ea37b06f40e18c84a377132c5d651b9852a30ea3dbc7b7060546de66d85e11a4d46d6435874aa22b445416851b38b8644b6352912d106546c63888bd8a35f038c8d6c05b015146ae044806903ee464414687918f2246a643587a0a34f01a48c851a58376062406080a30ea621a43a451a381aa0a6c16851a1811a0144054519f8dfa1be458b865d16254676381870100a2014c0da473988c6119c69347378fe6030439c875c8e4f1e3c3cb87270e6e1cf43f88a0ea3371d5c060519981821d4c3ab87270e5e1cf43f68a0f941e01e28cbc0c107ce1d5c8cac8650fd9464e3cb882d0fe146460fb823ea253023437d86f92251463e37e86b90d5a0cf41c7518d99f6462e1ce918989a20fb28c3d161194d101637d86f908c6119c67e90c919f50a068648d2a8017002c13f86fd080a30fc8a08280a2ef019c8bb4a5581e203dc89c8c8a8503338c06a8085057a1bf46528391037207640ea8c6f19e20a04645440584fe002c8ac87030e021bf404482c3080a450c1c78391063e06e40ec81d50366461c14b918b08d2035414b8a5518d24624633518b996a326c8c4c189127d295603382c3011203043ab872f0ed204b452a80f71935295603386fb0df204b4099801301ee134452a8c952192325a8c3cc39186a312461b80db00ce45fe234917ea30b019c06c827301821d4c3ab87270e5e1cf43b4918380ea000c0965153a2a60302202c27f00161bf462091410809460637d90a6a2ff03dc8bb517d80ce04b28bdc0910199101616180890dfa329c1c880d3037207640ea8c711a023234140c18908d2444a005c06f001607ec140800b04fe1bf488e81b903b207540e8838f063e10128bcd11b018145de8bb80c0a2df21943b450fd8df22dfc5bb866716e5101687e87c903f6016c037824b22de0af420291790bd645d430f822b052645ec033917f196a34ac233917ca2ff11a403382bd0f9245f460c80d9222d45f606d9116a2f731a463f80db08d200228bcc6ff0d3a45d637c89d513b619744eb440583f6016c046806f0d6a1ab420b84050bed446e3b488650ead43f604681fb00b601bc125916f22ea17ac20b86b70d5a13943e486fd0df6446c03390fd1832305c6138c1f1856119c2688aed167e05748a750fd80ce0af406c8273191e43f407b91778e661d628bac6b50d5a17dc2029167a2ce308c13a8c2c880b1bfc35a86a907e210141fe8039029e173c089822ca2df1f2435a86ad194e32346718c711a020b0c03380f708d204b43b4872f0eae030406b8c21082e100c2fb516784e609dc687515789a22eb28a9c75b05a6452e39b87b2a27f323c1398c16a23731cc1398c14997f070c0e38c7e941f001c1f34009857a1bec37c82cf222e1eac004806700d61c9c6378c790f3e43241468a098c6a31ea3e4c0870112322a005c6fd00160e421e0c08d033e443a1a6c06706020d3409687c9016721a43b2400b80161c0c37f808d055a01bc13f87010d6e1ad406381b903b207540e88a0901120b0c65f80b30492092c1978a0f00a202b405481b1022200e41e083f108a20ec265fccbf18d6321c6508cc701b611a488989f3811a06140c380a900b23152059c27f011a2824161808903a207540ec81b9018e1c0c37f82ad0df61be40598ca7191a31c4680846919ee308402880ad08a233f431a852513e5444e033913e99ef019c02080d7113301d406091130e7902ce13f8a0903ea07440ea81d903721c0c37f82ad052a226404686fb0df202cc06d8a55225232c244cc2c3011233dc3d587270ea61e7c1468899148619ac06050fd98e634340338469018133de16182ce941307440ea81d903721bf46718c8b18de33c465282bd010e03dc033846901b6272606087570e5e1da48b3838e938b01bc140c32f0491002e38186ff011a0ab413f87010df61be40108033006e44e44e2911d018e06e40ec81d1015a02a422081b1088606144e48033227207c438186ff055a02241618a0900ce002c67b8c8d1a0233f407b84690a4a18d4217828102c51dde42a877699ef09a4133829514aa342c09e8c2894ab0b0c04486fb0df2118c31a8a55051a1e8439587550182036c64285251969002e65f8c871942331c66280f701b6002a507ca0f184209b467b4a0f84d2099c6114a098e06)) (q (ReplayFast.packedGroup 6 0x314454f831f13aa09e41388265191e321c644831100be07ec197822718ce324409c8293053e46f46428c3719161f2406b803d058201dc39e88690eca1e7c554c12d00260a3254aca9f063e27540838a951552050c6338c1700ce00fc8a18c91039245643b288690e7a2cdc64680eb05be0b6403b80d1186e0a7c34d8c8704e23272907c69b19392cde06c807695531cbc5548c8d0e061c0408381b1153e2cdc4a091ad190e038418f92111922319c16c806722b2322c3e482930ed60b040fa8855241d48465548c8d0e061c0408381b1152a2a7c59b8941235a321c070831f065e322463382d900d207cc8ac82930ed6322c3e48855057e483e3d2828c966f1be44b64aa98e061c0408381b10df225b43808107153e2a541a786a90df21adc55484bd166e2a0a554c1071282321406d8a9f152a0d3c18f89d50df20524633872f182e019c8ac826904ba1d946438c8910d2016c19781fb0f56324411382bb05260b4c54cc71b16f52a560838a9f13aa1c0c38086f9191e2a541a58a99155206c45bc896d0a322cde0848b36a35b0234070829f23592aa635c86ad154f450c19d4a998d521ab437c86f316f12a5608386b90e061aa418b86f9152a2a9c38c8aa8952b1bec37c8a9915521aa435686f30a1a147c54a857d0ad2326a39ac7a7003220b439a520d8df2075c3428c7f0e2e320a905d16f025d48263dd879d90b61e72902c01f00a2480e0db8180976b132c2c48bb4953f47a454f52019906473e34b8684a23f09a46434ac98e061c0406381cf240a0b6254fc6f90dfa2bdc37c8ac90df21bf417491ff2402081c1c78a9f0686447c8e78a82a23f2a7c37c8355223d2a7e64886f911ce1c0c35486fb0d721bf46838a9f24060c5a903c5890996157c26f859f1769481614f81b6a4031c0c35486b924020c6c37d86f90dfa0e3c4738c912407044c08e8180a40347fc4ea86a90d6a1bfc37c86fd153e0e3c5418d0719820d5c1098b6b0ba218ac38d8b76953f275435486ad0df20d0c1a48345154e1bcc28f871d153d47fe37c8b7a93ab1be44ea51fd8eb60302404c86d101147ee1728304a3f30b941af51f78882345a8f4c6f90dfa47a28fac6f9147947a68f28af6a3cf01a488c8c8aa3cb1be48f2837f16f5479637c8ac8a3af0b54345867ea39b0b9418151c19a2e118c68f513b808601e2895c1cf22c1447e38c8b78a203023c37d86fd2201443e04786fb0dfa00f401f8c4318ba440607d8197030128de174837f06bd0f0606f83c093471be434986848ec31d84435873e82370b2c51b827f0016046c4d291e71345431e6458635192d046e1658a370016046c12d827504e6337c20b8c1c82370b2c51b800b0236334c12e825f1846105c6874a378dfa28dc1c850ab9912096c6474c2da156305a4d1c719134528de08d86ad0df21adc0ec8689231e17cc2f484e50df6290c4c88a37146a15a460dcd0d04ea34f2517c2b7057233324c9c06700fa307a4c7c46508c2475a395c0fb2271046e165872b1392450c38187010df2315488e81d503b21a24342898f0362047c0a0811b0b3e28bc4c989a3132e26642778d38945f04f416589c90df21a245178c1b04d230b42f48c1c98371be434286892256306c65d8cdf0c3e08c260dc6f9223a1a24065832f0bd209240fd8cc8945f09ac13b8c1d183607ec449498fa18e031c064898f027a267c51791010312328c60c8cb50bd2265c13b8cb6a203322460b8c9b0bd2265c13b8c9c945f30f46088c490bd2265c13b8c4a933f031c064910e931f250423680ae928325044c78c33030e30da4c7c18d031231424a0cc53190a062c61c472b86861c0c38086a90d6e1cac8a1899f029204f425e912b18aa447406381d503624684863894101aa036c61c494186fa1bec37e894104a628bc52b8a2d220228724a0c9931282263c0848c58945f1bec37e82530e3228bc52c8a1f2203057439950c7929a1c644a54c558dfa0d4c1c7499f8e56450c37e8391238e1be4342899f04ba097c3498c2c933f07644a0899719e1250615c80690df21a2434285d90d16431c8c848938622089a43bccb1037a31ea399c2e5239d1cae88f872a8e5f46f463381bb18d11cae13f82b900d2290c8f9887704ba1cac0a18139182a307c609808903ee03cc096876b10aa1e94337828d239a47a2395c87704be097413f899f0e66307c397872a8e6721dc129825f133e47cc521827f057201a409e8893197a31ac62a808903ee03cc399866e912747cc4a08089010a224c61f834f2275250643b825f133e47cc13f82b900d225046378a55025a1dac42a87590182118c23391f0928301540a486a90e021adc09e84bd220221dc12f899f23e6290c13f82b900d21c0c37d86fd03ee0e3c1a7913b0462089c0db802f0066060433788550ed645646408c7d189e172c63b84a9186a06344a05159825a03dc0798c508cdf01a43ac8795018219bc122510190ee094c12f899f04ba47cc16580690e061c0437d86fd18d2329460c91591942022409e8c5301e60e3c096834f0eca44ec1138869187206dc01780330e9201140c080a1031632124cfd1c701b6105c65b4877948609fc15c823300d21bec35a86ad0df244044cf88770c02197433590c9222a47a48e080db028647928f9c6fd22c9479631a8cb0a3ab21a43cf51b9a3ca46e461f472f88c6) (ReplayFast.packedGroup 6 0x602211c6f90bd21a221c0c23518da31bc0ab8a950196032437d86f9220609241278c6b006e09c42208c8118f617a431a8c82846b055c54a81cf03ae07540dc80c900ca1bec35c86ad0df21bf41198341046a0e046348c7518fe035c162924322d6491456480c1186a1d4c3aa8757007a21a443588650e921ca43c98c6f03ee108c12281810bb2061434480a119060a1438b8ab8a41b4464637516b83aa0e0463a82c5039e31a406b82350d721ab4119834102ae2a540328c7104ba22cc9064381839e01cc1c0916b2313035c8e38ca6a2d70e0411a8157152a073c0eb81b900ca45ac12e8ca719c648d442a876b0f0e08e28b5c2350372462416289b8a267446465249b980ca460c4168797047a004c0029132870308d40eb81b900ca0e048c482c522d626e48c1882d0f2e4464678518380ca1d143b69182a2d70e048c482c5046a073c0dc806501ae034461c910118a63294079916b223126e61c09189058a08d40dc80650df226e442a87590f2a08f4121800f245526f6234910c93730e048c4823503aa1ae43568233068226e491e89bd039e1be438b9249a39e32e24dcc381046a075435c86ad04660d0437d89b8a31308d40ea86b90d5a08cc1a081cf03ae06e406480650df61bf48878cab1a36035c03a873d0e821d0c434886510aa1d943c2923d025a04cc56c80f10ace462245fc8bf1a39491e65b86951971490665890c9195d48f63c3876b0372032403286fb0dfa04b409980f10ac246260c0818503c10e0606382df039e095c1329237046a075435c86ad04660d040eb80650dfa2aac5679189070248f49208cc719921c5c34a8ccaa483075c6788cf30d3606e406386f905ba1a1414f8cf5187e11a438b808501820e1c3ac88550fb148de06380d701a2328465b9237187148f6162823502ae2a540e781d70372019437c923510aa1dac3c387d9070e08e465a8cb70e2e487c65c42398372032403286fb0dfa08e28c4c23502ae2a540e781d703aa06e406480650df61bf465580d719ce48d442a876b0f0e08e609681df01e248f211ac157152a073c0eb81d50372032403286fb0df208d419392411956346c12e8265047208ec06b8cf91a3a339c044869b0d0a347c23486350182345c3ab90c90882219468a83970fda462245fc0c7242508d60ab8a95039e075403286fd18d231d406b82c5046a48ec12e920d117e0dfc479520d83aa31d40eb8c7f248606e437e80c1222e1d4c43487ab18de0b54142868b241a2bf211acac9186a00f40eb8c7f2486075463a82c5039e31a406b81b900ca4914060875510d61ca43a988690e7a1d240ab8a95018e032437d86fd00ea08d42118181030a028414982d88847073c63480c90df61be401a80f101f6110400c8c4f18f6108c0c680a29593075c63f924303aa31d416281cf18d2035c0dc8065248a03043a988690e7a4404627803f00ea095c6358ac9235949160448c6ea4871bec37c846108ca31ec8648c78a483073c0ea8065064e443c65580d700ea1cf439f886910d61d4c3b2874b23de48fe15f8ce6a47b06140c051ef83aa073c65580d703ae346c0dc80650df61be48f78c5d01e604bc2688d152192345c0458461018147be0ea81cf1956035c0eb8d1b0372032403286fb0dfa440407d8c43030202140c280c108c211948f78d16a47733e41938c7095932b246355235857e07dc04486f90eb21e5406082450bb219a43449234a473033c0688c37246f0a7c4a15235a21a34fa919c0f7038602241ad832702c244fc918d16f0ee9227600c80c1113a1ca2917c75b05161e9e41687a6a45b1be40fb922d07060e1c1ad8717193a487c64f522d8df21f5c3ed8865105a1e4c3ad8245245703042ec84690d124432913d227193d48a62208cc4a44f0d6c67a5225888233f23f2c8650fc9488e3ae83eb0fe71f743f952218d2a0b7a90fc6950d0945461ad80c122a20582895c0d701a2328c8958c3ca43b338c1ad8cf8a4370f1485151e3a3c6077a4e2c1fb138948661ad8160a3ff019406891fea42f035c0688ca7194246b461c51ff814201dc8acd1e10e9944fe07b812ca1570d6c1454c938ac22f925bcc0eb16f1314637e81d507212de60e790f9004e2cde04780cc954f02241454a95a3fe1c6454a47b790da1eda0bfc08f0e061c0437d86fd05b2031c070817f21f203ec0db4a95953e1ae43568a95154e2cdc54f4a95953e05040398a95166f0d4c37c8b78952b1ae4356814b0e560cea3e6c86d0f99275603280d7037a077c096879fa2de1e120a0c79f191a2a5462889d5028204e409b913e82831e7c6468a9518a22a7c4ea86f9166e050460b813d027e323c6338275192632720a0c9d5153e2a54628879f166e323437c827304ee323c64e814118ce324e8ac8b46966f323418f84c318ce1cbc03381330eca21a439e90ab182e09cc134827704ba323c6438c9d19120d3c02f81fb045a2cdc2e58043192542ae64686b90d5a1adc09e813f21560cec270800b176b17cc87a479f952a314454f86b90d5a1e7c09e813f176a0cea903c6fb0b09326638086ad0df21adc903479f8f3e305a5dacc990e021ab437c86fd0d6e450c642839103b2319c64d84df0b3e2ed23cfc79f193a485607792128ea31e9c4168750a4271a6c16f5211990e46f6070829f05b1456664c84cd080232523cfc065152a))) (q (q (ReplayFast.packedGroup 6 0x19a41638cf50d2a33ca4c5c087000a30fc0c480a08cd31d6404381b901821e5437d86f90dfa09142ec868919ea19a43378bd9163605744c5438180ca06e489f876b10aa1e943ca8759010e035c06386f903ee0afc06082450bb20b643448293051a0a2c91a866906b6076468f423581ae06e40638065046a021c89f87650ed621a442a873d0eb21e543d2838104ba095c132923305b20b7c8de8293197a33240fb82bf0d2a0a3406082450cd2332a919c1b90df2338c0fb82bf0182091420285d924231a24682512ba37a331c65e81d9246633021c0c0d70372019437c89b900ea0afc120c2c7000a09042ec868919e908d606b80bb037208d44dc82bf191508d605d825d04ae4844646412b80ca01da05dc1d7046a02ec8958cdc8177032437d86f902560e0405d846108d2119488686890d0a46262f9910f9a4e1fa6236843c87030224042808b187e08e68948cec8177073c0ea81b900ca08e46738ca501ae0e0405d80c087031be416482bb19ea09468e78ce281770e040e78ca501ae02ec12842398fd202ec1c081d50372019411c8003221e04b4160917884731fa409580bb070207540dc80cb0192019437d86f90dfa08e40c08033006a03c4220812d0ed621543ac87ef01820b04161824b1a2e347c2ec85f3231634523f4c1cf00e6035c8e380d1249a329a11cc1cf00e61fa48c481d50fd249740c2812b01760e040ab8a95039e06e403280c10ea61d5c3ac823910d2219442a91ff0f021da43ec8297050a04cc6538cf903c2159c1c4525d85820adc67c47e983aa06e403286f90fd2493411c80c105820b0c8e78d1e847302ec1c081cf037201943a9875710d221943c08769025a03cc11c8c392202314a926c157152a073c37c80d7187244a492f8cb08fd306140e791ff052605fa095c0bb0702073c0eb81d50372019468d8cb519e2035c04482c102560304128c7530eae21a443287810ed208e2095c1d719e2022406486fb0df21bf49288d332192110469580350742119c0c08d231a7e061402191290d0a312434b91ff052e340205dc381046a073c0eb81d50372032c06480650df61be418f80bb19ba346c65a80d719e20224160924b198e01040fa924d19ee01d439e88690fd21c949288d33219211046958037072e094400c85d902560fa2928c6f908be118c6958d3f0be61a22926c0bb03ae0c7c11a8cdd2496331c6788157152a032c06486fb0df209c41248d3d006e108c2208d3f23df18d469940bb846a02ec895cccd046a49344c7838103aa33548958157152a06e403286f901120b0406087530eae21a4432873d0fda47bc66d863519c21a2434285d9231633642f38cdf00ea09dc34b8ccea49b00f401f8c3d2202315a922c065008601da8f7c235131e0e0406480650df61be4864844124a233624c7c6fb0df2263a05dc0c90df61be437e91ef017611842348465221a47c434486850be6349c22091c90d2e00d401e8cfb03020a5c0c291fea3df0e040e781d500ca49143f487ed0fde21a443288550e921cf43ab876b24ba01049268cab19ce47bc06b82c300ea347c13884231a39493692e8041248a1fb443287570fd221a439e81cf037201949308ca501ae01d4138924d19e6022c21180c124c70b2467a5261a48a1fb4432875702ae2a540e781b900ca01cc37c80890582030406b91c7194e493492fc6352491497692287ed10ca1d5c18f81cf03aa06e4032924b249e330465080890582035c060525b99ce0c8c67252598dfe1a2c34e85f319d633ec68a82c124af036416a52559a2e0c8c68552538192019437d86f9198a43242208cc324a30e5c26883e4a49f492c65e5245a48a49328b8c0cb01921bec37c8d172192110468a8037072e13448b88250a49b0c7c0e781d50372032c06480650df61be437e8249006600dc0c08441030a32c468b8ced01ae0224160914ca48b0c7c1c08157152a073c0ea81b90196019404592450c6a339c65282c9249632f467b8271049e33cc2ec85eb231633aa925c0cb2205491618f838101960194922924b249a17648c591070be6440c6615107863e032c883524d81961be4128868903f6332a925c08b0702073c0ea81b90df24934344808b00ca17648c585f31a2a32bc9258ceaa49b347c65c8cf524970b0467b524581960194124824f03f617648c5923d1a5e332c2f582711a8148f62f98423198609c46964ac984d209dc6644381846a055c54a81cf03ae07540dc806518da31a463a8c7f01ae490c6378089058203043a9875710d2219439e87ed15920c7c91e8c7b0c6a320c1c08a0ea47b032c06480650df61be4864844118f200dc1cb8251245717641f34ac983ae31fc92181d518ea08d46368c6f0582073c63480d70372019404480c10eb221543ec875710ca1fb43a988690e7a2b245078c830e2e0e1a8b5c5d90495283e03286f90d1217cc2ec8a0f18f12b260eb8c7f2486075463a823518da31bc16081cf18d2035c0dc8065011203043ac88550fb22b246388277070e320438b842319052b260eb8c7f2486075463a823518da31bc16081cf18d2035c0dc8065011203043ad882d10ae032c37c8ac918d607ec12585d9240219e606387170cf21a2c16f4ac9846a31b46378157152a031c06487030df61bfc37c86fd040e09c46408423190618d463d843d08820b6401a82b3014e) (ReplayFast.packedGroup 6 0x250e64186fb0d6a1ab437c86fd05222c4c3d0860110d643243aa8c7b08c6030245fc1e918da198412e8c7104ca32044368c830176319c0ec8c7518de0d6c37e878f0cba1a6c58a486d8df2487a3c7c6fb0d6a1ab437c8c830c0218d48648c7a8cc307a4636866f0176319c04381d918ea0b140e98c6901ae06e403286fb0df2198411f85d90d12320c2f08c79219231ec23180c10eaa21ac3d08c6f06b618d4148466f83ee31ba330c06503d2076463a80bb18ce31b40e98c6901ae19bc04382c50d721ab41a081b90df21e5c3c7882d10d21d6c3d5886d24760b548f4868b0cc21a14641486d83d2074c63480d70176319c0438c6d03b231d416281b900ca1e5c416875b01821e4c43287d70f461be463781f706b60e14148866b240119be16281b9241a1e4c43287d7070608d61ad8c6e83d31ae43568235128621b41be8327068207a4337898b064e0b141be80bb037201940ed88bf227e449c67848bf81ee0c9c16280650df222fc1ad90c5048617643448cf50e2e2b3a862c1b90f2e1e4c41688650eda1f5c09a83870ad2268a4e4c6fb0df2118c233924093170c9c0f491df0cdd22ce37c86890d0a176434590c5048519be16280bb03721be489191e70f1e1e4c43488650f561f5c1c38717193e1a14345898f24ae32320f4c327058a02ec0dc806504ba095c13281e9224632346438c9d247222cc9168c8a83d3099412b825d064e0b140dc80650df21bf404381e9194e48dc65281f706b62ae41c187d70fb2219442a87930cde09144c58cb883d30c9c0e991f3117e268c567815d0ac625540f48ac2917f1bec37e89c9155921b64a1910910da097413288be90db02ec8848c91046a250c907923f2466019491a886d1a3e45fc91d80d9226545fe37c86850d121bec35a86ad0d2a45fc2fe486d8176324490780650df61be41639247047e1e5c41687f110da345c2928b55249318d467352478df61be42f08d1522ff432468b8525139d44ce15c86f90d121a142ec868b047e431686282d4a21308d491f9233128602ec8a18c85226602ec64280870372031c032825d04ae09946538ca522fe442291fc1d303b232aa8bfc31f05be48dc15f917f248d22fe45f8cf890db032437d86f92192110468a839709a211941f6485f90da217c3525235a41e06e4032923f246a08f2899c943046a1be437e9143071e0c7c89982b9058e4924653513380ca06e489992358f2e20b43b6913ea467346c8a18cb4a3e7031c12e82651a02484c69e51df810e0c9c16281b9018e01940e9913f0ed621543ca87a5226609746538ca505b207dc1ad91cb85260a2a8c7c8650ed244fa891cc9b03a63212557c59d09bd27de26f83ff09c9272637e8ab90ac607ac5574943928633324d1c6fb0dfa2b045ad837f15dd250e11a8ca303a633748a18cd50176322437d86ad0df21bf435b835b15fa2bbc292856919b6448c5764235846a47cc4a1498f8df2473a4a1c9a3046a250c0ec8cdd131e477c05d8c8901ae06e403286f9227e1dac42a87590182333416191cf19c1268e11a81d9128633748e580d703720194667918f1392268c66f827700fa1cf43a0886910ca1d943c2812f13ee0792895c06500f927de37d85610ace27da4a1d1f303b2035c05d81b900ca497c54a8c8b246a21543c3923303bd1c960328257008201d211ac0d7017606e403287252256090411a8c9119f203dc89f89d50eca06140c4886918861cf403b91ad0082330211ac1b90e4a44ac12080d7058a26e4132823524be02ec0638c8d1286327211ad12b03721c9406b82c51372095c12081dd01761c0c380925f191a321c14f81b30469497e07b89d52467061411a512b8e4a02ec0dc80651912335489f876910ca1f5c66682c118af0d6c1c1472583ba02ec0ed86b90d5a0d0406b80650e4a322466a8087064648cc61e912b030a061c62b899f05263334160835b24be46b465d9261808207d414587a310ca1d0403b525f8176322466a8ccd06b60b041498c5719a6021c0dc80650e061bfc37e8ccf055a47a457e831124be09dc1ab8cdf24c233848ec865d22a5498637c86890c4a1a1292fc6fd137d49368f087aea25702ec64480d70372019489552338176322406b81b900ca0624895cbd906b633325ecc0f7010e19a40b04725864e2f6490780bb192203dc04381dd03b6035c0dc80c900ca1bec37c923300ee1cf443487250eca00640978397098611042be8d170b0e44aa919c0c7019200ec01e804318863324689512b8176324404380d70372019403b873d0e8221a443287250f0a00640f0839b2256344a907c1f719cd44ae06380c9030e062462e8c4300b2332622b80aa97b3035c0dc8185199207843c288650e822f62664c1dd01761bf418f838f064e324407b81db0372019437d85870afa130c097876510d21cf45ecc7030e02077405d81b3030a1bf418f838f064e32440ed855f01ae019403b807d00820974895923a8cd31bec3ba877310ca21ac3b48783025e0e060f084c30b0e15f211ac0d7017606e40638241046a323464582bf1372099490782de846b06e412080d700ca021c89f876b10aa1d643ca82352465090606b825d057226e211ac065037244fc3b588550f2a1d94434873d0e9208d406b86f9070219a44dc824100e9262e2ec86888cd3035c063806504ca0b6416f82931316)) (q (ReplayFast.packedGroup 6 0x1bec37c89451a561184887494581921bec37c846508be1fa4699411b8f660aec37c80090d0a07a421186890be6176408d80bb0f9206e406486fb196e32bc13b894308be1fa4658494380ca46623d9c00903d21be434485f30bb2046c05d87c90372019491f87b3194a32bc65a82b708ca31a406084d124451ece08d923f001207a437c86890be6176405d87c9037201940e88c75230a345468d84d108ca1cdc1f54009823602ec0f487c900ca1bec37c800b230a002491f8c911a3e339c68d8c7501ee250c332400983d2002c8c2811b01761f240dc80650df21bf44c98281018200243ab8c85194a21941ad8afd15ee1fb431a87b28503118c140400983a6046c0f4800b230a264c05d87c90372019406087530eb221a442a87ab0fb2002438b912319e20d6c1c1831f249625146634009817607a43e4800b230a06e403280c10eb221543ec8387063e0e143a988690e7a046c4c98009249e01041348074801302ec0f487c903720d6c54a82852496447c0044993817607a43e481b900ca32e467a922703a634fc88680c10ea61d6443488550f561f641c19107128b09a414a82ce8f670a0406480650df61be438b8667128a074c65890c908821ecc65749458192019437d86f91a6643242208d2b0f670e5c1f342818df61be44e4846908ce074c1404741a19234ca332c1b9226603043ab88650fda1bec37c8d1722e2432418f8d1509a2474a32fcce701761f2406480650df61be402081f500320a341cb863523ed046e08d81e90df21a1400587030f6625148c280bb0dfe1bf4332865f193e33d48c482ad03f607a405d9227193e06e4065806504920c7c1c18c83231e1f5a32fc0bb03d21f240dc80cb0192019437d86f90cbe445c13487410492493c8f4803703f618d4914474181761f240dc80650cbe03043ac88550fb21d4c43487810df61be418f8387070619740a08b5502ba077a332c0bb03d21f240dc80651922347c32f80c10e82445a32fc6f90cbe19945bd49458df21a14166894522ea347a4a2c2cd0dfa26fc16686f90d0a02ec8ba92268f6707a437c811b0d0a002c05d86fb0dfa1ecc5bf8b5715f22ddc1428c8b19ce057c0ae837f13aa31ba3d9c1e90df2046c342800b230a02ec0dc80650f921be437e915316fe2be45bb866b244e347a3a0c2690eae3304432924b18ea1da418f913e823702ec0f487c90372032c03287030dfe1a2c08d800b0d3a46143a08293055a0ac40fd9129049617ac8a987398e7234bc22f8d368e831a2c0ee80bb0f9206e4032874103b61ecc01e8945052e264c648818923fd264e37e918923ea454c521866b193d2516381870103ba02ec04981b3037201946458ce718de062407b8bd913aa0dfc4b9474180ca0104134874100e91ece0ee80bb0372031c03281db0f6631ac6608c87187627cc65e835b17b11ece0f480cb0d721ab40fd824b0492187c4a2833a85a31d4c060411b82360b4414b829303d2108c03987b304ee2b248b38c4b03f6492c02d834f044d1ece89582d1056e1a2c3a0c74110ca1ebc16a47ada252345a168c1e90846283c345807319e233cc0ec8277230a31bc16a924d1325046e37f81e908461be434485f3141e1a2c05d87c903720194381811b056244a41688cf119e633ac67681d904ee117c8c2911485a31bfc0f4870302360ac489486f90d1217cc507868b03ba02ec3e481b900ca0adc3d681d905a2325464b845f22a51eb60f486f90d1217cc21180bb0f9206e403291b11a5634cc22f911485a30adc37f81e908461c0c08d82b122521be434580bb0f9206e403286fb0dfa0b441ad915305a62bbc57b87af0f5a109c432886b1a6a1d043d082770516001403c411b83d2108c34580bb0dfa046c8c282d1132209dc64e918919e50b460f4842300ca347413b82d10f6601f44168744a3130d6c5134a0f83d2032437d86f9141e11a42308465221a46243444a0f8abe077405d81e9141e002c0ed4a0f8abe077405d8a0f03b5461692e82bb19cd283e0f4916d0d6e07a437c86890be61ab42af84e503ba108c8d886fd071e0c7c50782b718de33ac26889cc941f02ec0f487c90372019406087530eae21a4432873d0fda1da45079185227e323a8d8c1e9017601cc564916724960cbc0ed517f81b21a5c65345e79a06179c67d51338df61be423084651a2e432468a5127a24e0b1c1648cd4a24f33841628d1ea24344a46264281850234ca884c52519f9335e3f683e690db0ffc677478f810e335c61e80430312028a3adc71706b60e12330c635161507a60f4866118dd19be890823e8cc307a43308c7f248631b433780bb18ce021c0dc80650df20afc3c78c830d121a142ec886d047e1e5c416875b0182262e06c869718e121b612e826518e221b4640478f83d231b415f866118fe490c05d8c670df61be43c78c7b1287149445fc63523611e3e33780bb18ce021c0dc80c900ca1bec37c90c9088231e41cb83a10bc231dc02183e70fd61fb43f8886b10ca20b439487570f2e0064060823f01ea035c1308c4f18d204e4639466183d202ec35c86ad0df21bf40ec834118ea319c636866104ba09946388c8118de0d6c4368c830f1e08ec55c866715691e3e0f48c6d0cc209746388265190221b405d8c6703b231d4637835b0cde021c16281d318d2035c0dc80650dfa250c3c788bf162d) (q (ReplayFast.packedGroup 6 0x2405d81e90f9206e403286fd0416283c0ed89f304fe0b0c060875710ca1da4336916518fd19b633681e902b2082c05d81db13e609fc1618009141e1f240dc86fb0df2149488590c91962444c63d510b82b202ec3e481b9195e444c63c466d817607a43e4800902b2283c0dc80650416076c4f9827f058603043aa886b0f421bec37c818502ba442c3368d2aa21705740c280bb03d21f240048159141e06e4032820b03b627cc13f82c301821d5c43287ed0eaa21ac3d086fb0df2149488590c9196231ec0c3818918c2311c8d6899f052646c2885c525195e349c586c1892391283e37d86f9131e26f469592510e8119b665a90c9030e06246998c63189218d44cf8293051d199637d86f92215197e37d86f91a2a346c86485251a2d082e8f8852519e1056605d87c9037201944f98a0f02b2327c6459199058603020acc20b13e61bec37c86fd0cda056432f8b0b161a07646738d1f0cca45c631a8d16961b1bec33681590df21bf432f8b0b161e27cc1ef800901761ad435681db04fe199c32e8b0922e22c3232fc66d02b2082c0dc80650cbe477c0ec923f17b231d28efc66d141e27cc05d87c9037201940ed827f23be0304161920101ee31ba8efc65f0cda47d407b91f28cbf19b450789f302b6197c0ec920123bd19b610589f307be1bec35686f90d6e07740e881d30016339c68f866518ea13942688d170c6a14945d6415982b2082c50789f301761f240dc80652422487c060920f07be1bec35686f90d6e13940ed866d04fd487e05d87c9037201943a9875510d221ac39e877302c6484e0018076a42305641058a0f13e602ec3e481b900ca057c8fa80c12402483e0ec920d99ce0b0c68f5201817606e406480650df61be40ed827f058631bc67884d10a4a316c676876b088221541cb87ef07c947d610581b90df61d4c3ab886910ca1e043b491f503b248fc1c0cc750702316a8fac75710ca1da405d81b900ca1bf40ed91f322cb459489f51f3941e07a406580c90df61be463f8525187631ea332c0bb03d21f2450781b900ca082c4f98d1f19ce0b0c06080cb01921bec37c8c3a82b3082c4f983df017607a43e480650df61ab437c86b702ba05648f981dd03a2074c0058c7509ca339c68f84d105862eb431a8664a3e7197c0ec89f30cbe09fc1ef86fb0d5a1be435b84e523be19b61618c6f19e213445d6866d1761477e32f800903d245b40c2820b141e02ec3e481b900ca03043a9875710d2219439e876923be06246358c5b09a2343462491ad198e479e1368cf698d701946398c35235a31ac020826d00e9477e0dc8065001631a48e5c4d1025d197e0c2820b141e27cc00480bb0f9206e40328ce71a3e32ac16181870312030462e8c430eaa46b44cf886b19820a4c39487a10cbd46c605d87c905160a3c0fa8ccb198e18d49295199941e27cc0f480cb01921bec37c9167187730ec220518f888610f28bacca5030e3162681cc6f186a31ac4cf8cc983ea472a62dc065025d082e05d87c9141e06e403289f3190203043ac885510561d4c434878118b6459c8ba8cf519da340c652910f222a0e743aa886b0fee1ca43a988690fc21cf4507800901761f2406380c900ca06140c391ad18b232f402c8041199202ac674844308560eec03c815b041600628bac9f318b6459c05d87c9141e06e40328c8101821d5443587a106b6463c145829322e9463e4f981e907be002406380cb03e21ad4356824b242617da8bad145001145c634d85f6a2d71adc2af86ad07be139437d86fd161e2c1429284d118f5459e05d9123952a447e8638c9ea22f18d42184cc9818e032466451158372077a887cca50176322c0dc8c3f221b06240ef4d038372074c6378cf109a21c5c292857299030b049314c5b941e27cc05d81e90f9206e406580c900ca1bec37c8441190233d41648c5a9903283c05d81e90f9206e406580650582316e0608c3b8eae21943f68397006e0194564d16b07cd283e4f983df017606e4032846708ca1ce464f8cf504fe34fc8948d1f03a631341ad8cb9190606245ec49f3931e00223f4c4c3084703dc0974405888233b2005d23f1a36074465a400983d202ec0dc80650df20024646840519f207640058c711a021a245da80f70bb233ec23284d1025e43041f5440583d2002406486fb0df2108c2028d050d0a2ed467d845f0fd233f2211c1e90012338c05d8c8d06b61bec37c86fd084633ec8648cfd176a34144c9c6350e262c6a3d9c2c106b6005400b816708520a42211c0bb0f92002467182c103720194060875710ca1fb406486fb0df2108c68187b307ce0e5c1ce92248f671be42ec85db2421108e3ac88550fb21d5c43287690176002464681e919c60d6c0dc80cb0192019438186ff084634143d98ca71326340463880f7025a2f6418f8185030e062462d8c4124960ab44cf499399c60b041ad86fb0df21bf438b8b0f0712149418f8cfd0882251601b82488f670f7c35686fd0d6e074c63884e51a02046e26887171609002605d81e90f9206e406480650df61be400486890d0a108c2ec85f30d161ecc15d811b03a62514060875710ca1fb44c989c91a7a32048c584d11a6a0fb41cb8440939309dc4a1499381761f2415d81b900ca03043aa886b0ee632546958ceb18f234b41ad80f704ee059c88a8525052e472469349458192) (ReplayFast.packedGroup 6 0x46e890811b131744a4624411b8dfa046a4a2cd371a661c5c8b5415b8012034400581d3047207443d6835b112603dc21080b701761f241ce85251a7e312431a815b237a331a3d6cd1b188614943d64893871244a461a423999e230fc292823888431adc00581d30d5a0f7c27281d10012036437d86f90dfa1a144c584210d2e4874680873589a22c0a210c00901b21be4342800b03a60344147c69718823404894910882b31a5c671400b8012035c0f48073001632bc0ac916d07fe054a0acc00901ae034461c9129196232940ac8cb90c6a1bec37c86fd19560a3c1ad839b161632b421084571601002e00480d701a230e48948cb1194a056465c86350df61ab437c86b707be0e74147837d03b2002c63484e50a4a455a147c00901ae034461c9129196207a46528159197218d406c8ca7016e02ec3e480cb0e061c0435c86ad19560d6c63480f702b6485c65081b103f60a7c02d910311260cea0adc065008207d439a829082b3002406b86f922fe1a12004c1e901761bec37c8159001232548648bb522cd00260ac8009017607a43e481b900ca056c14781d103a60e0450780c10eaa21ac3b987a10fee264c5da86f90df6264c86489450cd231ac07b816706b6346c45fc8bf1a2d19a664186691a3d264e63c8ceb1a2a19a607b857186b6059a147c15b02b202ec0f487c90372019437d86f90dfa15c40ec838113e6264c14790c9133e29543b9886b0eaa03045ec91c106b62c3c58586690cd632e252ac16302ca03dc1ad8c74933f07a40ac81d9070202ec3e481b900ca442c4cf80c0932727cc2b881d902b6056405d81e90f9206e403286fb0df21bf40c28a5513262c348648bd9238203dc1ad8b0f1616059c3358775197219944328189083e1cb43b48c4d227e2bfc8b99106961b32bc58687389327061452a89f303d205642b881d90702056c00480bb0f9206e406380650df61be406087530eaa21a4435873d0ee61e843fb899318be432463580f702ce0d6c68b8d09222d31ae63a8c7b0f66445a62fcd1506b6317a52ac9f303d205642b881d90702442c887457182b6056405d81e90f9206e403286fd13e615c41c0827f058631bc52a8c6b02c61dd4432876922c931ae0f4857113e605641c0827f05863294637800922da33940dc80650dfa06140c48c3f235a32f4020826d00ea1cf4434876522c915c64f981e900120564507815b01761f240dc80650df61be4060875510d61dcc3fb857122da09fc6358163002a03dc63c8c6f2192445c63d4c6b8df21bec66190c90012444405d87c903720194060875510d61fdc3a988690e7a056c6358cb1222a445a635c6f90df643240c280bb0f9206e403280c10eaa21ac3fb875310d21cf40ad8009031231ac88a91171a16311c8d691e7198944560328d09800e01da661c18502b2002405d87c9037232bc63c8d09031231148d691e7198544460c280bb0f9206e46528c6f19ca062461f91ad23ce32f22b8c75510d61fdc3d087730f9206e437d86f9222205940b180150ae20d6c68a8d1f2192445c68b45718eb221544158ce719d632946788cf50e2e15c42c4886ca22306e406380c90df61be40c289451326444468a8cab2192061c0c48d1718ba310c31a8059085e110c05551118df61be437e835b18be2c3c58590c919931c5c8f749939972347c888835b0526059c009828a928b1bec6738cf10ebb33d41c2c71716b5057e3ae80c082b7056400480bb03d21f240dc80cb0192019437d86f902b607440e9865f0702082c50780c10eb221543ec89f302be4324140835b0cda34cc38b83848cdb0d6c37c86fd13250e2663f852518f50a0669f85250cc9057e105835b0df61be46978d2b0a4a1c5c693838908820c7c4a2415b82b207a40dc86fb0df219b40ec815b0702057c504828f21922ed48e0835b17b219a41404bd99906118c63d466980ca2f62147c1d902b202ec3e481b900ca32bc63c828f01ee19a2504cceb176a442a1c0c38105820b0c68a8bb51a3d0e066738ceb176a32020afc15b0cda07640ac80bb03d21f240dc80650df61be4060875510d61dcc3d0828f21922ed44cf815f02c2004c07b82911412320a0afc66d02b6267c3ab88650ed21d4c434878103b206e437d815f06b60e04655499f8ea621a43c0911519490a3e63c8ceb1a2a03dc90c415b999227cc0ad8281850232e20adc159221602fc0ae8185001202ec3e480c700ca061c0c4815b08c647246308c47235a267c662829324c1056e0c480bf02b6057437c86fd0cca44446268427083a0a4c14f8b01051e332c8b987a310ca1cb2885d1f108c633d2664c66d03b2442c664919999024832664c66d03b2442c0ae818502b2002405d87c90372031c06480650df61be406087530eaa1d5c434886b10ca1e043b987a10fee1da48878c5f2192332465c923f19621ecc31a842d051e110c04f8293015e30e2664c15b02ba061400480bb0f9206e437d81870312332462d84c30afa340e2c381e49993313c61a91ad1a05317e0c28caf030e062462f8c45235a267c6648cc2a21f02ec0f487c903720194060875710ca1da43a988690f02056400480cb19d63294637910f235a44fc65e831f19ee09c412785eb19e5442e0c28159001202ec0f487c903721be43448bb5195e31e46758d1503120b0462291ad247a33dc661466d82b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb405d80090df62ec4336858509860f941f583990bb634842058d3497632c341ad8bb1080a34da650c6850d121a542fe4bb1961a0b0404381c500ca03043ab88650fda1d5443587a10ee602ec3d98bb0961b02ec5868c5f81221bec37c8c478012160461bc46b08792c3605d8159161a30dc61dc467221530de58682c9038a02ec043800900ca1bec060875710ca1da43f48c6e9763002403286fb176130d600480650df631b43f4c7e90b092ec62c284c307c92eb607780cc960f0b2404381c500121bec6668b0718dd2c761f684c30b092c3605d815919e92c1e2c280f7064e2c0e26191d282b3071404380650df22c1c5da868519d62c0c33487ed10ca1d5c06082bb02b12c1e0e2898f10fe33346718c6f04ba2c1619389b8960733ac4f9c45f19d921fe15d82c5199d19a637d80090b0a130c0328ced073a0f92105c0f7064e474a05dc0bb041619a4581887f1317262c04381c513e5262e068898a93e734fc16186f90df64324695846701220194060875310d21d244f98d01225210846244b03841633c252ac5db1625283e66e8d3f0d6a1ab437c86fd1a5618044a2c5e1162519a61058d330cd221fe68d878f80124472334c0bb0416094669f866d19e1082e12886690415108614b84208cd301bc37c86fb0122002421e846f88de0332210d18f11a5082e128800904160a3c4a2420b841602ec334827f05861be437d8251219202444de81c7010e002403280c10ea61d5c43488650e92283c2109129214a10f4220844300560e5c066887f01da17843c78ca28843345466c842119f5283e4f98250851f024437d86f9051d19a605d86ad0df21bec12890c90d6a180410581c7010e002437e835b141e1c5c58b8b1b0cb619a458e4a0f941e03448904a0f99c207dc16086f90df602444de806501821d4c3aa886910d61cf43d0828b13e634143ad82970742313422a843e93e71be437d809100120a3e077828f0881082e00486fd04160e44673427f84fe347a4a2d12911251d6e0328ce11a0a349412e913a8417094404880bb137a071c04380650df61be44a2875b00de082c6408c3b0181251606882388eb702ec3ad8cf491a700f4052475b8e2e02ec4de8087038e0df4893806501821d4c43487490d5a1be437d825121921ad430080910dfa082c66685e1162e057411c803d231e028a128c0bb0a4a34dc4de81c7010e00240328ced058607a468b875b01821d6442a87d904a11d6e06b9143196107a667686fd06b61c5c46a88d3019a03bc0f4442184ba44f2128c0090dfa094416181c70eb502ee00480bb0237024437d86f9088200ac08d86848177108469980bb010e1be434286970d26340469e8cf1197e0adc13b80d90df21a242ec8065112e34ac5da8cdd03ee46443378793084e21943d18290912f036422f89c8912703640688c4090ff019466b44218a4a002437c86fd08421a1412886698df61be433444218a4a02ec00486fb0df21a1434486930bb21084202866981221104015811a880b002437c86850d2e1a4c37e8cfd03d234d413b840510fe0332202ccfd0e061bfc37e8404884314940e3808723e208e40ac8cf308ca034415d89c8880b023462382b1052e225a0f4ccfd19da1c0c37f86fd01c6311c158815b852e462208dc6fb0df2024408d843c817702ec00486fd02b607a205dc0090df61be434280bb012210f42208475051f00ac06640bb8176149400486fd04a30e4468b40bb8a4a1bec37c835b01760094015840483d30e4468d415b86b633c208dc475019902ee1ad820b06b6149400480bb01da45ec67640bb88ca149404380650df61be46768ca50472024421e80d7007a110c8d282bb04a1002e34286890d2617f2004c6f90176002406c80d10016323461b9129239e459a005c00901a203640f486fb0df21bf400581d103a6046c8e4815b05020a3c2108d1b1a6634fc1ad866088430a3c0ad800901a2046c8e4800b03a21bec37c86fd08422c2c58786690e2e45c2334c15b0dfa1bec2108b0f03d2002406c811b0502002c64186691606132c2b38d3b0b3a2c1a334c1b9017607a43e4815b00160744147800901b2046c14086690eea21943b4886d990603dc032865f898604ba210c28f03d2002406c811b0502056c06891c90016074c0e886fb0d5a1be435b835b18ea347c68b86350842137c8dd8d188843002c0e8811b051e0d6c1ff8d14851f07a400480d902360a040ad800b03a6074437d8ce719d631bc6788cf50e2e0a3c5d884cb10d90a3e0f4800901b2046c1408cf50016074467381d319e21c5c63780f702b602e40dc8065098615cc905882885031be43428bb50d2e33ea0adc00901a2046c8e4800b03a6074406c86ad0dfa1adc32f820b11260d6c0ad8281051e34cc38b842109be34c42658b048843046c00480d123920a3c1ff8d26851f046c00581d300120364068815b0502082c0e8866d0cbd056e37c828f0d09046e00581d303a2002406886fb0d5a1be437e86b707be1394210815b0f5a264c1ad8b0b16062c3c4cf86350e2e251408d8c7e933f34fc2688c8293271adc35683df09ca1bec37c8d1b18ea347c62184d1225245c45d647ad8d6e1ab41ef84e50df6339c6378cf119ea134438b8bb082b7108435b800b03a61ab41ef84e503a2002406880d90472224c3d6835b02362514292815b1a01) (ReplayFast.packedGroup 6 0x18041c080bb010e1bec37c86fd16162c3c462816702ca2c2400980f5030a199c1458c650eb60a4c14b8061189a2b6607180a88ccb339c66680bb0bce1ab435a83df0c02243c0438065224e03043ab88650f2619ac12e83df0df61bf467a91ed0bc22c241bf8bd68bcf243c3358381010e0194005866524ba03043a988690e7a179c504cd1519aa0974484c3f72276344a2f3c08700ca03043aa886b0f421dcc335838101761bec37e835b118a059c0b28013030a0a2c1498297052a242403280c10ea621a43d586f904ba179c8eb466599ce243c33582bb0cc9243e0e281bb1a5a2412484cc3d235e32ea335c78f070233e40e2866b19c51cbe1ad8327155919ae043806507024974060875510d61dcc3a988690e7a02ec90e910a8ccb021c03280c10ea621a43d586f9199a097468485d923ad15c667c875d1a090e0605d80090df61be4165866500de0e042b88a0905021cbc13f80ef019a243c33589088e5f02ec00486688ae30f7c147898f0e710e061c0872f22864604482438180121bf41c885710cca01bc16580bb010e00240328281070203043ab88650ed2240c56c86690f65240e13f80ef051e240a334c6fb0dfa19a23d9c6fb19ea1ecc673475d8df61bf41ad8717161d15c63c780bb010e0024032898f233203043aa886b0fee30dc2b88665131e01bc05d80090df61bf4334875c986f339c13f828f15ae345a3aec0bb0df61d7256cc06f0176002437d86fd0cc21614211866986b623145d64423898601942118c6e8cc31bec37c86fd1a5633c469f90c906b6198469945718eae21943f6875510d61fdc3b980bb010e002403286fb13161614261828f07ca19a400a8570931702ec0438d3f19e2262c56b8d328f3f1e7c0f24ad7873a445a334c75710ca1fb43344905838a071c68d407d80ca1cf403e466580121bf41c886648e830afc88c46658cca03bc05d80090df61be44c7827f0e82345403890c91207345c066886d8df61be492489088e8309fc66a86fb0d6a1ab41ef85e10c02240c48280cc8ccb02ec00486fb0d721ab437c81c50cca1d042c0898f0b0e30d4864834117b221b48ec832715b219ac56b486d8df621b48538765197221a48874c358df600242c086f90e7224360488c368e831bec37c898f137a34fc23384630e821072332c1c5010e0194332898f224e03043ab88650ed230d433281c5010e0194004898f224e03043a988690f021bec2c085870b0a130c10590a703ca31a2332c0bb00121bec4c7866519ba338438b80ef121a332648780cc8ccb263c89380bb0df61be437e911d07be4324332913d06b62c2c6648b0ea27b33c403880bb00121bec3d9c717121e2eb2332c1c5010e0194060875510d61fdc3d0877301761bec37e8cf50cca03bc1ad81f70f6610ac46281650516110c04f8185052602bc626511d81761bec35a86ad0dfa180420e911d0bc22c245eb835b22431c5c678511d81761bec37e8d3f19ea446e1ad8715161d44563f5911190d61fda21ec0910879442e90981669a13019403cc0c10ea621a439e8079000a19ba517c2d70199107637d86fd1a5634bc38b8b0f06b633aa05dc0090dfa02ec20e8a2f01ae0e446964a2f80121bf41c89111145e342420e86fb0df2345467c90c9176a46148e0910aa22328bc37d80bb001216040399181222245b42c98152a2230b2c6848a2f05020024147841d23824442887c78103c928be3c78a2f0cb2342420e86fb0df2345488790c9238128be20e827f0f1e02ec20e86fb001216142c0898f1a12161c26180870df2335468a8cf91a5a432451781bb1a2e31d4673910b084e03dc0fb8c5b0eca1dac43488550f021e940f0815d052144461c0910aa21f449c885c0bb0df600242c284c3083a021c0328c7501ee070c884c0c1223604ba883c0c10ea61d5c43488650e7a1fb403b800707c934b637d8d1e80170f7c0054d1fa14e32aa005c6b50d5a1be40054d0987be02ec0048cd68e5f055c3974cfb81de311a66bc6fb0b02161435686b70b26138261cc6fb0df22c660488440961b2c3458d866316312c3637e919f1629107605d80090df6107406b80d901a22c0461c808d161a429c6578cc380e22eb265fc327194318d455a4b0d8176107406b80d11872023406c8b0111960d6c0678009188e44a45864c4780de033261cc6fb214e30e2586c3df0df61ad435686f90dfa1fa430090a7196232e4651863512892c0637d90a7194d232e37d90a719491fa635a86ad0df2328220ec41d01221bec37c8c47017510760e280bb0012019437d85850b02130c2c3841d18f603dc097876510d21e0485381e51961107605d8b0d0fd21bec004858106b61be437e841d084e2c0446588cd08e603325d8c35b07be117c20287388fd32c3416081c50176021c00480650df603043ab88650ed22ec433687e918f52ec65d88b0d0582021c0e2806501821d5c43287690ea621a43d5837d017621b465f86f9176a1a143448cc319f617a4696827724b121b637d800910da1612661c2cb050132fe37d80bb001216042c284c3161a0b0404381c500ca03043ab88650ed20d6c37c8c3503ee082c6418cbf0bce11dc33f45e780ca1764337825d04ca179a105c1c5010e082a65fc37d00121ae435686fd131e34bc0388bad0682320c19388b097632c341608087038a0194060875710ca)) (q (ReplayFast.packedGroup 6 0x457c39e88690eca1d4c15c808b01e20194060812f08c2130c2c28d1a80170a3c00486fb0df2002c86484050236056437c86fb2192024405d80090dfa110403b8c9488831be437d809100121bf403b80bb0012019437d8c8d18ce1f2464f80d908ce03043ab88650fda30e41cb83e5098613442c28c9a80ef060c01a8440801702ec54a800b0cca002c33586fb0dfa023c004818301f60a3c3ad8c810cbe019403980771a4e3184676803f0112225c06089bd09aa34ca44bc065112d01de005866b0df61bf40478009030603ec147875b19020194039808b00ee030439c846108c634fc26ac585214e13540a6407781762a54032875310d21cf445f863500ee316245fc75310d21cf40328c6500ef00fc03b48938392319a32fc00b051e02ec54a866b0eb6199433586fb0dfa023c004818301f632041ef873900ca224c32f8ced18c2022401f80c1112f1d4c434873d00ed197e37d86fd011e00240c180f1190202ec54a80650116179c060875710ca1da432f8584912719ac37d86fd011e00240c180f107be1ce405d8a9500ca224c04580c10eae21943b485e7112e18d44cf812e912f01948e58cf08bcf179c641489380ca33b463d8d330112134488447ad99fa338c31a8d04801702ec00486fb0dfa002c449806f176a325404791490306033407d87ac91270a3c449808f0012452437d86fd0306009c07d8009019a1eb638187010f59224e43f80bb191a322406c825d18ce21b60e48b048017002438187010df61bf4005808f2292060c01380fb019a1eb607680e3036d056600486fb0d5a1adc0e481bf02b231a42c285810b2a13823adc00901ae03648c3889280170a3c05d86fb0df2323464b82bb0116002c34485d90bd2327444b81bf02b2429c6424405a4ba4614671428f931e002414787030e021bec37e8404851f02ec54a8009193e0a3c86344758d5a1ad41ef860119e215c423a466b8176448a332c1c9190631ec2f3c63518dd15c667a85e1199911d667a8ccd18de1c5c1938ae288430b146664405811e45240c1802701f6033407080eb036d0e068aa873c82b307240e68c7e81771e3c0ac80d901ae02ec1c0840508422c042b88d00884302ec1c0847500121084037890288eb002405d81590842101406786fb0dfa0d6c4628c468843101405d815901a20e0406b86fb0df2179c6968c4304fe346c89488be883b335413f86fb0d6a1ab437c86011a2a17845ea440582b203646718009017605641c080d71196339c202806f0f6633c2202c159199a035c465838119ea002405d80cf0df6101420e807119e21c5c66444058df61ad435683df0bc218048908bd68703056406c80cf0176002437d86fd131e338c4498cf9011a0d6c46180cc8503456c3f541598f1e02ec37d86fd02b20a041ad8aee8503108414089bd0df61be48e08d1b219230d2140c15908420024140806f176a046c1c08d1508be345a1c0c6f90d0a002408d80bb0df61bf41ad84051616231420f80cd08ea2bfa140c281084202f400480650df60e042f3913319aa346c68a825d0b0a130c63a80f718b61d94434873d12110e0614081590842002437d86f908be11941c08d1b1a2e24342c043818842119422f838101760d6c3328c5f1761199638186fb0dfe1bf4699912905623124330c29714510a06210838100121984140811b08be33f2330c38119f2179e05d842f8d721ab4211c341134505662108159187633d20acc42119ce108c8f8841b08c20564678442388ca27cc62f8cf088431e3c33583810176021c03286fb0df2243c8c280c10eaa21ac3b987a10fee179c21184210cc209fc68a90c91a2e21b431a9117085e005400b844302c60a340c28293052e310c07180ae8cc3461448780870df61bf41ad88c502ce059400980f501ee06141458293052e0a548e48c6b0cc1108621185e7121e021c032866b07024614060875510d61fdc3a988690e9202ec37d86f90cca09fc56b8d17012244a42108c428ccb108c2f3890f010e01943358381230a03043ab88650fda1d5443587f70f421dcc05d80090df61be437e835b16162c3c462816702ca005400980f5030a0a2c1498297052a19843ae8667163a262a330cc65189a332c02f8ad88847179c487808700ca19ac1c0918501821d5c43287690176002437d86ff19ea339c3328ceb08461614330871708021a74679868d17b5199667385e7121e19ac1c09185017600244d180870df60c7c3d68c6f0b0a03dc58145e7921e021c032866b0702179c8c280c10eaa21ac3d087730df219943ad8689176a17642f48d15139234723adc06f0176021c00486fb0df21bf41ad88c502ce004c145829702361a2406684050bb217a40718c4b176a225c62246658df21a245da85d90bd233ac4e48cf28bcf243c33580bb010e019437d86f90bce449c06087530eaa21a4435873d0ee61e843fb86650eb6282468a827f2192345c88b839b07ee344a504c0bb224e243c04386fb0df21bf41ad8b0b02ce004c1458297239228248ee8ce09413243c04380bb06b6059c001806504ba01d23adc665121e021c03285e7224e03043a988690e7a19ac50486650bce02ec37d8cf5160e0e143304665921e021c03285e7224e03043ab88650f261d5443587a10ee61d4c434873d0cd60f7c332875b06b6335413f825d0bc246423adc6ad0d6a) (q (ReplayFast.packedGroup 6 0x21c68d84610012309467c80db00d20ae4060875710ca1e4c67384210d26347412f91910bbe100c68a442199ce00246128cf9057201a437c867f0bb2464412f84171a39002e37d8421214e002a147caf916fe0dfc565400b8842002c00486b90d5a0a3c6148d371a661c5c0a1833900ee2b3a147c4210016002435c86ad0ae20a3c6158cdd02860ce46868321085d08d600482348ae3002461785711a7d108635c86ad0dfa108466d834118f60c9c555835b19d9108604a800b0d721ab41a0887f0df21bf433586011946329465c8c69064e1082300c9a3038a021c06d91e9084e179c03380c10eb221543ec875b0c6a1804666475b838a338467a832718ad19ae37c86fd0f5a487457b46618df61be437e8aef15ee149432fc6351a7d1806193842f8e262b3a214c71d12e50f0600486f90dfa30bc60f863506b62bda005c6f900161a1434480950d721ad435683c103a60d04214842f0cbd10a60e985d910fe338c6668cf118de189c03480f7064e33cc862825f04850f0637c86850d12025435c86b50d5a0d041e0835b085210be31384030bf910a600486fd183a30541938aaa87831be4342869310fe338c6668ca518de33cc03480db064e097c459428f8a4a10ba005c0090d721ab437e800b185233b41ad828f02860ce403b8aaa851f33b41ad800918521bec0f1858104171ad435686f90806105c23b866a83c71bec37e8aef15fa1c0469985690ac62bb457885070b3d002e04a86fb03c6429c3ad875d0c020a3c214835b01da1bec853887f038a1494005886b0faa1bec85381c50415002e04387730f420f04005428f8df6429c004828f185518061ad809510fe071404387030df61bfc37c86fd05621984300829701aa28a444a8a2b0a4a109c66e80c103ee48ba330c0090df61bf4616866118211d7637d90a7001230842b88d008eb71bec8538cf10a4a107411cc009237d078e04a887f038a021c37d86f90dfa078c6668ccf19460d6c06d88bd15ee2bbc2138525018233743a9858110d2161c88741e3812a01a411c86fb0b02078c1ad842f0df21bf43ad41e38df616042c3887f0df21bf46718ca501b610bc0f1875b95ee10942358ae883c7071404386b90d5a05740f1878710aa1d64060842706824792397c759018108e6034809510fe071404386f90dfa056c11c835b0e5e10bc2928cb501b62bdc21380c10eb221543ec820b8416315a397c6b90d5a340429284228473024c35c86ad0472108a0adc7030e021bfc37e82b103661cbc1ad875b0eba14940ad8c488ebb1bec37e8aee8eb71bec37e8ca7188234040c4852512b51cbe37d8c3f194a33c40c4852512c919ae2fe867e87830a4c8d083c1030a318c07a81608c0331242b8c5250853050c20ec6b90d5a0ce44d14095812a02ee4c784d4812b02ec0048c250806025205dc095001202ec2018c2881771ae43568341131e025420180ba846b30b4615875d183d025604a87e9046a345c13f924918ea1ae4356834119aa1fa413f8d150bc2002461286b50c021c0c38086f90dfa10745898ae10a4a05741928d1b130e341c0e9813d036108d635687e90d6a180435c823519b634dc8db8570846b1fa435686b9068219ac35686b50c021be437e80bb0852105c11a8cd9199a337c1ad863514a919ae35686b50c02002437e8c2f19c2320c6978417064e35042ef9227156515c61a08c7b064e2b1a11ac327046a1e3a214c6f90dfa15c4210c35b194102ee0048c1f06b61cba04ac095121e224c64840958f9200244c784d50cd6108404a80ba8517002405dc4031849025635c86ad068202ec37d86f90dfa0d6c04a8cdb18f634dc03481f701ee0c9c55c8ab50e2e199c69982450b0a1e5c261882d0eda04d204ac6b90d5a0d0405d835b0e5e039c04a875b064e19b4641420b8a4a0e241938cdc812b0d6c37d86f90dfa22bc4588aad156a109c29285e70c6a10a407b8ce11a7e07dc2c284c3041604d43b5876910aa219439887a50eea0064145816100760254149818501523132210c66b131e135435c86ad0682002435a86f90d6e18042108c251a2e335468a827f18ea178431a841d15c214941928d1b1a0e0524270920688431ab44c786b50c0219ac26a86b906821bf41ad842119b631ec69b91b7064e2aca210c66b131e135466b84208f1f1be437e832718f2320c2f389448eb719b4670472f80121be437e8c1d182a32fc61744218842197a335c98f0d721ab41a08009183e339c6668c6f064e100c2b8ccf50d6a1ab467586010ae21c4c571466598da0c84639465f8d721ab41a080090df61bf460e8c15184a30b4397442186b61be437e84210c6a2c6c38b8a0e88431ab435a86011a5e34fc29284170841135688f8140888318d458644218df61bf41ad875d161233842ef8d40851f149400486fb0dfa446c61240bb81760b0415f8cd481771084673407799b60c84685400b8516004c0fb816719b6149466e40098f1e02ec00486fb0df21bf40058c91011e060c01a91f70176002c63a8c910df61bf40478009030603c40138033051e1d6c54a808b00ee335467384050c6a09fc0ac811b039606f468f8d1a8237019408d80c082b3117c5da8d14823701943ab88650ed245a203bc00b18ea01dc0e581bd1a5a346a03bc28f001633e405d8c7519221bec37e808f0012060c07d8c5d0eb6) (ReplayFast.packedGroup 6 0x1be469d8d290e2e13445e3428b85160d34652863519710d3635486ff0d6a173c1a686351996350469d8d250b12132c2df8bb2869b1aa438086b7097a33d462c8cef19d21c5c2c484a917350ce635487010d6e12f437c8c830bce313c63e8c7f18ee1c5c2548ba48517197c6784251863e01dc037800b001230a460c8c15183e022c0df80670582263c61784630c6a03bc11c8c2b0e2e05fc16f82930d1619dc428885910ca1f743b487a9155108e604781d7175905660ac89a2828305043324077801601dc68b81570d721ab41a08a9f19ce18d44c7827e8217042c4d1423181e60d3203bc00b0d721ab41a0898f046201da04ac0fb007101de04a80e702ae2a7c35a86ad05be1a6c23684030bf201da0adc053047101de0ad8d3700ee46dc5634239811e1c0c38086fb0dfa481211ac47519d508c604a814901ce055c54f86fb0d6a1ab435b8417080617e427082df08da11dc2be815b19b634dc63d91b71a4e34cc19384d115a9056e4d185e7084a056c55d41e3811e1c0c38086fb0dfa08b41188033053e480a0adc327199a18d4670410b884a042c0a08aba82b3109455d414186460c9c669410b98da31cc1908aba8177019c0348c6c812b055c54f8057801230a4025c98f185e18d460f400b8016012c64b84d5176a325422f839d00ae02546468c9100de1ae43568141191e319c19d8323049226d40fd8267190d02563e48c91190a06fc5da8c9500d6322c1608c8d01b603043ab88650fda01bc04a81fb159102566468c8b0e061bfc64382ad052a264487a826b0bd2327202bc0bb0097012c0058057012a1ae4356810b1a0e0cec67c8ce700de1c0c37f824903f633041569181052a099c4cb8d1a8217012c2108056812b002461280e500de1c0c35486b90d5a02546608145028604dc68c86f31a0e0c5419d8c5d049e0c0416f86271a3a09bc37489ae8097042c1ad804b00ae002c35c86ad0dfa056c0a1833b02b208d433681e318f508d637e8d1119060c8c555415980de1ae435686fd0676268c12785e923020e240ac81e3a4aa2aaa0acc6fd0a4a05646808c1b1365056e085835b00ae002c0ad80090df630bc853823482b700245da8c270df61ab437e86b7230230546168c2b09ca1cd2085c0570012307c38186a90d721ab411c8ce518de0cec0a2813724b61bcc18b8acd136a0d2c537404b838a015c00587c900de1ae4356898f2332012c08590d50526050c19d824903e242ac3d188650ed2056c3368c7b24aa019c89f415b838a34446418067064644fa085c009185219b4617404b80ae002c00487030d521bec35c86ad0dfa307c04a8cbd18de050c09b806701ee496c89f8ce5062a0cec62c876500960c044348a6d14e21d7c0ae810a812b050c04a41598a4a0e241918d0c812b01bc35c86ad0676440a02bc00b0f92025402b8d1719ce056413f863504fe33e40048c250d6a1ab437f86f9082e100c34e8d1d0bee34543468bfc82b333e465580db0376101437c8bb502b23454035839d01821d5c43287ed24561a2202bc0950016002437f86f90dfa015c6148ced06b62bf457b81e302b634dc32e866715f22bd4313869c82b71be45da82510d09015e1458403001602541458339070a0d6c02b815b011a0a2c1ad805701d21c0c35486fb0d6a1ab437f86b7081a0ec420b84150b9e107421182ad015a11ac217442380de1ae435b81fb045a0f0401c84e3020910761ad866082b7056c38186ff05620d6c35486b50d5a1be437e840d04a2105c2fb85cf0782110438186ff05621bf468291b923110f060fd822a870b101467a840319c632941c28cf101b6118c0e287c90df61ab435b8ceb00d603043a988690f02340c2b843858df614941c243398016025414586f9176a1a14128833880af1c0437d86ff0df21bf40298051233a015c4a0845d12b62574212895884a31bec35686b704a10ce6074806f02b602340ed80cc8517002437d86f90dfa307c1ad83c115ee2bbc342842508da2ba204ac00b00de002435486b50d5a1bfc37c898f012a309468b8ce704fe18d4201820b1a2a1a6c2fb8d1d0496176c0fd840d1982174468985bf17d902564c7800b00de002435486b50d5a1bfc37e8095185233b469b835b0806082c693869b0bee34d412585db03f6103466285d11a4216fc5884095931e025437d86ad0d6e0f04201820b04a3105423b842e8417039c16f41e987e6138204ac7c90df61be448280951a2e339c6558d1b08c214944c7827f233218d4483828b1a2a2b5c3fb886b0eaa03040698992812b0254699898f1a6e076c0f440958016263c128806f0a4a076c334806f0f65002e37d8095214e02540058c9b1912324435c86ad0d6e050419c8c8f083a0c8456785690ac62afc5578ac2828300240a18c16812b002c64b8095192221fc6468c8509aa324464481410d721ab410584270845082e04586010d16082a300c0db037e01a4060875910aa1f643a988690f560b548a98c8b04be32740a086fd050a0e0c57c823b0c4e2bd2105c6f90d09002e0058d17041618040ee8d2c8c03346c2108d070d721ab419c852519aa1bec560832518e9108600481431849082e00580951a2e0024612820b082e09fc67c86b50d5a1bfc34e85f91a3a1a3487e420b99aa002461284210df61ab435b820b080615c620a842f89c215f2210ccab0376)))) (q (q (ReplayFast.packedGroup 6 0x457a19cc45b0b3506be328870e835b06bc38681ac8603142436d86ee85170aec06d82ce846b07140348327227d078e2cb90b4830701c41fa414184ba05020bfc5810b0612642a2415ba306056641687da828303644dc410b858a01a40e28c5702164462096c3251371042e3c988650fad012e0058c5100161bf4025838e8183002460a8c23064a307205dc7dd0ffd012e35686b9067a012c37e800b0722031c06491430e061c0405d82df0182014409e81b108da02aa060c00b22861c0c38086f9036604f44a0896c8177012c00586fd0722076400486fb0df230b45aa405790d21dc2025c6fd00160e448a1804b03b2015c31a898f226d015e38187010df6322c6528cf10a4a052409e859f19de06c48ba858912f9012e004804a8017002438186a90d721ab437f86fd0016055c02b80bb06762a7c0608c2919fa342c63d925500da2aac0858ced050a288415882ad220201440fd8317049a26d411682750c4634d2085c6b90d5a02ec19d8057018231ec67e8d0b025a336a060c00b011e002437d86fd0216073c0c180270182309407280cc8183002c05d810b039e1ae4356833b01821bec37e808f0306009c18040c18016055c35c86ad01760cec54f8057021603040e791610e021bfc0a0823502b1042e00580570176056c202810a82b705fc35c86ad0676023c37d86fd18ea32ac6838cf900ce06f40968cd50672339c87c818103ae061420e914e825b0c9412d89b48217002c02b80bb02fe0a2c0ad806d02ae1ae4356833b153e1c0c04787010df61bfc37e89a3084e042c0ac833921f2060406381d7049207ec15680ad036e04fc0f18323025a32a219cc06d060300cc124428b801602ec14587010dfe08d6206845c82ff00246128c21057605fa05dc0570016002405d814318523094060c08b039e45240c9818522c2002437d8c21182a47ac6088c130576019c0e48045046a02843a5886b0eaa030423090a7185508d60048297183d02ee02b800b001202ec202833918ea309468b8cab19f2019c0de813d0116036c62e80f30292346418081d71a36107411a4301801600241808c248673015c00580090e021ab435b8339185233f46588c7b027a036c0a48d31069a075c699859f09be0e121a6cd3118f631840798067196221dc8a4818503be1e144328769025e130c26592071a650ce602b80bb080a002c0bf813d0292078c03381c90672075c20e812d18a632cc65a80f309960d32096c6ad0d6e137c380859f039205fc1c480db025910762309250825b019c045808f0df61bf40968181030a45321c4ccff1a020e162658589168104b6033808b00de00cc078824904960c7c2ec812d0ed621543ac87ef0182036c201918d1a010d36097876b10aa1fbc2068403195a32bc1cd83e48673002c02b840502fe002c180c7030e0245240db80dd04ff023c62341e38116015c202800b04fe078c22f8bd9176a31e213fc6f900d6239463c8bb50bcd05fe04580091842471c60a8c1900ce07240bf8c1301e609fc0eb8c2b08c203043a9875710d221943c0876903ca04b4097831f0ac2268a13fc009182a019c04586fb229206140ef87850f0e219442a87690eb204bc06084c308c21614615417f8012307c61087030dfe440407d8c11056243e414b81d714861c5461540bb801202ec63a8c25027a05240bf4235899644220bfc6a90e021adc25e8d1918ba33540048c250d6a1ab420684170806344c68e8d150bfa138425485df099a2e4a05dc6b90d5a0d0400487010d521adc05d8c2919b631ec09e832718c2052425e8d31157a12a42068d208177002c02b80bb10fe022c35c86ad0682268c0ab8a9f084e05fc0a481e30d6a1be420b84030bfa09fc0eb86890f5a08d431a8ce11a820c9c12f89b484ff1aa4381817f027a1ae40a486ad1346055c54f8427082e1bbc1ab831b0dfe1ad40ad840d0b9e02ec43f808b03c6072404787010df61bf48a4818304fe06dc01980c10456029c0ac832723a2333a13fc0bb011e1bec37e91490306061407881c90ea61d5c43488650f021da40968327199e328c8e881de83c731a463881bf01b603043a988690f0207940ef8c7d0b12061463f81d7229105fe4d18157153e109c045887f0176023c00486fb0dfa307461091c7182a306419381c901821d4c3ab886910ca1e043b48077182603ec8ed818080ef03cc096405780162de403b806f0016055c00487030d521ae435686ff00ae31d46128d1719ce039c0f18d07067605fc16f8a9f2206092412782b30c4e18d466083150066440468e827f21f2053c62e826f176a075c28583011a2a346c26889a883c70024612806f19ce32ac63a81491a32263c11c827f1a3618d464c405780ee01bc00581570e061ae435686ff03c60cec0bf8a9f22060acc02b828ba202094620a814e83c701dc037800b02ae1ad435681e3153e093c02b8403131e105c2fb41e380ee01bc005808f063e0944073813d03c621dc6768c7b18c20b0403380f3025a1dac42a8853131e08e420184171a6e34cc39c8d271a6a311c2ed867883c701dc12880e70016056c03782df069e04f40a486a90d6a1ab437f86b7131e103411c8403082e11dc2e784df0bee078c19c828b069a34fc6958d3d198e34e469185db099a16fc5de434d8d6a1ab42fb86f9069a32642658caf196e32e42ed8bc2869b) (ReplayFast.packedGroup 6 0x1d84086445b88b602b4327847c96f30e6c37a873e96ab019c8844b1d83860584918812e9637018c01c4b1383ea0a645534b11856e07d414a828c961f119c2ed83e6961b06f48bc813296171b741a8865e961303840564b0786aa0c5a581cfd506463baa580c5a30b8512b624084e909592bfe2d191b295ef147c2aa859e95c7154438749218aa212ea48ec6dd0c561992488c9210e361c7448e847712212b8624984ba95b314445564ad78c861c3a56ac0e301592b2633486af0ba12ad63c4830295670d5432f4aaf8c56173a556c54b092612f2554c2ed2185202640488350b821a7c2554a9f84420c6a54ac62d0b9d29c61e78a6d892212fa52ac491097928ae1ea85d4945343848fd4a0f8dc60cea31cc5ab0c7128262a789c893e71b8c28184de939305cc2a049bd879e43424d9c5af007126a62d785ad0071268e1b8870e933f047c25e4997821206421b0c2e506c1264e28a90d2931f120c296400f80d21fc48ca91252336003c11f498b803e089a4c3c54d0a89257602e80aa839b07340e1895c839b073476581cb1e9107360e481c5039a3b3a434c0ed10d125760e381c51e0d256e1ce895987ce0e0403a494583a61d2607680cc80ef011403380d3128a01dc0598748928b0634050494185760e0a487c2bb23fa05641c1490d8aaa06da484c04307ce241e1c0812a920b014405549038d2e1a0a472c65508b9234e2d886848f0702843c181e08fcf036412e82bf03ee1f9a465c0fb039e064c0bd48558c8a2152462c1bd01e6133409784f70eae1dba461c4cb02690e262dc83888b7716ec36043ab8ab21c3a1d4c3ab07521b02157c0890582454211ec327046a44d411e42a5854a0aba45fc81f0a4d22f607782d88fa7111c3b987bc8e4b00f43e941f383e61c94897823c91670bac18a48b1825622be8ac80a2912f00f409548958b56173a449c3910726219e1b9886682170c84085487f81de0b7243bc6990e1d21be34b82de90d70b0c8cd48698b2e07ba433c2f3218521960ec80cc90c71a1c34288618b6218fa42ec4ff09221f1a42dc39907c919ee0ec8bac8ceb19d438d867a90b307840518783a36a1e0a42bc2b90bba1a3433a48558b5618fa429c5b10bf92146321863e909f423423490889097015c0b14847825e211685f801888b306a438741ab81c606ac22c80aa90831b0c38748398b7e085a41bc4a9021920c68668226905f04bc9188162905b0e7c0c1482b863e474a411c1f722ba475411e8291063e205a3f3c297007a1f9a157c45b01590aae157870b0555206e0ef88198f0a4784095481786b20e32406d1e12255200e07180a88fff038c22b80ac8fef42fc3fac74302550e960d281a70e1d0e8e1d283a30d811fb603a91310ddd1fa63e087b48fcf0a343d191e100e90cfe892874522550cde19b86b3067d1f8e8c983e6823701bc08d467988d219e23efc1c7222519be034866e8e4f01ac39347dd837a33da271c12109c51f6e04490aa85ab0aec16a47d981162b5a3eac46123151f4e04291fe8f7f1b0c85c4077837a01da3d9c1bd18b509060de82408f5b021446947ab857e46aa004c00918591bde36186f680eb019403a407b80ca01ea0b0c08702c108f6034823c814b0214052428d81120a320b1c08702c5059e043816687d301ac1f443e780d60f9a050c085014110b6045842c87cb01ac1f243ed80d60fb21f5c06b07d505960438164848b01a4122423f80d208fa121c069048504d60338134825f019c097413180ce04c2099c067026510ae045842a81470214051429181120a42218c08b08610c0636183008f53219c43047a190ce20da394c8650e511e5e43288168f1b21943c6476390ca1d8a168c86905a11e4e434884e8f1f21a43fa478b8fbe1f4a3c4c7df0f7d1dfe3ef877e8f0f20c4411477d906220323b9c83110051dc6418877c8ed7216c425476990b621023b2c85b10711cb6437872c83f321bc0fc475d90de211a3adc7dd10891d663ee882e8eaf1f7440d47558fba1f9a3a9c82d10ad1d2e42a882a8e83215440c473990aa1e1a37ac86b0de91cd643587e28e6321ac3c546a590c61a92396c85d0d4907e63c481f880331cc400c47298e5a006237ac7290031101606b806508091bce1ad81c505820e0a378c0690e811bbe07b867f80ce458a1fac1bb07e919de36c90ee8cdb1b6c879466b8d8642ca058c08d016102b604680ac8ba31b142e843198d920c6218dc6c90635092603782488877024421d443f812210fa31dc6f90c750936037824c849701bc125424f80de093a1b3c6fd06cd19a636186ee897b1b1c25e45418df6150231fc6f90c7d150e37d85428a8b1bec2a2453f8df614fa055c08d015502a604680a8815f023405745cf8d8a173a2ebc6c50bad174e36285d28bab1b142ea44c18d8e130225fc6c7097d12ee36384ba8c7b1be431e46418df2190231cc6f90c710c5e3648316863b1b2418e43158d920c52332c6c30de1198636186f48cbf1b0c379436d8dfa0db21b2c6fd06c91806047909882fb023c0be417b811e05ea0c0c08f0301151e37d85468097106c02545e78db2435a2b8c6c9217913560048c2a88eb002461444418012309a217c0091845109e0048c208847002460e44218012305220ec009182d10168f1807487eb021c07a818702c10e262db8038870b191c387434d81b2)) (q (ReplayFast.packedGroup 6 0x38c22d4af783da2bda2cac1d30b292c7607b8b1c8fb70b043ed42d581b60b523ecc45f0fb11f5603587d493931544635493984023502434c1d7127120ae0eb8d268eeb01143ba47c98db631ca3d6c605160111d60ec83928847038c61144218a9e272220ec1d310d10a9607182a4809703443d640098dfa1be401380cb21f21f240368421083a03dc038844100561bec58c847508be012c03784230572002426a85850986070c0059143238e20ac1ca4e1f85da387a31cc6450c7114e60eb8538990b0dd464241ab80b206aa745c5e10e4d3a1638587091d0705cc2a08e818d7e430a73cc71b11e5316e1098c5a9c6f13fc25d4e358d6219a2717c50b09b9387e1b78364989b18246264dcb8066007c1164907a20e000400889069a830cb41264d3f8d7a17f269ec5ab0c8a17425ebcbd70c7534ee1cc83e892b3038c057428b852a0a2a393c9590e4d34e60ec85809a6f017c0944d35a0a2415431a900a9a3f0ed45ec4c45988a3d1a616cd1f185a3c9a688c5510979337637085a90bed14e60818538920b03744824951892615024a3c5b5007124ee66e825d1a2124e629d858092670d543324931926224cc49d8213128d24ce106820f12a124c64988939042a24ca699c2d90c9e0b7a681c55506f2340a698c03f1a5f036403a4d2d83f60932695d23102cd32ce2f08cb290b3011442c4d298cfa17ea693c53b02f934962c985829a4706f406d8b549a43089c2ea4d1f831a061c7184d1d88a202aa68dc6b10d7e0d0268cc1cb1a2f1344097486d84ba0ae4436401b853a006a68ac1c919f1344e2c9814c9a23095c7c9401b803600a418782268eeb063406980a28ec71b8c1a0410d821a1d8c3ba4859831a216247ec44501451ade038806f0dbe17f2004c55f019601c4036802b004e1adc35686fb084230e487c84e509a2002447e4d0d864e0902685c56f0eb21dba684c80f0f120c2a589c2bf1625341e15f91a683e7095c0f94d05888a10aa681c64f0e1d109e1c68dd8809701b402584269a0306f40f2404b80de01b40158c39009611d213ec7bb0f3a09f267fc5a90ba133f635d86af09c1331e6638db499f30b1458245ffa1d60c2a2fdc5ff0d5e17ea67bc53f02f933d6261858299e70e742154c1d83863072678c64d0c8610ea4acc017000a2562677c50d0b0533161b98cc499db192c2e74ceb808604ac674c3bb19cf1cd439f4ce58b461702671c6530e1d32ee36e8351197533861a9865e99bf133476b49098732242266ecf7f04d23f1266dc25304ae371a55acab51601336617182130b462c0436a912c91a717f446985fe99af0d541164ccf8dba197a666cffd099a3bb2665cccb20023fc42ed90029997332c84185dd2109332e2ef85e12129237638e88dc99931b743324cc784a6372a662c54f02e606c2660c25f1b2d32fe062886e997b097412b8f8c997701bc175833c997316a42fe4cb784ba40624a0c1bf12811c9e393823e996b0dc41b34cb3858e08fa658c559097532be2f590fe88ab1154656c3a108711de607a818b02c514e629c90f68ea343c4124416186b60a5c3bc81610006004c3a847798ef21ddc3d3874f0fb600140504cab86e6427a654c52502cd1d4615b8750826b070c07b8134994f0ebc3604ca58a76432a651c1c9026932863b58820993f01bc125802f0199327624886e30d81326e0c184188f8f14543e34c7b8b5231ea64cc447192f1dcc41d4c9586f2195405382b099230f141e98038991f144c5564c8d80ba02c2430c09110c1322e2d285c3156b2ad441e4c898a4242ba643c6d90c521992642c08d1907194c11082b29903146432f4c7fa016399414b901c98fb024435786d9189d31ee31185ce98f31b643324c77805e092263ac5210cbd31ce0648091011e1ac42c1854698e3141461b4c6f8a3e197a636c64b0e1d313e31f86410c861a1a61acc4b186a0d6c6274c6b8a1e12ea634c5c318cf1d943dd4c6585c60c12627c08d011e313c61a4c6385320a5472e4c3f819202440478c3f0b06150a630ce3f052e3e3a455c8ab041a085444248ab90f6083c4554c5f8b4a170a625cc4b18be06240c58e8a98bf312c0468e09030e38d262ec4250c6d316e30985c298b310942934c538122023c2a58c5298af1e244074c5389261512627cc4f064e39e4763818d1c3d3146309888c989f02340478f211d0206347154c4d841e2c02625c08d011e38b4791818d1d05256e22f895a9893030c16e4c35811a023c617cc2f18693116758818b1cd130be6178e8d031638da621c37f11e930d661a8f2498833d1c7b281891cd130fe048808f0932151261ec03d025645643d64c3b8e3223d261bc6db0cbd30d6742818d1c5d30be0c381891c1d30b60c58e3898571b6c286865e98534914613d13122f9309602e80ac98472b541bc80aa9843160c60fc0c708f916562ca8582983b03dc5aa4c1b82420c72075c0eb183307440664c178d360b6a60ac1d30199304e6098dcb04c23f2a609c27504b609cc6da4c1197b62ff65c0871b16f92f6e38f871916fd272624c89c897b316942e34907920e0f925ebc6410c8e10e25eac7570e8d2f0e03884dc977b3c4478985dd1dd11d4614b80a10ea22a9a5dac1c301ee058241bc04d106d2ec686490cb0c8e18ea5d2d0a51c292e6e25484f28ec312a43b0812a972703cc07b8e008ec3) (q (ReplayFast.packedGroup 6 0x290652e820d13fd187e32585a90c3e173a51ec6df0d81288e5118bd88057438411984930a961504868843b006e00ac0118513012926ce28b84bc933b0bcc1b648018c9620024c8c215042626424b6c19d056525361a2830290931bf465548058c6242ba400cd21163108ce236823288e711cc0544233846610f2351c471087908ce11982e089630d0c644444989a23862170c4771e9108ce119841b1d0a0b844b6864d0e122a0c25886a308922c9a351c64b17ee1c7423b8be08963193c51e42e1883643cc17084b1100a1a8a3d0c63119111a8e119864b100112c611984b10e3a193423b8b208963193459642e184663a1487982e109621c7438c864f1482111c51c44b1949208ca223c51f0bcd0b86325864f083626cc52282e112921e844a642e1876a193c20d810914921c641708c99076a16943278d1f0b82084c30184471092442c4ce44478f72202c25884af09ce1a8c857834306090b8622382e09493193c52149a584262692522c64d0c9e292438e8477148926ce325864f14c21c7423b8a5a8f43442c42487a120051cb617186d50e590f662eb85d107b226ca512c2e30605288e633830a92c31af4861491d8dc20cf2426c353123910a621489668d571bf41b981730d5520ee37184de846711b4119475d8c4a199238ac3530cc911261da809f089108ce3e9823312c220ec889823314ee1d743e9883b0dfa43647a48a33163e2cd42a4843b013e0854420803700460eb4058822f0a8239141b187151c7d1d76119883b0eba29dc3e98b83175229345cf809f042a21324ccc52121a521368818f49087600dc01183ad016208bc8628e451c822e5c264851b1c851d7637390d884671f4c119896d1076444c41d87d30466253c3ae893e900b08541da8c991a3d1d7620d895f12e625a42d28215076a347c21d8833006e008c1d0875d045e3ea438886368fa7153c1b98e82846720ec889883b04662a0c08481850836470c3e98a3d013e2d845b58549076a11223e9c83b171228c45c68b910a92288a29ac3ad194d08ce41d9113046514ce11d8e5285c329ac8858a62846743cc08491031076106c88b87d313321c74402870d0a9214cc29a836921860df417086b30d7a0bcc512809f109a2f8c56d86d115a20c143dd87b50ed61f04885832917be08cc31285fc95a30d144fc4a258e3a2e2c5c38ad115a6169436887b50e5a120484f8b84900b20ec87989990fa6106c88b8109030a20145918a23842a442441d86fd1656210421d803700460eb4094822f0a823a641b187151d2926663e9841b21e62cb4402c09f109a200623b8f8e8fa7106c41d90f3021228c4400870d0a9214d486182e105e61f4c38e8a5b1446201418287bb0eca347c4cbc213133120161a289988fa7298451283b50fa60d144d24801907643cc20d9117146204240c2880114760ed440247d38fa60c12402d10910761bf452088410876008c1d683a10252150475b83630e2a3ab2400c83b14851126084844910022014405877f095e265c23f81570a81445e38c9117165a027c5b8884d842a0ed442651178e32290a889c43b1a4300dc0118d20a217169c3338636a1e711dc78946ab8a821aac38750039262347a5c4cb890e3a2e425c7c78906112b4e569871d15a22e3c5224ad394922b4c5c7c21505c60c225c3cb870e3a2e3a690c3af07423482776c62d0ba12abe02d80aa90770dc437e90f31dda20ec420853506d2430c35e82f905e60e4c063843b00460e8405582b3155e08b241dd0d921e64714776883a8fd30ca43f48c649077434465e910b0d8a20ec08489d9a00625c241dd11316562dbc1da883b04262762889c719165a2dc41da91171077347c41d883d0f121df48898308a22f084c4ed51138d4612ba64bc0e30155213668f8c9708911dce1a289d8888f21343b98446a21715244d15109894205e42a0508d8c4a4232867c3b5219d441e36f85f6a2070e9c21d4eed8a9e05cc77650f386e21bf42a690f2a12f2d6c84b8b4c91e71c7447951018aae112c25d849509262c624d1c6fd134504660488497097612f41d081190071025604884bb097a0e8404a4bab8ace2eaa87ec3a121eb146425d50f38e1e1b0c87050ef96b61c645ac50e188e2434286cce8d16792df65be87210e3e2d8a5becb7d0e462d92868d0d121af1c8438c8b66a1a32e0438e8b64a19b008c11650c78aa62102862c5050db6136a85ec4af21731df441d50b596320ebc1d085cea1670f3463d50ab8c4216a4846509f8db6142426d509981de0b7a846c6d90bed421601c82fb131f127436044ab8906263c86c84aaa0071c644b946a78d4e1c3a7c7cb710e3a2d727bfcafd0e3a2bc27b2cb3d0e362ce27a4cb330e3a2cf2791cf230e3a1c6c5b14f2396fe1c8c5b34f21969a1c745a04f139a8229f25bdca7d0e462a1254cca9916ed2d865bd8b609ddb150435586fb13452dee38e8b7a9daf0f64767c2230ba93b1e542871b15113ac60e780cc961b019c586440f829e103c0a54d099a1212c2746c7191675350638e8a889a4f073c0f74a9789de13a454b4cbd950e1c645444ca980121c3a631c6051569058615d81608f07034c3c142af838a0aba42cc0d310b104b6130812c98c3318c6304c9d81ae078211ec2c50479050615c814098e7098465e4c6b838e32a2611c6c71939230e0e588c288b7) (ReplayFast.packedGroup 6 0x456c39f514f83b20e428a6c6e10bf92f462d7821b0ba12ebe0b8811103692b465688baf17a13ade3718eb69bf33ed46fc82571ffd452608f81ed0a26167c0d685390979450e0e88b34a0173e7c73282992015326637e83731931323e08f8c8ea27f08448e6513d8cfa18ea4c7c6df131d3bb63258eeca273024489c513b83b20d9a897c0c305b133860b88ce09f53018c2e741fd8d7a07f47d4498b85da0c5a395c033131506ce7fb8df304ba40ca004c009036606dc047912f01f61cac030800b22730e8401c5137801a0b4289ac0f3025d44ce06b81dea25f00dc0199139225330e40055127875a10e280dc05b15a9374e6e9901b04ba3f52891c0c70b094486240885e867b092c19e511f9eea37e481b8f1904823ffa88ec16d0a81446e3708a590d81446601f812a9b8344244da4c739b8236646398f7aa22f083413d510b8dc6263a87ac1170071297617782f10071296617a910a8fff01743ff4a5394ba29642b08a529b8343d46e05113a12641ac38b9090a2170bdc01c4fc9a04e378412e8fe69b9337247e482771b65372612f82651b9144261bf89bea1fb404c835835b1ea52bee57d837f15992ebe2b38bae9a3f347c53e50f584d2094c6d44a45951229145c050e59baa407412e8fd8a1c31b8c24e82f70d81436638e89d0a18b06dc0da81e721ed410e0f381da867b1b8c19e4dc19f8231cc6e0490780d6241a79fd0430a4a3cfa85ccaeb06fe2af2859cb590ac62d92609cc1304f209d41318da6a13f03f407f86c0a12f148433450038c921be43874faf83a6160a65dccbb1f8209946e04e99836604ec0da48e58ab62392740c6dd0e292c8e59188410a9e10e2729c62b21a1347e5b2834b13a1338625085409977097c13b8da898db29bc1bf8a728ee731b43b94ca18c920de437c8c988ee71dcc5434c998aaa1c3a636cc6d193131e61ee841897772af41a38a76889f113c3874bb794861c6c51f4bab8d6212ea5b0c0c707252d0637085f894d7147c3344a558db2146c528c6290cd1288e5ad871b16ad1eb689687ac928f1b7c36085b3128d27ee2b48a50934b13fc52a4225844a4342496c81d1a411ea6303861513f51d7636c875c8b8f171c5dd466d98ae12ba326ce990f69171e38d8bb68b4b08544d24421a172347a112c2251f1e1084255c5091e451086872892d0b8e1b0c11283730dfa12ac2ac870f0cae10845b08b21169e10942d286dd132516965a785a509122d02255d0e5125a171c1b9842116c23d245908b4f090610942d282f30dba12ac2738ce08b4b16947898b4f16ce2d0456185690f51171e361822506e61bf438e85c70ab21c3c326865708422d6c5968b61148610948728a89042a29ac3368343144529ae38e8a43151208545ad8f210afa158401582291f5d19362e3855906e61bf432645c78e3a24b47a4842121ca2d6c5968a8916c23c8c52183b5084a169410a85c70a1229ac419492d86e61bf42ad864d8c9a3c8a210c421125922fe397874b0add1ea636b88be884310841b9817321860bcc2bd8e528daf0b8c36b87a8971718a418049a5934a287a59fc60318f12c8e2ad864c8a131b6c28490d2944714045958a550766041c5114a098a1219824cbc11f0a3212f24b0c563167d19363268840925b05cc1b98e8102e60dcc5048b230b05178e11d85e2909314d458c4831994218da410c0710199200610a8a24895710941da84ab02ae430a1d4c3a90305089611290d08fa7160426f422596c21f4c37e83731e462e142a78b4f10922c84212880117163d2424182251e2620c40ab909d103e208429087b90ed6179c4cb896115bd20064268f22844b2eac112816b19751f4e5c58f49125a21243e990d10e3a2d847918b5b165a200421282f91e4215f427485610a4242227d4c5cf00c6089a496c7230e421c748728c0f125a0892433c11d06351f4e868837302e6153c3e98b2310ce2cd435f86b30a8a440c2c1850d09c12eae1b98aa885f318bc18042258c5a0dcc1768bb9044a2eac32582f9152a17440b7921a9d6f126c3604ead949e1faa74cc81d0a5132ee65d83931c3d0896093822506352536171820d1299219e0b988669d2b32442e74b3587260d9a520c3d30ba525861718a41129a27fa418c9610c9618ac59a88310ba13a1651c82cd13a13a0e0fd85fc9ca70e4c1b44e418b52390254ac64b15290be6316864b21862cd417c82fb192139162d485d29c830fcc8834e3f8c96175a418c063106134862418528995706c40da80df01592eae2d785ad1755329e1e385d4993329bc1a489a68ee71dcc5664c6d86960d1c4da4be1973e0d925ecc02901992ee604790c29767023c1b44bab86e62e7c01c8ba982de430a5cfc2f905f600e25cbcb1908b92e463628c6c971b0e8421d4b8b8ab20dcc36286fd0e1e192c7914b898c4231e25c3c559023e145c2604b3f8ace2cfa5c2c64b108112ce35884b30cd12cd64b085ce9657124428084ba964707641b44adb8ca242ca424c6c50ca221221d7c3af0b9d02a602c80a895a7193c4d1423398ce2c02015c02b04662b4c56d843c963f158c5d54adb8aae2c641d690fc95a708cc249854b00562b4c87e843a95a708cc015844b0a96124c87a4997a2162d7a351c215132d00ae01586a321a12b462b48563177129ae40e909694c715a45d94a498d7a0d92522c34b13b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1106048808f0a86030c2a4854d08f9109e064832f07250d461a8842701921104385879107221e4404780c921860bcc1c94791811e36046dd8dd906d20d6c468444186a2109c43089271b7602446f486351be2110423b8862884f180c36c866506a6176401782491b5a007466b8dbb04b2109c3c88d06884f36ec0fb808f1b0202346a780c905322c4c3ed8359084d0d4648f8de524660d4430480c9005e092c6d6835310fa35b419383931bb10d46919801d005e22141258dad04b208ec6cd88b706a208b26f2c9190c12223247dc031003a23e41ee842518a6242a220c92f1232110406480910062007404789131bda05fc2c0854d18a623e41ee88fb076a37926f6c08f1b0202446f691e50ace242c48084990a8d48ce3018665005e31f436e8689049a48c66f885dd1b59247e301891f0a4242bc00e802f049622246d6825919af335c6cd522f8d0a179c34450ab966e36ec0488de91be218d449390ab12350f6632883d884fb09f418351c98d5e1acc8e4522d8ca2173a420c64f108148ae1b88be09d9f00e40bc836885f700d417d885506d605e421c4b378122215254ec65307b63b3a515c2b301c202aa38fc5af043628aa382c71f16911aa638286a9166e05fa52dc1fb22f128660798130935726ac54e820f14311a8e3518a5b041a27e2350c6a106051ede3db87c2a453035c09552278ede1d5c90c5225a2aa204a169c71b05a5488e1c091a6a25b44b42e0521f870201ea90ec58708f9486e3a0921989e61c8427b521781c6115c4ae52138b461cb2908c1c922692eee5dd8b3aa41f07ac2bc859ea41b07642cf520b8d8643422f1c6d50bc548269049116a40f03ec41543ab8d8e0de41d54c8b84260d141718c8a871b44142b8838c96330eb429b8b18a40b0ccc124520385de0c52900c6530ba147fe2ab83d50975442e8858038a277075c89d4fcb84760ba41944cc79f96331c6d04fcb9f96097412b8f989f973e141348fca8e5f019406c82b70e5d47f601b802f005200841b98be0a3bf477413491dea27b124437184e0a0f71b1c37d854b0e1d41e6384870d0561037602880dc93e712444f9501d80c212ea1aec37f05d20d7262cc48918b13fee2d8913c9ff319442eb40ff81f603fc2a04e37892238da7f6c2c504852b1e5ba8af506fe2b1a745c4671d1533a6021839b088a33a4794c0d100e93a467948fed1d2240741298fd89fdb3fb413582591f813fb67c6825f1ef53ca6794827504de098c7bc4f299d2209541338fca9d233e647c2825b1f3d3a26076859e97f314443344bf1941a3fe483c85e1211d28365068fed0bb63fea506c5df0bba41ea429c68510a61a1a505ce171d0e062474747e3873207dc23387e294033a4470d81891d11182e3058a00940706340c58f2894032fc45028a130c0a2832305cbf91416280c3058a009417181c3088a0aa3ef0dfc6174bf98c1e185430b8bee97e347dc5fc860d17e147de3048613180547d663b80cca3e7097472851dd808247728f8c277225547be020812aa3db1ce43d851eb849e092c19890f0a3d300f405051e781ee04ba8f2cded0a4a37a240dc1bd1035478e291817ca3bf493416751dd84d201d28edc2650bbe1c9a8ecc4cd09e5475e1ce845f07cd0d7e174835e9c5b02240438e2ca3a706f43cf917c9f433e847e8832720793e8619283231fbd3df602a822d044e2e7632985ce94fb29f42ef8fa10b7e415a53ecf7d0b7e3f72337c34514f9005e5ef8b9d09de2fc2008c3a70305003e00783e70022005c33751a18c8a4682394c32b238a019c422448ba2de1ca42459134a3a3042463251cf8a0219a2504c6db1411472e52e803902260c5a664c3511991472618a870b0ba1471e1a88664a38b0ca419581c9025d470e37d854f1081209e2b7816322b6209a21bc4370a7d470624e84e0a273018c89c50dba1b614a28dfc5e10bba412a8dec9db23772a241a28ace8e93073c0478748a373073c0bd40198736013c00c51b7832e05f28d9c08d055621e28a8c03f01ea061c06b816322a204aa49cc93903060ea401b8331049946c60e584cb226946be232885a821f1d9c527810ea35703a40368864a34f117c1ce83e4916311144584c9d8b12070464e4761807e1d828d2c0e308a202ac0118438a34316ac31d49518a9625428cfc327208112b625691faa33b3194256cc570959318e1098c62a33316c48bf51938fde42fc09751918d661ac42a0870d06cd463e82385e1207946361b98366933f15644cf481b81ae206a8c5c5171fa946261e78a94a30f000c09751859b5217846e8518186e20d92524ca4922ff192431d51798be6092a8bac22d04560dd41759173869e0c5a0a0c325028145b636d916ca27b190c89e48e5814e23924cbc559132d3b5e32a8ed6945719445154ce18a9e33825e8c65317a1262e1b7898a95c3152c5704cb38dba0d4c6374679859219e2487c1bf121d208e15f88228fbf021c3ef47e38bc21f8c6595171837a44d260ec087183945b628286688b9320d42e4450f8a1e167a8b5c10923f545a61ba870ea2cf43b43bd91faa2cb144c68851639b0a3cac7a38f371d9a095c67c5161811a024422e510b94b2442a8afcacf068e2a228abd15714f5456641d86bf141d455e1a38ac0a2a71ac4359810491270dcc04780c911262eca06ec0dd0159058606a8160a2a3) (ReplayFast.packedGroup 6 0x221416c822702fd020e04186030ae60abc0648091011e057c2a2854919de19a20afc573055e032424c891f0b05020e3018083055e425a041c0250192030c8fa826506a2024404780831e5a3ef429288da8107009406480c323ea09941a8808f072607340328091011a020c0af8f351e6638ac7648f3108c2034426882c10e6e469a0afc0c9072609dc1328025018647d4048815f1fc23b947ef8fc30a4a134416f850911fd0d460648393011e3efc7f2815f1e7105fe132827704e23de20b2c6031d0102ee32883cd22c1025e0b280968137023c179836a812f025c301809b0192009406191f519721b64477409b812e05fc2388b3711de0d4405d8689013642aa238d12f0ca63214061802f0c060b7c477852113322b243578441881a3df20bfc17f086303241c9417f82fe025a181c64b0d39026e04b8b370d1200bc12692310bbe026a174c5a90db217f48828cfe82ff23bc30182e902fe2302174c08f06d2221438582e882ff2cdc47388b50c0605fc44d828505d2192c4768c430d1e401a174c01d005e14848578ac906aa089a0bfc8b505d2023464282ab1152081c44183450606425c3da88f50d961b643e0837f1f96238a04bc09702ca05fc477442b8d6634fa0bfc0c9004a030c00e802f011e180c0bf91f51332148435986d9215e0e4c1b6813d06aa050c215822d081a10c43048a7d1122442443e4431811a023c0d68875124623248fb88b88857023404781ad116e21cc61a88c6884f1d6c3cc43ed9c0a16fc708417f8192030c046801d005e023c290839305be0d4435986d918fa05fc1b68143027a0d540d6822d10c2312c43a88730c1221c21a8c603212d0abe048808f0d621f242a4854482ff180c85741658c063a044774097812e238c0bf8165012e0d4430185df11c2182430282af11a224ba157c0c9005e1b741c891c7049622044458daa82ff059404b8351003a00bc047886305e60dac117817f0bbe0abc44f88ab0496364a157c3510bbe0074017822f012e1824017824b10f621e410a8d9282ff00740178863011e0bcc1b5822f0186245445688a1042a092c44482d91982364a0b2c09706a2026c2ef88e2813700bc12680c9011e36946bc809b0d1205fc35e83931b560db40afc35b1181026e017824d012236bc22f808d1a92023c6bc8da500d603240b28db70bb6246c31e86490c8e228447b839302be027c04d82af1b55057e0478d7901ee358205dc6af0d6600bc12680c9011e0e4c1b680bb02fe057c45d417f8122313a0afc91b125223342ef837f1b5502ee017824d0c661a2405d815f02ca177c45c892306fe23220b2cda50c6a36da0afcdb90c6a378a05dc02f049a02446ed8d6f1b5e283419388b8812f032404b80bb0dc20e4a05dc6030176234c04b842702c902ee0bf815f0176025c1a880c90c060fb435d84e507261c542d88091125e242c493890109a237d421288f908e2228a1f6c6030bfa025c2138665119e24ba0bfc0970122023c301817f0a8e1ac435d85fd084e1994477417f812e0fb430186fb019200940618091011e05fc2c186a90e1a14bc36f80c908561af45dc8390885700bc2fe92050d810fb6048808f0c0615242a286b10d7617f4213847702cb180c3328790817717641a880c901220234018801d017635146b7815f0a46314c1f6858302ca35ac23583dc82cb0e7422f844502c90fb66298523012235bc1ce845f011a3514018801d011e130c24c83ed130e1fac1ee91111a0a35aa0afc0c90b02161436f842b0b2611ac0af442b892213f42704281831207820afc031003a180c63c40bb9ac617641a88091011e356c6b98d6f0a4a11941ce80bb05860adc6ba8d6502be059621587f9232a0f9a0afcd73012235bc0478d5b0a4a1a5c0b28441121502ee0488d6f073a023c6ad84650a4a02346a285d9010602ec218842b088611140b288fb1ad502ee0e3846500d61fe43fd80bb232a1ddc0af83ed0ef2034c2648d571aba04ec6b841658db202446b7808d1a8a030c018801d088611146b583dd14aa264c23e409786a201ac048808d0106023c4468925123207341408d5b1a8a358c6b98d6f0a4a11941ce80970fb210c42158d750c66111491784091ad5025e160852506b61ff43fd80bb0f4e1ddc0af8c6b02ca025c00987da8ae703242c0916d0b090a063018913167e24940e485d900d602440468083011e0a046fa8d531b0e36fc22f835b058215cc3f5919522b6466c5da80d30316363c09c8d588ae702448eb8df485031b642ec846509a20a041f5808f0122360c07b87ef217e3462140c5d9011a023c3ea87eb22b60a044298d4706b603dc63542818faa1fbc3a590bf09a211940e4808f1af603dc292813505020dfc2b948538bb21f548ca8465039201ac041808f0582245c8cd80d51afa31dc2fd869710a524962ec8091011e376c6bf89191ad2245c6ef49198db2180c48c891f8b2619a248cc0c90c060c042c14917838603dc26891930fa9244e36c86030e29222e00e802f045a023c47088a91106084c445488d925e2464446861311a324ac467c47711471c74489488b9aee0d6c6ca4885811e0dc41b447918f222462431c08f06de2aa2140c08f1af6358c6df87d5050231aa430c08d055621844318613122e227c14288c690c7222c8d98285110121864518925050a233a3c8cc511255)) (q (ReplayFast.packedGroup 6 0x2e4c3778c290ede42fc70887f30e860e8c09584a1000e0f9c22f8ba48be3056c70e8d4301ae383c0dc8065186630c43f1831f220a3814020824f049201d42ec85f10be607c4704873d23c243c470982c1116a47544ad84651c2a386458c81d70c66223470047e39a86035c0dc87e31c0a01043f680751c021cf40eb80b31c3204cc441c4d10996384c3f8c3ff1c2d1f8e0ad8e1d1a86035c7078a5b1c2617d48958e190e7a075c05988568bdf075c70c4383a20a38143f891de82b7350c06b8e0f0372214c1c18e0103ae386438b85ef1c161a3413b815b05aa0c7c3d7910523c2477470245ef9a86035c1c18e0103ae386423488531c1e06e406580c900ca30cc61887e304e209e47028e0d03f644142fa90ff063e0cc41968e130bde1b0408183a31c22491461491370e791f8e70c84690fc60c7c8828e0511921f723f1ce0f1c321c5c23480d70372460c3a986790bb243fc44787dd1c09056e06b827702b60e1a2fac0d7037213442328907058238221c1c8530372350c04383831c26176c233894310de09c40fd8e04870707740ab81db010e214c32c8d43186630c43f18037040607ec26b8e05030609c42fa87dd21e2118c1c18e148fc703dc6a187e30372350c882831f18520fdc708486f81ee021c0dc811a90a70b0c70447e39c0a010413887ed0faf0c7c124473180e21cc2374c1d103b2380c4298e188893112434ac4031c25112670e802f0bb2119c22483eb1bfe1fbc85f80e51c0606f40978b9303aa311a224cdff070213440ec8e18870714dc5eb8b18870300bc5ec40299c1207ec702802f00520e042f982170892384a1c0c4c3006e060c70984d1099a386470b824583b23492098c32f07023832073cdff01ca094407380e51c06386c18f814905be385c20684030d2e38447098e1d073222248608b0e81cb050c20b8e1b0806384c12281451c2e03940988e0f1c1a1ba41c18dff099a0c8c4dd8a09136d0e0e20b8e1b028a385c2018e13081a384407281311c1e0094036831f1bfe072426688830ede1fcc8d789451c31091607284171c36050c706826f04ea3814705805503f643fc88290d522ea0a842068c7a81cb381c0728e1d082e386c0a18e0d04c6103470884031c121f8c70940e5848a382c70484171c360094072806d028638341c180cc848b039443741318fae386c2038e130262091470e8e0b0d2a082a3ebc06d01ca0744398c02501990e0e15b81b903a607440e78e191c1e38046ff835b06462e4c1c187d722de230c4674217842e03a46a1421783ea081c2f98e130bd2386c2ec80cf008209c403a895b0e7a1cfc70a91d501de1cc470582951622085c319875b07d904d615b813491db01b407380cc91cf0c7c3778dfe91c703bc70548e186b2236e0c2817a91a706fc15d82d0870309e41f38381225522d604482c123350afe15f8e0887470e8c58d403b80de30cc61891dd00ea381401d81fb008600e41d18e10902f0dcc48647f1852a3822339ce091c0a382c155829504d6266a224c86508910e3623286731c310b1e42d88b484ff1fcc42d4245859604c470e80e500da0f7c2f4824b049e43fc0a28e09005e0bd470282ab1c2e050c14a8e0d1bfe099c266899509ba21945074131826237fa09ac295102e2a9a098c8d308ce1044708885b0fde1fc485f91250286383409a8e07058e17841928245002604c209ace0d026a0c7c191824f1c1e18a40e8838d0ee504d60728135026638040dc827e91a737fc26688ce91a3177c12f823e919f051470b48cda20a381242bc6ef1c011e6620b8d428eb7112c5c6467388be385404891aa8c371a342ee825f0572215c33984691c32076430d8243063e0e4a30dc7990eb61c6430d48c981123822463d12b1a8522ee5828dfe917306f46ff48b784d2381245ac40d1c2122b651491f88fff0a7c3ff48ab958a0dfc57944d99442289c1bf8a4289af135c26c90f091532bec5c048a395860dfc57848a1967a2d9c2778b808f930dc43e4489f913e0a6414a8e24913f388414b8eda91372cec4b88109150d22462a7911c86a312241a8488d86b60a42445c399161d22260de8883899a04ca43ec76723521f6a43dc47724151c8639089f890f3034461e487580b204a2439c061025121c63a1807a90c343fc159485388d21f72418c45122051ff600a83e48ff71fe47cf8fd904ae37523fcc7f904ca09646cc47f99ef609c46d447d58faa3e1413c8d928fab09b41378db48f930dac0ea836483d707ac2cf47a78f4e1f246a5825f1a911f2613282771c911e9e73091f31aa91e466098cbb21c907f60fe82288ef309641328da28e971d2c7aa82651b111d2e13882591b151cde2c08c3f019905fe663874b02fe1cdc663874b02fe365a3bbc9a71322274a3a5ccc704d609c412c8da68e6f097c6c9472d88a614c4656471584ca057a012cc3b00491b2e2d38c5c8d530fdc2e746478122214230ecb370d110da6048808f06d20db438686bf0a890f5632883d48ae730b450543d58aae0f548b04527879e38da238c01d005e08b21a8c4251062149a012c8ef004a00c430183510602060a1a8c6030a42089e36c866882cb1954850415f807a1874794875b0e8d025e244872c804b025c01288ee81070234158808d003a00bc329822d055500960b28883004a032406191f5003a00bc1c9808310c6) (q (ReplayFast.packedGroup 6 0xb1e1938e0f063e0b1600283928487090c12842bf81da0532000cdff000e03c40978b55217e00043fa4251857e42fc3a184031a860944705826f07ee491470842bf9bfe001415f81bd1c0603b4161c4010e62386a15fcdff01e245f2128c02d000a330a121c0330fad08fe406919a847b03b4701423584ca085e90a8e1a82b7009c0168005019e0332098c4011c35001e00388531c39001e0ad80bf016e00d400f8027005a00cc0028c331862033470482b70582382c70788ed1a86092c2ec85e90bda17cc10b8e1b1c2638144e291051c1a0c7c88d813104f2040c6ff80070fda38020adc2bf1c0d032e23384631c2638540488cc2805306f407880031726236c202400f84ba34ba002c0051a86039470180cb1c2e003c3b78dff0d2a00a4703888904a208fa065c005082a350a007c7f3001e386c0028d430052381c20a8403081a385c7098e110bbe34ec2668dfe801f1e64002c0051c36003c70781d103aa07647018dff1726386406b840b0802384470980430fee3462034c4011c25003e0078dfe8027104c70b400f8052381c19381b9001e08d40998e0103ae220c70c400f8052381c0028e1b0eda4494007825d0be1003e0148e07064e1bc470440058052381c132800f01ae380c0e781d11bfe3804707832702b608f485f800510e1003e00980291c0e09940dc80691c26177c00782c51c1e032c12840698052381c132801307ee384402182bf0052381c03481b91132021c70081d50485004e0148e0704ca02e41618e1908ca384c009807c858700a470381b903b20b1a121c8bb1c1d08fe1938e0e8027457405980bf0052381c16185d9047e090c0098dff064e383c0e881d91c0638643d984cb0fe10b0e05980b90052381c0dc82c3058f383c67c8dfe858707440ea81d91c0637fc5c98e190f66118426180111c2909be06d80d91c0603946a14251837207540ec8dff1726345c70c420181b247720adc1cf10ae37fa073c5eb0495032e85f8743225500a6014841502b500a66ff8d43019637fc0ee80290299032e70181d11c1e074c70c81cf1c02039c065824b04920fa42ec831f1c3a1bbc23482c90eda21bc3a980d90cf1032e70181d11c1e073c70080e7040238241b6835b137d00a66a180e701ae094470e83e903f63814704804100ea1cf43a280b3229600a470780cb051617d2014c1b903aa00a45c9812e84a3350c06b80e703721ba416182510002000c429917684a3039c16180d70372094403a800d184d094603280e70372035c16187ed1132380416481d51c1d056e20180e5029e385c6ff815b063e380c70984cd11121db43b781590fe6094470c8465058d09460ad832f063e075c7008e0f04071bcc704415b81ca380c07382490402100c7048e131bfe056c0a48e17099a080c0ec81d71c1e38041b6835b138215e42c689c28407039c2018e131bfe093c882815b0292385c26680e51c0638647178589136e27ac1618a5508ee3874206841704de27c44f78e1b1c8a1844339415b81ca0942073cdff0406039c0ad420382b6100c12481fb1c0a093c10185e91c3609ac705826f8d2e4262101ce130492031c0ad81fb1c0a080c12785d90372387422484671c1e105c70d910704de38340a48e17099a0fac3f790bf081a04bc1f68e45172617bc5e040e78d1e105c1238e1b01ce382c13a826b1c1a381402a9175069e16a4220468f81ca380c87f824f1c0a0c7c20b8e1b04de09ac7068e0b0292082c70b84031c261334444876f0fe60b1c34b816788ce38720adcd4302ce386c0ad90ff1c0a09a42f8d2151c15056e6ff81671c3617a470e85eb1c26119c34785f11c3207640e9815a8d1f059c70d8d43018e09240fd8e0504d209b47058e0d05be0b64699862505660dd41ab415b82b6380a2f8ce1309a217640dc831f02661dbc3f985f082cf350c0dc80c7186630c43ee827104f209dc70c8e051c1a382c88290ff065e0cb418f83311bfe383c0658e03039e38045c982df0dde3fec704876706b6456c63581671c2a148c42443e9849617a48bc8e130d1e0fa23eec1d903a637fc0658e028d1f386c124831f1bfe1f742688e1903b2075c0e98e0f1c02380c37780cb0eda039c8a5868f1c151f7628589cc87d3092c8bc8e1304920c7c2ec81b91c2e37fc26681330ede42fc3f9874307d234ec0038e1100f610346a145f59c3617d4705468f8d1e0b52374c46707fe384a33cc6791c1517c626883ea8bdf1c5c2f742c38cb20c7c0638249049e07ec7048e0501120b0c2f886e90892350a2f8c31f1c120b0c044824903f63814101824f0cb2383c1918e0d0be2100c0a48e131c2e133420684171c22391470d91070b7e27b22f8cd4301961f7470d84670bd6384a0adc0cb1c36350c06b8e0f037201940ad831f220a093c7028e090bd617a47098e1d08ce22d48f091ee82b7032c70d8d4301ae383c6198c3102b63814134826d1c1638342fa8e1d059217c470985eb049624e470484c309ae022470c8469161917d606392208be306e416484670be2134470c81d71c022e4c04391768be32324586415b8196386c6a180d703f6441465790ff1c2617642f48e1d08ce242470880630b9645d2065cd4301ae383c0dc80cb019230cc618815b1c3a17c413882791c0a38340fd910521fe296c198832d063e17642f68e130d8217d470c81d71c02) (ReplayFast.packedGroup 6 0x46c6a1803b1c0a03b40778e031c1609a4014403b801e003470981fb0236092c2f98e1d0dd20afa006cdff001e046c233846501da001e70e80071c31000e0fd811b1a86092c0098e0b04ee386c65785e902ce384a000c00f018a030c08d8d43000230cc618800d0076381c0018079065e0ccc19a8e0d04e609b47058e0503f601c403a8e1080f3003c08d8d43220a381413488e2800701e4001406983ea04d2001c03b1c0e23246ff800f019e046c6a180651132000c02091771c0a0c7c882403b9bfe003c4648069007501e60078dff00d306f411e403b8076003c067811b1a86019411f403b801e046c0348d42801b003c471800d0236350c03c826904ba00ec70281fb1c0d01e600780cf0236350c6ff8e0f039201e467c8e0680f3003408d8d4300f2010446640799bfe383c0e4811b1a86019400780cf1192226201dc11b1a8609741248e06801b383c00788e300f2021c700800d063e37fc0e4800f0236350c000800501da380c8be89d50eda06140ac803a80f30c7c6ff81c9001e033c08d8d4300ca0b448cd878122de37fc0e4800f019e046c6a180650002001407680ef1c06382c377890f1c022384899407183f60e8a034c25d11c5004e077800f801e384c00282c2801f004c05e800e802701a4703801300e20ae408d8d4304ba09bc39340138bc2177c0098e1c801f0f7c03880691c0e0ae408d8d4304ba09bc0028dff0282383403c85d9017e38740098603004a1c9c2328e19000e165c072800f1c1e21942c1814719fa1ada007c25d064e3fb43ca915d217e1cf46518003001d039626681471c2d02fe08d8d4300e201a470382b904ba09bc745407980e201a470382b90236350c12e826f00ca02fc70e85e108ce244403c40bf80e201a4703811b1a86097413780130bbe04b4704406980de01c4137811b1a860194002917b1c2a022c05f8e1300d2117c1ce827704d209cc0098e051c1a387487f89c5057a17647078dff0392465a05fc06f000a0334012813080fb110c216406980de01c413780e51c36004c70e82bd0236350c034807c80e3382c10b802500e202fc703407180e2009400285df1042384a038c11b1a8603940378e0704ca221c072807100de180c65f85fa81cb0094072412d867e341a08dc4171c3603a4012806d01cb001406640cb857a466a01dc03b02f502fe0028cfa80770d644a0402991720c7c705826f000200140728e0f0236032c05f8331065a37fc01d8029184d046e7078e09011e38044ce835b110103960ee8073065e052a065c8b9063e09bc1ac894102b2460c6ff40bf83ba01cc0a540139c36004c70d82171c16105c05f84e7029902fe00280e501da350c065825d017e381a065c26f0d26032c704873d23aa04b408d8e06825b00148ae8d070de217646ff83271c1e1a0c3198822823717a487f86831c1238143198b1081cf104c20b81548197039446340bf8bd2327a03ac249065e383403a8e13049617640028399008602fc70e80cb07ce1fcc3a3807b242a09e470d40bf80de00142f48e1b004a2eb203ac00501ce386c0128cc280d347540028e090c6a01a470985eb195e38145888e0b049600bc661406988c61e3c31a87d90a461e4c03485d90ce901a631a80b323aa0004002824f049607c4148835921ee239c700402787ee384402184011c3600940388005019a330c23780cf01da382c88180751c061a34319873d0e8a1e4c8a5861b05aa383a00dc0071c32119470983ff0299001e7018d43017202f405f800700de009c7038e0b0d2e006c707823508ea0c7c4dc401b80e2384c22f8e15017202fc05e806f1c0e04b470680c5186630c419381f31c0a0b7400d82a11952163c226847c800f01a40028bad000d01a604880251c2a386c22f8068804f01bc0138e06800f380c6a18e0b017202f40138e07000e383c0ad831f0236161c8e981e50006080e3c291e12451046e18f80bd000a160c08d84c31c0204cc3b681590405056e6a180b9017e0e0a08dc005186630c408d8582800f380c6a180271c0e00146198c311a26160c003811b90d2385422f8e130be6135c1254007800a160c26180b900022e4c700800706b21ecc1ca90bf06660cd419787431c1a09cc01d40278482343418f84751c1d001e05e85831a72130c2918d2b0f65000601a82431c260944700800108ca117c70c8e150a7610e42358868800309447008dff000e03c4013802d000a0b1c70c80011192033407682391c06348c705400182b637fc1638e19004e00b400081bd128a380a000c11b063e00041628e0e8237130c08d40019bfe130c0008e07064e046e6ff800701e245dc1638e1904a23804013802d000a022c70a853b22460332000c2c71c32056c1288e010486384c6ff800701e2009c0168033000a251470180cd037a03a46a180010986133470b85930afe14ec70a808b02350b1e6ff81cb0486384c268800701e2056c4648b5484a30944013802d000a2eb2128cdff0592381c1638e0b0592381c1218e131bfe009c016800507d6383c128838d019a03b46a182411c050946705826f04a10fae1648e071bfe009c0168005019a03a40768d431a1a380a1f4c5930afd0b260ab82431c26009c0168033000a056c124831f05ee0414250849d04a2119406691231c3109466ff8087038603c40039176848737fc12882431c0e)))) (q (q (ReplayFast.packedGroup 6 0x11ac865434d83663c546f98d151fed058678b8df710da3ff2049c0d50576071416582ab03f645e45d8809301ca3b04808810b83160582072c0870a4a118445f8c1d00ca35c2049cf15109e3072000c2bb098639cc0498139028600047138d510bd2036485f8c1d0e8611841a68e7101ca393a049cc3722b21dcc7314019880a141c2c384c30af2165c0498019186e1cbc0dd86c91cc6042c72f80db0ec1042e1ba8371052603bc72c83911cd20d6c0858a73069642c2085c35b0216230439346c98a0e165c00c83790d92054a0f2c0db059e47b40f2472f810e12ac261837906ea38e48d282a7242e3dcc7b08f591ed607d4027839b029e21d40788ed500ce21142f440198126165c04384050a0e12ac1bc83750032019439787531c723a3c8d282a7054621d490b8f731ec23d647b180f11ed607d40208b7904011d4e2c385070126006426181bb01ae1d4c3b0ce270f3e17a23a9c597003201cc283814d06f211ac1314731a2de17a2397c073020e0532379c6f312e5006604985970a0e161c26180190ea61cbc85f85e90e611d4e283809309861e148b785e906f235c43648e268e5f161c28385970126006439787319daa06ec0c381e101b6389c1518ef88e5f1e9408380930b2e15e42838379029a1cbc3648371052639643ed83911cd11cbe0e1810702ae161c3978e390ae6078406d8e5f053a39640fa8e428e5f041c0a683790d9311ac48240198956130c39785e922de42fc3c280190d9204f46a882a71b7a07d46ce46c980020a9c75181f51d2d0066364872f038603dc0338087003204f4747873101b6078200cc3791aa2469415392171be6367400c8de68e63021c0ab83790ae6469415392171d7e3a5c00c8eb48d931b2409e800105463a9a364cd510546371a049c5970af21014283858709860de414986c9012606240dd82810f061e14022803d22de17a4397ce7d027a35c2049c5970a0e130c049916d0e5e165c20b814c8e5f04f476a8d8d0bd242fc3a186728127130c2838ed50bd242fc3a18093027a19cc6c640938126055c2b989d88d930de41ba814f02a601b402980e9025200b4066440586ea141c28284050b2e10343644727988e393a379c37f12a91b260a983f709221b2433083568a0b124449044ab8a0a12ac378c4771821141625590d089bf226c8fd8a86895712ac36d84990aea141426f46ef87f61b22374c6bd05ee3a5236fc343186d1b2636d84e08d6f22ac5b846ab95a22f72352c115024600e2140c1bb05011a560768c1883d31b7c0f4468f83764542101c04304051a36044872e8cf303648f84161838a058233ac45f19e519ce06888968cc3140c89e4651899246ba31ac4ff14e1037e0cf80de84a3064c128461b8c8a2252308c0851c5917ee6788b2280131c0c00445f58aaa45222d2c2ff0b4904662ac81188be3153c35545efa0f208a22f6d15716b101e629d80788bd7017c873428181a60a022f4c1c323cd178e15c88d08b8b0a5c8f442c985920ad22e1c6db239d0eae32783aa8b831f1c358899289af1b547e5446f849643fc2d785d088c7031c2c1445d86f22102224c3c309751106289899e880b144c20244338caa268a216c5a30bc5101624890a912410fb63638ae2831f04240c743098b86319c18443eb87d6300c3338c0887d719743318bfe87cf457c5c043a3980e303c32d8c0c869f15343288433078e1172090c34f239604848744395967a04244b9438d841a083c5514383879a2a5219fc55709750a5614a889f1c450cee3958d36866b16a451e43338c560cca184c2e5061108ce119830a8667192c2e84331862a1acc32f432d8b4604d2193c215106a43ac35085c285e30d4c61542d189d2433a164c2290c9e0ac211ec30106ad08e611e8238858f1c6c50a42c5837a0782161c6bd05ee0bd46488cec857f168c36986a485370f347fc41818c0e2ad20bdc17b0302075c29f42958126227c76c829b1ddd0a46232858909920f9491284f2851709c42df807b19ce0ef2101c203193909e607a876084df030c06481ee82fb03ec0be426380b2325a128c0fb039e05f206fc0df0487016405542418d92297489486c083d3142c0f4423f95a22faa11ec7fb04c61f5211cc7fb0faa098412a8da0846b084c096830a842f00cc00f822a83e707cc8028fb904ae37f20f9c7791b6e09c47c341679f0609946cf415b8df22b5a0aac67d2331052e31791c90cc105061ba8a5d063504d61da85c0826316a43118a40825b319c2e2411b8e1a483a08bc5d10e1622ca072c091188d032e228843c818b024460a40038006398472382951cb502fe370833a80f3075c2bf40758d621afc19d40718d8a338a034c06f00e100ee1ba82f1022e2a7a014c6c922d1009e35786b11379006e7ff83271e31004e07b882e801f07642c1400d8c9218fa003c0fb236d001606d80ca8007000c80482991f31000e14d82971f15000600080131c160adc7044001801e000c07680008007004c705811b1a8609740018e068003000408d80071c2a380c0068e131bfe350c0028e07004e006c70e40079bfe046c2318461000d001601488cd0236350c0098e0b0052003c067800523ba1cf43a291d52296382414580691c1d000e0098e0b0002046c6a18003116d00a6000831f0052381c6ff800f0236350c07680ef1c0609047054029801e) (ReplayFast.packedGroup 6 0xd1e7bb8f710bc23d7a15fc213171e0afa19ec3530dba3202197c6490b7218ea184c4cb0bd10bc65318be485a716944d8820f0426287a167c2970f550b2e26691a6856f43042f442a781120adc8cd420187d60e8a0e6c85b0086487a0c7c675222a469a099c6530c5a04cc5e88c90829f13242658f028127029c32a8b96808f139c0a74001854e0cbc165800106f20dc4386804715e2259c5b28b5f069a2ccc084809305f22d72049c5a3031e2742023c4ab06f20a9c19782cb06e21c340238b5912ca2d4c577834d166204240498b51139e168c0c7c2130c120c22049c04709560b2c5ac83010c560b3a023c2d3008e1c341a680011e91011e15382cb00020de41ba83710526011c214870d0212437c403880f103a1dfc0c780932161063e0ae90ed0b163482023c723054e0de41b884e7031e1b6c61b866906860734023863115f10736318896e808f0574023916b0b1224b43da418f89460a9c165800109560de41ba8293216225c40ae8201068e348440f88250f721dfc26f818f068607740e6420185960a4c85882a706f225c40ae84a306ea226c19e91f900020dc457d88a081270bc428686df12ae08040498c5721bd0a9e0008375054e2dea1a6c5c30a1a12443778b2a854f14241534347a1662e0219ec7cf0fa2202c3b8878721be063c2c48d20865f2e2c169c00121a10b3e3918b56839b142c0a781cd0066127407e81e906790b2e00090d6858312444d285030cc21a941cf84ba854f0dd465e42758a160532118ca031c76061c71942118c4633fa100c10712ae29cc08489a515d507ae48282aa826704cc2e741e5806a008c09441cd829e054c0298128800310140004161873e19820accb7100df1c6c5b6404782ba45ac3bd818e80030004023806e826726a411185d682372f4474a40e588021aa2037c6f109ce45b420084dc808f011c17886f0808f12ac1b8855f0002139c261837906ea0a4c08d804700de039438d847715f103962c3813301ca29bc5608abd02120574241864d23f5039637384e706fe056459888d914ee235c4e584f502ba20540728733091e123410882090de90566368837f02b229ec4e7810923f61ed43e08fcb0e362d4c2f38b5682b3057424180e482671c6c23b896e80df0de409989d91d1a01bc877413385261c64858404b8e621e12023c343186e17b45dd8047009601be241815d0a5220943c58a3700dd046e567897315fa2a245ad8b3d072a120c0ae8529103e1ee46328343186e0f9a072d0db06bd024e55591d114e501be38c8acc809725544a7834712e1011e5558a73068e42c200cc6f312ad00061b884ab06f200648a3850706ea1c1c38184050002024c0238c371e821dcc28380e502a6053c1c88053141e0bdc094404781260dc425583790032451c15186110002141c79d80ef053a0a4c037831f008e450408d40478a0e3b347188f2b008e07d42c384c31e4e0e440de878301a63d1c099857305821d9c09e8b0d235246d46c29163051a012c623841f01223d3a037c37109560de400c91470002141c04982a31c620a74795804701de161c149838f1e8e046c79381bf0f06034c2b9813d22c601bc8fa411b8002141c1b884ab06f200648a380931e763d1c16082a30c2238c4261841d0272050c7a88e871d9a13740e68d852422019c1ad80d122de046c7a740e5883a2f0c26e90b722b243840758403003a04a40a84093800210141b884ab06f200648a385070b0e3cf404980e502b20aec1c88f4682b30d0c766831f09860de41ba829302b236140f28161016a035406d8e311e4e0a9c09b8f2b04623a1a0b0c161059d079613a84171ea505863d787b122de1ce450c8d011d0e04dc793415980e603648ef815302a23cac20e8d37093a20ea072c37109560de400c91470a0e00040498ecd063e3cf42c384c306ea0a4c7a080e502c2361406c91df03ca0724099876d02b2452c169838683cb3d047a3832f1e6e09744df8733134d05860a1813d1e4e3a1c06d80f323a5039615d82b91e8e0cbc79b40938a0e0dc425583790032451c0008f3d0b0e0e3c7a3809301ca3d0208dc4612335039615d84c306ea0a4c072823d0236105c6c2411b86ea0d5c14980d923be09747958f370c5234b2072c2bb01ca3c9c09c81431d0e3b346c28d3122624842049c343012503960df81e4812730dc1ba837109560de48a387731e810066283811a80030004283870d00323a242c384ab098613741ad809308ee0b7a049d0352066024c77c40018a0e1c3400c81eb06e20e440004093838e0802000c5070e1a00642cf85870956130c1bc8375052600048d282a70126071407282cb02c240441008ef085973ecc76f82018a4a118468585e882c3130c0fa87db0f4647848b782010bd235c478b81430a4a30dc8ac85ed1dfd03968078fad1e2a07d443e85e8812741a483281c70a4a11842b7882922de17a478240018a0e00642c384ab0986000483481c71e0a13742f4835b0ede41943ac852508c215ba000c5070e1a00640f5859f1d1212ac2618375000203540498c3722b203940b082bb183a11843b9905282c33bfc78b85250bd9039604980d50576141c61b80190956130c1ba84dd06b6413c78a83e70bda30742b590888127035415d81c50596141c38680190b3e161c25584c30272050c26e90b701260584072834d06b7)) (q (ReplayFast.packedGroup 6 0x40842548ea491330d941c9889786ca07548614429985e10a244acabb06fe2ba2447c5dd0bb63f7a1d8c6b10d5e0ec2446cb4d157e0dfc576488988ce0f92156ca2b0559221e3f88b6e910b42e459e45998b3200a2441d00d204e0a5c7354881959e21f638d8aca870b1be41c2487199262f4a355c02521fa444c46a465d8cb6197211fcad1047e1aac2b08bcc821740dc7a9901320d63b0c0858e748a0b263c2828038821f03cc0879134803741ac00d911e90df3e8c7f382571bc121b643685dd0bbe4132436cfd10bb63f6a163c2c71425219e343863a8c7b18ec31e8091071115be2b78cdb1b3a09747ca456f9f8e15bc7c042999ef6392c14c8fba90cb374c432825b04c2371a432cdb104e63f1a431c86310ca467c77f4865864a0c84782486396063f8a42bc2491bf1214e139826d04c23de2398c6bb0d621cc2427c0ed08f921268268fdb0bbe415238fc7930ef6308a32ac08d01860b7c158431b811a0aca0a0c2210caa0c6c0a086bd194d05061108c850636050435e8ed689db140c248833e89d7152c29343d789d62a342768a8e87ab0f5438f83d723fd211629d81d70b0920ee1b9805c8eff084c51243158efe0c523d8c98f0f6120be10e886690530b3451a4601a15a1802413c25d202d1fde4c88777041e285a3c5c0d1104d171606885c487b3122c1ec43078b6a0c1a1a6c62f069900263808008891716b43fb40f981f2122a145c6fd0f150106020828a904f01244584825838e209a174c62105d11e5606d88d286d30da43ca45fb987217ea161c62d0585208e442879e8f0f2ecc3c345158e121bfc360909f0a29208614f8b08902b1a1472044eb89de13ac549480f88d62df232ec65d17e520361718ab682b71bf40ad480b89fe29b2403c4970893145c25e851708921a923fdc7251bb90bc658f82f082d305a482147d782ee183a3d4c1770a89181e3b08a94802f181c37380170f521f5a381c70306351cc67418730850b1094142809f1cad01c61bc80708fef0f1c91647f585d604948b947f18fe22f6a08dc65302351f4606382dc8c2f2e5430b8395872a1f423f8c47721ad1fb601286030ec21e4c2e747e387fa015465c47dda13e05423edc56117d1183e1cf854681ff2ab44a8854b01fe46e40a9401789de183c00b46078c0e18543d484ef13c91f6601b80230455183e30789e28faf1f5c4fc42f185e22f3a3ebc60f17bd1f5623d80cc8fa3277c27689e08f9f1c2c34e47c7871603323dcc00105650256393809487af155c24a84970d4a0f5c260472f8b06075c2a24727a03a12f2326c7090d390d7e1af91fa8beb091c8a6451386e22922282c49b0f6113f6241866d23f5110627e85048757154c397415b87561b1c2ac837302b50d7e0ae864c83630b7c155405d8ab217d4220811f0a2607b41af859f00ba115c29c81b08c4b120439345378c4a24ca040c53701010e8e29b83a2873f14dc1cf441f8a6e107a160c537058117ae29b85ea8d4b14dc35241338a6e04ca08dc53702351ba629b86e88d2b14dc34a42c38a6e0b0a0a0c5370281031629b80c48f6314dc4a342418a6e09023d7c53722f51eb629b91388f5714dc5d647a58a6e30623cfc53724551e6629b911a8f2b14dc76747938a6e26a239bc5370e6d1e2e29b90848f0f14dc5f047498a6e1d223c0c53723951dfe29b8a5c8ef714dc52c47798a6e2e7a1ecc53707b1025629b8094823314dc08c47618a6e3242075c53701d51d6629b8a2e8ea714dc432467b8a6e19ea271c53709c51d2e29b90a2819b14dc06647338a6e426a01cc5370071125e29b84968e6314dc5cc472f8caa00a2393c5a30da61eb221bc537073e10dc01c47078d820e2629b83888e0714dc09390f4860f091c5a0422585c60c1a0adc15b04491bbe40e8c588dbf182466c46c984ae3b82354cbf90a221ac468846a38e963d6c6c882571ebd1a868378fe90bbe418a0d8c1b1084606b233ac3790559184641a90eb0d42316a202c4051e0d18061bc80a70caa0ad22f6c0b50255174e89885e88b67096c6cb45a58c9e00a22bccfa11e060c8477445378a6e23c22b9c4d11e3515be1348db08ad7101478245378e3623a423b88dc8a53124c3004515820632aa286c62f0a0f145433444f58c5e0f0633486af0ba50d7e2ac84c0869b1abc358851513790c5e35189aa824325f44bc8569130102fe4b08a448103023c7584055882e0152036c537224d01560fd824b062e10340fd805500da0d7c089811d062613d41e0834d0c9e02040648039220a0fc4090869708da141a040c081017e311a283c905056102fe18b813d03f610341af830d10c644141c880be89eb103430f834d89ea0c5c09e834d182113d609f831783f60c5c12544ab8aa2130218bc31703f6103420b835f06aa12ac26fc47721a112ae0fd840d082e0d7c18b83551821127e1bf8af8893b40942669022883f3adc885441d899a132c8174317862e321c3138c10880b101426884cb20b9101682f84cd20d10c5e20681fb00aa0d7c18b82eb04910fae254829087cf2d3438d8b48877b12a402683bc87471bec360839f8942127c01c435f80aa08b42d48f7c862f0d7c18b870b18f50e5627584ef13d5048637081fb19ba17dc1e0822d0b660dd40904387a0321334779435f83f60f04116835b86ea0c5a1a6c66b1d0234b205fc0bf21fd) (q (ReplayFast.packedGroup 6 0x23fc2e7403b8ab60de43628385007602ec05f8127012604043158600812702fc05d809307b102ee2ad80ba812702fc0f380a70ab60de43628111036a05bc0b883910126429400581ae824f07b446b4101814e156c1bc85cb02022ebc04940bf814e156c1bc86c5006a122c1e3834f11ca43241d68417035e079c0f686fd0d5a43e486290a709ca3a6409c84d5085e197c05f403b807602441e688e48077194c1108141007609642ea8127078e0bbc01c45eb8c7610ea2f1c65311dd15be603871b18061c7423b8be68ad70bb444c449d893a15ba0a7c14f0ad515de29d84388a6f193c33a4089811221aa21bc5230af9109e4688a1c883b1834166823b241225321d7c37f09ad0dee36c853685bf2d8416f430f8992134478c42418d622aca10ec06f17f507f65b689d3059a28ea0bac62d0031042e11188228203088c10d803880db16cc3b9406392ea293404f8b8280371de41b6401988ee192c036861b195a0064492861b1a7a018c36280910b560b0c37c86c1074607ec68d40198c9601b430d84090036434c69e8019195a11ec08585ab2312103403183a10df202443628175073e0e8c12081010a82192c69e870d23421a5c15881fc82eb186c69e8175043a0d5c0a84175874216ac37c80910d8a427c3a585eb10e614f482180cc8217018c6128aaf043610da00dc47b0c9601b42d591890c36102420683f71a7a018c65680190c66024434585bd0d62441469481750066087410d91a1019a02b434b889110e6006c0e7814c8037464426e86e500360b3c187837b111a1324268810b1ae209dc77c401b8dce1374489801b188a053c4e6417587ee34a42048cad01221eb40ba87d509ba076c8a986e5027242ba0bac1750fa90dee6e487a7202a37ec80087e720710c3e187837b1bde097c6d6437b84ee09747f9430fa06237141328fc48607107481641f79fde132c77441018d8242ec08087ac80db10ec3ad83ae8033006404887d48033186c656853b1a7a018c103872d076616ac37c806d01221b142de81d30aee15ec20684092312248c181867d1722108c4938d2d1252434c85786b3061e0db400c81f7059e27444e584e9139907de446888509d2228200dc01b1a9a399c7268e5d1caa39ac2ef861903ee109c2f142cf9f920b3c13b82651f850b3e6e1825f1b55006e00d8dd91b8637846d58db90bbe0b3a00dc72502be220a00cc3430dce1a2c00d88a3003206b408387fb1bba247c0af401991460d0c0a6837b020e0a4c00c8c410ff722144508d091a81006600c87fa92531b9485d87ad213e0532493c6c505861b04492c6dd21a1248e2d5864b0d2e18ea2d6ca950b5a16ac21d477780d6022c22f919a87e70fcc3bb8a7f041a28ea48fd0251fc609746ee491b8db21884334425584aa31ca227c4770c624342178c44f05e22f0248ccb5f0e3a2dd248bd13b0b09245638d8ae4920f18242d185e48553016c211901b0552163a459c5b10c750a9e06a82a690e3036415c91da8c33099430c47fd8166455426884650ffa3462227c2f110e11136226844e883b107477d84c91ded127624e8907122a094c45984cd1ac124566cd84cd1abd241e49d826904ba337a364cb39059a28ca24ec907099a3b6c3648d64880b127477a414f829e1012063c0c705bd0a8615082da922737044ed4911939a20a64148b48921f08ec4a4416782ce095e7db8dfb04ae4002486d1431969242e7d2826b2051242671a84be920f22cc7c949019fa211947eb48c78dc627da313c0c918a6231a2fec6270bf923fe90a8c94881f039c20785ce91f712ec1e486a491ab158c46a43d997a200e411183d891ef1aec54e849691e319841f786a48583154416048ef8b56219a20fc5cf0ba2018c20f41af8ab606ba378c66317ed16ce47785b30de123be2d990d080eb01d430548e9942a182460348d1949604244a5485393ae1c6c4ed45b386861b7463a45358a6a23444d04535841e08544d6426d8e4628fa12ac25510a616cc6c9425584ce09541368da6887f14d421f48e795422a5c54847f783ae160a1f9c5bd0fed01d61f981e91c5e126469c8074886f153c670843691c723842f546a78d5a1a9a470c0372199237620584130975236e72885e11cd9236683085e11fcd203e236880e91af11b45be48d58ace25da406c2e510191c7e1e884c085671c7c15943518ad20d423bfc523219510b6304842c8a1b0d143bf414186ea05021a6c34d0a191f8e37d86f92192002c37e914e817f02fc68f40f980ce03e23ebc0c90fad150e20887e2886f150c21b46e985ea1ba23dbc2e50f6e135a469d13b0b0523461098a1a919f1034466c13d09812326127817e8a87023c04885428e3f016415643db87b60f2438f48c78922140c37187d291870f3c460466d821219b48e848c18c46391245fc70d05691c0e0eb80cc84b30ddc35e85ad0b5e1c0a0b3c16704e209646d948bb917a1f3a45cc4df18211c1e37c8706916f18b471f48b584ca3f1a0d8c08d018606c2459c93b1b5a094c6e2454d8a9a06ba417cd27029916ee85d85ba85df0ddc177882e9043016c4104793876644b231ec24d1a5a480a1cac39513fa27c427489e68c0f1e4c3034217842e18f2049c55b012522c66388f2291572f145d084e917cd228e71c8e5f1aa2393c7138d0d1cd122864518b66826b0ed485e8134913f) (ReplayFast.packedGroup 6 0x42bc5e486130c1a2efc56d88aa82272d143048b4280fb42bc1ca4075941233f491680750c1610ac39887b0802f017c6d484031fa204fc7ea80cf002a3b8c26680ff1f9e0e6420b8fd9000e024434590af002e0e5426e88691e5e17a43b6876f22961fcc5878fdb0ea61a5c7e68fc105aa03ba00bc05f1b523b8c09b8f5d1c96034c201813f1faa005c039c1bd1fa23f5c3fe8589221d005e02f8da9026e3d7409f8417215e100c7ea80151fb2014c725800701fe334c039861b1a52050400b856f03ae18247978189130501ce2368091087a10ec2988037006a07942d286070fb1017e725808501fe3f3c06780650ce6034439e91e122aa017c20984011faa3f4432883991fae044c039807d08fa1a6c3498fc11fb60af4233919b10b606e467a407381a201cc0678f7b04aa1a6c23e844310f2083c675411380be392c33987452296033c0898f7b02be049c23e415f8d161a6c3498fc11fb60af48d1411381fe3f3c2008fd1073219cc39e915508263f5400a80cf00fa11f43188693072a3f6c261888880fb001c00a8cd119a6110c43c829306760c4c226405f9c9603fc7e7805f02fa01f407f8007002a033c0af846d0b5a044c6e5417d81f63cbc339873d01663b8c2f484c3006a3f648aa8073000e03fc7e78791047205f423686970d3210ec7ed88b3111600447e8417d802a033c0afc47d088621e414981130675017e7ec8e4b0ce61cf48aa8073002a033c0af8791047234dc02f847d088621e414982dc80bf017c003809101fe3f3c23685ad0d2e1a647ed888b1fa20e9c88184e3042d057e725800701fe3f3c00a807d00be34dc189815f0b7a05f443c82930fb208ac7dd81ff052e3f040c7846d19e21a5c2f5418f819e3344669844d08f905f61da89ca82bf3f64339873f0e6a03447e780490122033c0be844308fa1a2c2d6872102bd05f667583bf072e0e643a58fd113f20ffc7ea84e909de27b45048a0480fb3f6472580cf1ef616fc03e812788860a6443c407d88fa1fc4345815e80cf016422d81ab19a2334c22c40079fa603fc7e780cf1dc6019c2098401082e3f547e88da9099a010c1488165234e392c3f787f3048642fc3a384430bd248a40c78f2f1eba148c0e7800680cf3b8c7e98067024e3f52033c0ff1f9e04fc1ff8da91fa2117c0338165234e073472587ef0f2208e485f81d12359019e1ff8fd1027e36a403380ff1f9e130c2688fd700fa06140f3808b8086206a03ec3ff1fa2117c07f8fcf027e36a40218fd90736022c06782a70e7a45543c791d70bb221b41228fcd02763d743ca8fc112061a5c319807d08f9049e77184e7024e130c26584cd1fae3f442018faf02a5049e7718fd301fe3f3c15b84031fa2469c3f587ef236a42fc2f48f2f024e06140c981971eba392c02480d311f9049e2018fd1234e1fbc85f85e91e5e03fc7e781371eba049c2218445120a392a093d1a70fde1d040c785230fe205f427c81d7024d0ade2738ee31fa603fc7e780cf1b52010c14882a70e7a02cc2f48f2f1a4e054a153cda900f619cc3c88239235a392a148c0ff1f9e010c0c2878b1c96067c0cb8f5d1e5e174c91440ff802a0184204840d07ee102c7ea8da91fa23b8c26680ff1fa605948d38e4b0fde485c85f81d1832e06ba07fcda91fa23f5477184cd01fe3f6406783a107ba11f400c814103a2054a12cc1371b5109461868d3683cf04ec7ae40ff88ae112c72581651fa5037e2f48ee2802b037c7e780ff1fa60e6c00a84a3019e145c7ea811f0486392c024844507721f843aa91550e8e19cc6d484031fa20b2c7714119880636a207fd18b002a033c23e80df0946139c5708439224e432c01b803500460e5c25d8fd1023203fc2668ee281ff06ac7258fd11f9e03fc20b86931b523f6c33984670e7a455442d40ff8356392c7e884e70122106409b8f5d05223f5c41591ab1e5e3f3419b8ee303121bcc58e40df896e12d4206840b1fb2037c852814103ce22444a8817701fd079e0e981528283009406780cc81bf102c7ec840d1b52005406783f71fa212dc7ea84b9096a01842518fd301be3f5c23e8141098606d6397857c8283334466991a702ca1fcc7258747084619e443b8fc081bf0e74264829102ca3d7406f8e4a825f489427b40158a2e04bc7e883cb1f9e0cfc57084031b521ac432f84911dc6050400a8f5c8283078c7eb87f1047d04be28b8fd5094605047ae81b51f9e0cfc570839909220a447eb857f0372075c7978ee301ee1334913812e836b112c7e981411eba145c7ea844309463b8c266839d0522469c0c78fd70fde148c2c090bf03ae06be2f48f2e8283145c7ea814108ae112c7258fd3026e05c66d48ee302df13340b2d2230ce505067ea8fcf067e2b8424881e304a23f5c7978ee309960adc32840159faa110c251804324521cf439f80b30e6a0ee400a87b3099615f47eb40ef826e3d72076c47111c5038e07b8ee2819f033c07180e91c9636a401e812b01de03a40768152824f16247eb40ef81da3d7405d83ff1fa21d0c39c873d016603a46d4806501da3d740718e4b01de3f04067812708be24047e985930282130c77185e910d23cba0a0c59300f244347974127a3c20a9c7dd41019fae02fe3fe8ee2817706f477140a784b20cca049c6850bf100ee11482db1f31002632986c5014e00ec0b286b50012))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec0eb857701964694011819b015a19242c7858080cf019c7ae8047808e3f52033cfd50122001c74e80851b52034433980a51e5e062c13c806700e63f3a052c0851b523f5433987430e8202947eb80071d3a14ec85281e31f9e130c2549218810b100c7ea840d1f9e3b8c7e88399000e3a74254806b008a021407984cd0152216c69d80bd226a043c42387670ede0b9c7dd87350eae07d41de818109ed02a6254921b0fdd02966d480d10141028e7ea80071d3a114441890cb155a0fdc20084031f9e3f6430d8da9095203647e088211ef61fe42df89e281433f540038e9d1b5200fc095873d0166021e8d88ee280cf001c74e818b01ea1cf439f8057236a058c0038e9d031607147e680eb00cd004e22880871c961d343a7916f0e72028479784030025028606980071d3a06340dd81de8027001c74e801303ae14ec1f484c322e23b8a009cfd1000e3a747eb81c1002644d4771406180c210546d4406181423f440038e9d01ae028c39e874322aa1ce40308185031a392c8d2853b0201018606784091f9e029423e84131fb2222c7ed8697017601847e040a58b0e164c0f081c11fad028e06b800722323a72050c0071d3a10546d4803f01ae206420a8da901ae001c74e8f2f0376061c0ef4087800e3a7422184510eea392a03ec0cf0f5d00160dd808700d6119c00240738a464292023c1dd000e011a030c0db03bd012e0038e9d01ea119426488250a4642947e780158ca23ab441b401389a23b8a003cee300963f440308fcf002a3f5400980070b0e033c03980fb1e5e02846d4804308020a9c39e874301661ce41848fd708d6165c1218f5d0502392a039c07300f9028602584031fa101ce00380730b2e3f5a039c0a11e5e00547ea80070b0e132c184876f217e1d5c3a184f3094609640098007019e334c3398e4b015201cc12140a180fa033c040407d802a012c7e8840302a501e6021922880e70eac43a404b809611ac003404b9dc6012c7e9845f00e5012e06780130486392c1ef80151faa001c2c38ee3099a01cc48085971eba012c9038f2e8097012c1404073802a3f540308fcf000e161c266885b0fde1d043f884f880c300547ea801307ee3f4490b8e4b00c23f4c206817080c300542068da90742112c3ad80910026485c72583f71fa201847ea86730e7a1d0c059874100e6128c1ee840b1a7a01e407d8ee31e5e13342f440798e9604a2039c0151faa001c2c391d91dc5013e90b8e4a802b14740034013802a3f3c0098e4b033e3d740cb8f2f0376001c0c28587009e36a4021805f81ae20640f0404f8806001c7e8846b002a3f3c1cc813f1faa01ac0098e4b033e3d740cb8f2f0376021c0d48059030a001c0678cd119a602b402f82a5053e163c7bd8fbb1fae013c0fa86510fd6038c37a405f8526161c6688cd31f82036c0f08785232a1e343288fd705523dec02784171f763f6474881f5107100560098e4b033e3d740cb8f2f0376061400383f7002a01262068da8802b161c06b81e10f0a1ce48f0801523de3dea00ac45719a2334c3ff82a91f823eec480868c80270054797805f1eba01246d480131f9e001c039807588123f52039c08f01a206142c386730e7e1d0c8da873903c232740df8fd71f9a19ec033cfbb0b8a3f0200ac05f1eba01246d480070b0e0054140405f83da001a024c013002f10347e740138026034406980ef1b51004e00380131faa3b8c09f81850b0e36a42ce8f5d058a00563c291e10ce5004e77184e7002613342658fd11fae001c201859702a5004e0038049030a005c3f7874f002a028c7e88443088a3f4c865852300be3cbc0e1801280bf061465281931fae3d741018118802f06140038587217e1ce42f482c51e5e064c7ae4015873201242c3865107ca3f5c05e85971eba1e0c14988bd00e5001e6688cd301fe3f3c0038017030a005422184511c9601240298da9027e100c7ea8fd11dc6133402f80a30e9a45bc2f48f2f0332113202fc017030a0054221800708a2392c07f8fcf0092014c6d484031fa204fc7ea8ee3099a02e4069885b1eba1fbc0c990bf035d014e33980d1115d005600b8185019e11f402f8e4b002a105c34d8da91f82019c392401580be392c00b801500a63d740c981a3034204ec09b80cf08fa42bc7ea8cd319a221dc7978da90f2219cc1ca873d098602cc06f40539fb2001c067847d00be392c00b818501fe3f3c03a8fd10732014c7ea813f1b5219cc392873d22aa2c3c7ed869700e73f04033c2971f75014e07f8fcf000e005c067847d00be01d47e8839900d6392c0698049010a06142738419215e3b8c26681bd00a613744348f2f01ee17a458e88470ece46d405082831f75014e00a8ee3037a3f44266805301fe3f3c1cc806b00be392c0698049010a005c0038091072a0474088806700fa211c07b8f2f00f201ca03ec1f10412181c1168f7a80eb392c0c283ff08063f546d4867304061d0c7eb8739194a3cbc2c6828080cf0f5c473405f80ce005e00380cf002e1144121401781fe3f3c725805f1b5204fc20b84031faa3f647e881371eba034c00b8f7b0b7e01d445b90af0fe216345f140759ef616fc1cc8e4b0092033c23e844307761f943a682990149005e02f8da9019e00542018fd1027e3f5477184cd082e3f640298007012203fc6688cd3002e11f403a807d0c2e) (ReplayFast.packedGroup 6 0xbd417b80010c92007418d803902c2202a00ec15f0d7a05bc0b88b37003905c6405815f05ea0bdc0b786f907b608b20afc1710df2308c2d585b90c921b8c00084910d8e202c0af83d122ea0c6c38341718dc605bc37c8c23022a16dc2d585b90c921be400084910d8e03b418d86a482df00043fa41638a6a297a0afc6e30a160fdc8e0415d93ea279c4e384fd135d050683f8fef04ca37aa088c4c30242159c088413f849e07ca097c1830c521efa094cb170e362c52093c5ef0569047611d8345020104661a28224822315844bf410f821e096c1308d64821f35841398ee0821b0de4384896c82030b8c3f440ff8db2294207bc5a30a1a084c3048c6881eb18f400340ef84261722075c55500e1011e32580470c3d038e1a2841c81bf16cc8dd40d38b6646f2067c0fd04a1032e2da85f4818b023c35540bf8e16145202cc05908e502f60a488ce81771bdc28f841702a502e6316809d15e23c4c84b86af0db20ccc450820716be2b0c8e687b50f82135c4e840b7917a1a7205ac3c518f502764e885b30cde2b0a04cc42502ba459c45691fb037e1eec3da87bd0ed620743e58771213a14ac1b081910d3e123424782870512027404c863708d22272057c3430af102b616689da815718c41aa8c8881530d5464040a587061abc4cc40a391b639da050c5530865022e83290251bba41747f1845f10e1021e8338f091bc239ac830816f20d501f61888d3680f73ea42e840758aa2143a033c4cb210501864138dce802b0d5c00a405f8d8a0cd202dc2d3140e29841068aa480af0d0c332806c802b005400340538b662b9c48a85b315ce1c7423b8adc80a316cc38e8ace803b00bc00e8091001a08ba027c38f220a15c2025cdd704ba407a024d1851bad011e1fc82e8802b00542b7403f8602137c18087f1058e34f440a803e80831e643a8403f8fe234f418082011a7a005c01f8683008d00fe3f88d3d0602010401f80170fa21a0c67d81f2808f011c0248dfd04d23ee2024c27704d6368a023d03b1b9a09c47cd40418602005c5e892010b52092c3f88d3d058e080434081f2807f023401186530f71008e012808d1892000c4534017802e100c285840d19fa2a5200bc301182100568df884880273b148478f1f20ee42547bb8e772126072c2c4804e800f011c011804b1faa001c74e80491b5200fc02380151eba004c7e98cd119a60e6c25484011fb201047bd80170e7e19cc03d82a71c961e440d2805b074a208419c845a802f001c74e804b1faa12a40248da900263f4c1cd8047007e10047ec80411ef600547ae80cf0e6a293c1dc8443088a392c5578185032a005c41b404b87fe011a024c403008f3f4400a8f5d1dc6011c02484cd028a3f52024cee300263f4c7e891a7000e3a7407980cf0fde42fc68c85e924223f5c7978fcd011e1d4a023cee31fa2004c7e980071d3a36a401f8049008e469a024cee31fa2130c26884cd1fae3f5400a85951eb9011e3f787f3217e1d1c2f69134802b00540e080131fa6001c74e80491f9e01340258047082a0ffc6d48fd101ae04ac8f08776809f111442c404b802a013c0258da9080610547e884c91fa9012e05b80071d3a01247e7804d002a012c095873d00a202fc7e84051800e3a741ff80871fa9013e05b804f1b52001c74e80491f9e01340098fd3002a1184095873d0e8645543a0885b1fa20ffc7ea85891735013e0098fd300923f3c1cd8015000e3a7420184151fa20fac7ea404ba17e1d0c05b80071d3a01247e7804d0255012603a804b002a07040038e9d0b12012401f805e8097001c74e8185031a013a011c3f71f9d005600a8046802f03d479740159fae10240038e9d019e3f3c20a84131b523f6401280cd03ae3cbc77181870115004e00a83ff0096392c0118f5d000e3a740c680171f9e013400a80610886004c0298da8809711440118f5d002a0ffc0304023802a0ffc7e880171f9e001c74e80cf018a1d247eb89011e5e3b8c26880f51a3209fc3b74017881200560258015002e0ff47e74017802e061400a83a700fa3cbc0118fd7038e001c74e80f500ce392c7ea88370ebe015c0b1852308a210e200bc0671c96012c02880cf1a3900560338e4b009601440678d1d00463f5c7ea8fd10096001c74e807d1e5e03d40c28015002d012e0118fd700fa3cbc0338e4b1faa033c6688cd31b52028406c80d71f823d7422880a31fa202940c281a7034a012c43b921c814b13240038e9d242e1fc47e784a9025e1942011c0671c9611440038e9d00fa3cbc07a80671c963f5406780a51f9e02a405780ad01ba06140118da9106e09e421c875f016a148c42540a9800e3a7403e8f2f00ce392c06780a90046014421c8da90a461a3c0628f5c815302947e780071d3a01f479780f500ce392c7ea80cf0156061441b875f00ae011c7ae81a7015210f4291816303863b8a054c37919a2400a052c0671c96033c6688c250e5a2e344ae83792005021607a8187021a0fd203ec0671c96033c6688cd308a202147eb807d030a241405589591b52028401180d901ae10ec7e08f5d0c920a8c2cd8d2680fb029429e8cd319a2033c0338e4b010a3f5c2288fd500fa22440e78905242e3d746d482031f9d02966698cd1019e019c72580851fae11447ea80071d3a469422a90cb087206547e78fd1072e0fac7ae408588a2)) (q (ReplayFast.packedGroup 6 0x194c072807b00562f4404d813301f2030426f40f982f2183a078c0e5173a0f14329810b0ba1005635e80152301039e23b834d014a157200ac6bd0b521abc37e86c50752005202bc68907161fc41268160802b16a41b886bd0d122ee435780e50ca61a7416b846f0f8e1fc402b9097002902061b8808103de24341c5836681cb11dc72940e18e362dd206fc5ab05f6046a065c88f11b103061b886fd108211dc2ae40bf85c23d9205ad06d0b123da2058c631199102be2d8867d0bce0ffc8464099809e4372049c82101c230942eb40698ad2244202ac15f0e51014e0af80f88083057c44e40238b52188c0118ced17123042011c62300a6008c1e986e10d8a16a406585b30082150c21785cd0fda10243ee40538b661b840208543085e0f14011802507a61dec2d486c507f21f74034891c8083008c01286230b521b143708eed1182084469e86ff00820fe41fe87dd0ec2091c049404182be008c01288c104221bfc1e286c50b5204c43cc877b0e16188c69e9201022e230c5c487f115b61b842d980cb0ec20e8c081909f017e10fc86180b102e201044528a4714ce252c2138a57013228b2020c3b30b66226c749820d02b9008e3118adb0b521b1437085b31a1e1fc402080cb015e014c7768b891182084409888c3022e48041e2870b00461d843bd87990206427c05f84a121863aac058843f02e2402c4684053815e188c2d48041229a16cc8258adb0bb201546ea8053171a41448eb87f30e8e02d404686731cc902d62d986230082412c2ec80af15b6014c5c6905123ae1fbc85f83d3078a16a40658d0f0d8a1d8405a879880a716a46768052815f02bc020c5a90082191407240418b66188c3f8804115b6440c82885f30c462b6c2d485bd07fe100c1fb866b1baa39145ce8ced2092406c7328ce9088a1e4447c87d10f5501063f886230b66343c56d85a90dc23374183804122060ffc1fb866b1c8a2e74676887f203631fc69a8a6680830fc42d486230bf22b6c3628645166e18e403d8041073e432a05ac5b3063e03c40818f010cfe3d0a057c6230b52032c56d86c50dc2191459b807b016a1ba41d1816e815b2dfc0568a42815308842eb40538dc21a142fb405191ee23ec25e404f80a60d2407385b3068601440cb804f0c7a1b64637819a809f01442d98249032e0dd42d980510686013c70f80a900a600840fd80af0646136414a819706ea0ddc40140af80a207ec0cb837500420ddc1a185b3009e02a405780c110063182060c19706ea06445db40af8152401c1338f888153065c02881910b660d0c8828249004200bc01b80a9062901460cb80510b660e3c1b7818e80a306440288ec70686037c4c580530182218c0c981950b6602740a88411015e0c8419188851cf612a477340af80a60d0c06f80c102a2065409a8407015e064c120835b0d661384314810f08220274431813b1dca3a7c7ee84cd09522cba09dc0530476246209ac10f032a0d0c06f80c102a210440c9809d1316014c431819105b6066409a813b04b60c9477a413b85b63f0c74f8fdd09521b2209ac19100a60c8419181a1059a3b82087c34301be262c0c9819100a631bc359835b021e0c840d0871b0349043e0c8834301be064c63786b306b60b6c02980c102a2065420380af18e2104404e8863021e227c2028b2e821f064412d8829099a3b9206fc0df032204dc856810e8183037c09d819101be051408782db06ea014c1a180c1063a0a842cc8f2281cf06445fe40df832a064406f862f1821037e0c9819102b2014c0ca83430a42054c20380af10c618a407381070c06064402880df150a2dcc04e85a3167204d44588b48826b1314274813516c611ac59440df80a606541a1852102a6101c05788630c52039c08386030e36037c47a8b75013a08ec2d18b3d034a068c0cf8b4d098a13a409a8b6708d62cb20d2c19100a60b6c52182cd1dc20c8c7e1419f8db6126c270405f8932017a087c053021e0c94191819e8347068c1ba831504321e020d1c375043e306a0d0c49f16fd067e6d582731f85066e0c88f22833309b451c419780a2064476341958962064e608819188ee43441a187a0831f16cc2b5838e80a7063c3f88052831f16cc1a18521100a2b2c2d981258e362b3a028c34b00a102a61ba82da813b146405481250d621acc25e870d160d01460c7809d068a014204ec34505fe16cc1a1809d159e147c85785b30c6221f20c7c5b3068a2b320c6cb5b0e3a2d3a0c5c42105a106261aa90ae81eb0dd41aa80f4830b440421d41818302097413b8ffe830322d481b417d9b6a37bc2f08dfc82e32a0c5458953153629d41428a1c82c308fc665856e82bf23cc46f84771cf223aa091c6d90c4229aa076c3550175020e3bc836a803b27cc330812301da020c00e86e309221b1c0f483ef0fc616ea091c66107ee217428190e30002124453684bb02461c2415640ed810603b461185af09221b8c31a83cf09fe272427587d3019223c2076c7010a4d020e076808308820bd431a862711e103b6871808305ee0bac35c86e300021244363850309da202c25d80ed0e120aca041c2f505d61ae4000815f0582030c0418d3307d9057e1e882f505ee189c0b08038803b057c17a82f7003a05c40488039074e19820b8c64902be1af431f401d824600741e8880a82df10e431f401d82be) (q (ReplayFast.packedGroup 6 0xfc0874077914222344428913158e1adc274860920ea3b0c0588076821f007c38181ad185e00744b5410b882e3a02082caf5065a2ba2081c60913a103f632782c881f30aac29b890481eb241409340f18fe215ba073c7f111d103963f888c481bf1fc427840238fe227f200cc0190045033e249805e80ef01dc78c40c588e206c2061c53f00bd03064a8805e8173017c529856313f502c618f8885076a0c7c44a8b2c80ef3dd403b8e74815f0df48c086b68157331402f40a981520b344b740a9921e24f2036c709117d00560368f21018202a45a480ab168602bc53c80b106f627345a68abf168a02e451a80150f860ebc57682ed06de226205cc0a9169203040578a7901622afc4e6837b168a08ec07a40af81522d2405580af088e0302055c0ab0181005641a820f189a00545a240af81722732036c04f1399005600a883518be2d1c1f38b4d015e1c645a54015802a29e4301861500da2d2a00ac0c316961b6400a861313322d2200ac04f042620d462f8327168e28d40aa80151691030e0278213106a185462f8327168e28d40aa8704817302e4060c7f1169502e60898b451686084c02780b900be0304027810715b202fc084896303da32cc6628abf111a1edc57640b9968a2d0c05c80bf0a22030c0838d1108fe1b7c19e8abe81872d0c0898213009e03061198b4481732d1424186df19662afa055c00107cd02a638d8b4c804f009c65040a7804e1c1a052c0271a05028601391ea8137009c64c4093804e2b4a045c0270e1d01f6235807c810f0e3c00f888d11422b1c2b08cca80fb203c2e08f2280f7009c4d1406980d202b2036c6d9126501764cb86bf21c620ec02e891715ed017e0c684771445015e01380a0802b084c00a40478b4608d201ac7f109f5009e361887b1821006600c86670cb62fea011cbed0cba2fba00cc6f117e900560278610801b0b6c7c6400ba11642442928f52800318ac740862b060200340528001001611dc325800f0032215434480b6801718ac740862b0c960c04006824f001600048a28393225e1b9c2de868b014a14843d089990126006456483550d661abc42a90fb0e5601ec2e786890f7e1d84206801f002a22345638ccb17e2008c013802d899215ca00acac921f647f400d83650e1a0052013c5db014605f4187816480472ef4011871713b61c5c0a084cb1699008e7378df11fea1c54843401f829e2d1400ec0cb0d41005e088812111aa25ea005c0ab0c56192c34e8e81001a002c3444015959219a439586b119ed002e31580010c961a74740800d0016187442a8d3d0c36429421a872b081a17c400c86950a4219a4857814d004e01f2005c62b1d02002c006c0470bcd002e3158e81071e192c34e846d02ea215434440018002039435790968003039432985d100160a7434e8b9d081a00041fb83790e1a003400a8bd108ee02941a6840908f6179c334824b0c3a1ac436e8133071e008c00c8545036a015c00b400b909a194c0728b9d0ba20884006801d003e1bec362854d212e0abc099838f00321ac423b8409081a11ec011854710aa002a011c0fb105d007e32980e5003a425c07386a6803b003423b80e5173a007474083010ca6470c004857d071e00642908023003e00d401687d480af0e3c02b82cf00be13a44e5405f811641aa02bc913110a13a438e818103662d6c6fb85251b0900d60728b9d078a179c1c7865300f600545e881330fda02349178183018a1034043888d09d2221200fc0c9003d008e59b87d5003f05a4099401d8966265a00ac0e508ee194c00680150ba2088400e401581ca194c00a8c8506ea088405380a9242e320a00ac0e50d5e199423b800d06a602e2006c0e50d8a2b4c00686af0b5619941aa8014801b039432985d1173a088400a8b3701be114c006401d909a02e200bc4771e41002e00a80e517a2194c3628017003e03240ec801d0af642d4005830100da008c3f888a906ae09240039045006a16a403d8504806b1a242b785dd208d008e362841f0ec616a4125401d802a039400f81d70192007400b84770ca615f437d84df170a41ec2978133020a041c74087a101720d0c789871d1efe3d242568b4c803f11dc2c1801708ee007c2c086fb00bd007e0728015002e2f4426f86db0cca092c11e83910681007607284770ca61c34000801f2402175c35d801c803f0394329829d0d3a007c2d48688803f0394000870d08ee2e743ad81b501ca000400f822317a211dc1cf857c803f11dc000803e803b1d6c0da40178ca6039435e85d1002a2f4423b801f005a030c064803f05fa160439b801d0a9e09bc067801704e9007e011801f006a1af4329813301fa103a01ac6b313320b0c1ab401f83a611dc2c14015802a0dc40728bd108ee008c231857d007e04cc00f80350ea60da201fc0c90b05008e23b80e50602434200ac6fd01ca2f4432986c5002a008c04d82f3083e1aec4634023802a039401f801504460dc40728bd10d8a226435e8b9d078a226435e86b3051610c43c340158ca6039400a807b173a17441b88bd1078a015c3c3824b220a2714011405781ca00545ce805709be1b6448d83f90bf9015e0728015173a0f14329807b06e2015c44981330ef22ea202bc0e5002a2e741e291890706194c03d802b17a211dc07880f903060e4c3eb80c100ad03e600a91890706) (ReplayFast.packedGroup 6 0xb6434e412790a21a22090c6b70c12244a034c2db1f3201a47db411b917218c40724017802e22e207bcf130e3a2d7c56180f713a103ce07288b9001612e400b814c801712ec386870912420cfc25f8cb104c6002c84c82b0801722e408d811704c6019c386870901ce002c2f38437024203f443086970d3619a464d86dd006e238409c81270d4604fc09880f302cd04c67c7860910ae095c2c487111e2603dc56f4127a1b2276a090c09d1171046e45c811704c61c3438490af242a0ad404e85ee822f0d3445c4113926a084c4b44091811e0242088c1d90145043e35f88970a52430a086c517092a125c352871e8187033c06140e980ce033c074410ba41a0352066c1090199040e06780670a2e02e425d83c301d303a407840f9839e054a079cb450ad21f6a078c43b011903a607d843b02f5039e45c86db0a02142424885c309c20fec2208f2281cb154479140db867a22e2048c09101190356051859e819b120425740b18c0622e405880cb8db2141a061c067018502c6065802301ce0f3c4434023819603c4058871d079e221c3048022819702c406580cd0e3a040c5af40cd81962dd430489da8197032c00080b11f1d032e0588f228173033c03384bc81630f3c23b80b1043a2da4306871b140d02c6058860501c102c65b9860913ad028e29185848133148c21e405f8a82017a046c54500bd02160bb805e80ff15d402f407782e6017a035c54f00bd019e2a5805e80c7152402f40618df6017a02ec04f222d0166647805c809b1b5404c4045809e135a020c04f04f500fe027913e806301644ac402b809e09f200fc04f00c100760278c62802f105c180808d0062105400b83010029005e08580e90602023400b824f003a007c23b802b007e1d4c01685df1dca13347f1402da0d61334784402b808a177c1878f1d099a424200fc017003a042c201801f20c241fc788847500cd007e0748001081a042c04684030602005c12790af027a007400f869700160094015814f06060e3c3d28359019a075423b802d20fa3fbc75c8f6d1e1e3d2c15c80db030e1f7c2b6856513fd00b61aa8229005a132c76e8ed30b120c5a016cebb1ede41c47a684a9009a0212015c6690d6212fc3a9905d20ae3abc25489ca803f1a5c23b801f004a00b43a9840504be3f7a00fd06120fe3c440078066803b11b4000840d02160234201824f215e04f4334801f08ee0df4180869700160374072802b008218242ef86b7003a011666684d109923baa020c3e107c601ac35884bf061e018c81b8f191ffe3b0c73a82bb039208dc079804501aa0102031c37d099a3c3473f8f1d1c5212a400e90b900c500ae35884bf005601dc83f8ebd09523d2203bc37d0c121adc00e802d8606097c0fb8ff0805741cc7f5825f2055007e23b810b12260df407490af027a103433486b1097e1abc35986ad0d220c04046800b003a11b4489837d0002007c5dc8367011603e42ae81770199007e489837d06de050c00f802b21b2016c50889dd13fe281c0c589e88057191c066401f86de1a240ed815702ee214402f841b091214b440f8f8f1e26168c36b89b4803b1acc2c181d706d9005e180808d0806002c085807f082a19a43598477002e00741278015003e332c2c188d3228a1f3a00fc02b005a007c5de402d8bb60c3a015c02d177a132c840401d871e244c127801c802f002c23680dd0cd21ac4206847701d242bc09e84bf06020234201810b000203940c48229028622ec00b838f00ee182435b80b10b06451412780cb1215005e00086b31772234c1278ccb00560bc4304801680571ac4066914502ee19342a0401781460d1c66586b1019a451405b864d0c8600ac3d480170172027c2c58b2081cb42bc1aa80e9215e04f420686690d6212fc18084030016042c0008229028606b407c838f00ee182435b80150fee053a03bc38f00ee3c24759906120d6416c7b484a901c901de35b84d911422214446820f00ed03e6047816b019902362f381490eb901fe180803188ee2d14005840d000211b420a89990f421ac409e8355097e00c411482e107e62c945af84e9076a3e9a03bc4e91f6900c60008b688017105c180841508da002a00fc1f70996177483f400b8216105c85786690d660d540058371177211dc03f88d3003e00c41c981d5010500c620b86690d5e100c206800111c20ec401580f922fd007e1b886b306c9002e20b8415215e04f420686690d6212fc085864f0bce093c201846d0a1211dc1c782930002050c1aa800b0062238404680f90d3a007c043875900ee017c0ed816d120903e634b80f8811b100c2068417082a19a400583b1215e04f435884bf0002050c23b86ad0bce11b4284810b071e0a4c2c1857d03ae14c422e890500ee10a2005c417082a42bc1aa81430cd211dc20686b1027a12fc08585e7080611b4284838f05260004046800b01fa01dc1bc80b10b06075c214400b882e193c20a90af00fe04f420686690d6212fc356810b0bce100c236850908ee0e3c0008905084611748e185fb033a017c2be800b0163053c00a400b914222344428913158e1adc27486090015023620b8415215e050c33480e9027a1ab4201846d0a1211dc085838f0c9e103434b80b1011a241415188210faa11748e1810d0afa410a058c6690d6212fc2f3824f071e0a4c0008077003e)))) (q (q (ReplayFast.packedGroup 6 0x1f220a9c66313a600044eb40cb801603e425e840b02a5011e06580468307032c8ce4101819604020c0c0cb0bfd05ee065866c82f3032c632416f819628920b6c0cb06bd058e06591d08297032c4004055819601520a3c0cb2389051606591fa800f0514003413d827a001a0a1c143000d04ee09d80068283032c182413981960c2a093c311000d0456065832881ff032c19540fd824e001a07cc139000d020e0998007028e020a069c0ff000d03460868517166502f6003810d01fe039411e8c9a806b00c401a803d800e04c40058411119900d60728117045200c403e80f901a604c4251887f007a3a1418b8f951b2e00d43a087430816213c7c880791ead00f60728059026201f44ac8117007a034a018c00701a604c40728117017a01640b48031027a00f638d803c817b039408b822900fa03e406981310016128c43f8e85062e3e5401d8035004a1d0407e8743004202f408a8d9715aa0fdc71e8f9101a2491208ac0070262002c1fe88cc817b03e40698e8501ca045c18b803b000e04c400580bd0162106207cc72301a7001c07280f3176e275c07f8acb129a1eec3b280ed022e2dcc6268b6c81970d0c003c081000d01ae0868f22809f0dc459a404980d605b2014c71d1585005e3918b6c800f00a400b8007028204ac114841702de05e4024818113ae093c12a404b871a058a024c007182e0502014c71b0095001e0b78179000d007e00584bc800f001c0278852800f061c0bc818101a6007c34382df000e05e44294007800e052c43280cb030601240148b4504ba0e1a00fc01f02f20604343401f803e10040a040cb802e1e4412a812b11c1007e0698181003e0dc45d9818701960454359836701f21cca00fc179000e012c0bd814b1dfa463c81e801f2081061e20b814082f72b1c489823b10f9034e0b78181049d012e0c0801701a6276c0b7824f000e05ec5ba4049800e012c02485e1196d060609a8114819705e4791403398da2a22017c037004200bc3bc80330712032c1b2417d8016039c0c1882d092a12ea0bdc23b159d016602c88b88247048c45c4001800222e20bcc805117104be09788b882ef29ac45c417585f222e20b9c909117105c61e088b882df333c45c416d88ba22e20b4c6a91171059e27a88b882cb2fe445c4161a2da22e20afca55117105764cc88b882af264c45c41558a1222e20a9c4b31171054657b88b8829730dc45c4149959222e20a2cc551171050685788b8827f19a445c413b8dd622e209bc6dd117104d636c88b8826718a445c412b8c5e22e2093c6ed1171045632f88b88207144445c40ff86a622e2078c61317e503a618088b881b703fc45c40cb8e16219a050c12b17aa4862028c8b90a32002c1b8865307aa1954028802104360282053c0cb1171020e11388b8801b049c00688b901ca03a40988067019e02444ed807d01fa04cc053808302060cbc19e88b900ce033c25d80b9020e03fc12780db0c621a1a06dc38f0766013c16780b10d6e2b1c02380f28107019c067872709760f0c0488083010a1e7c06d8392814f02e408a8067019e1c9c25d88b900ce033c04880fd00c203c419780a70d66264c33b8686814f22e41978389014e1b6436e824f0d0e081414e884081e322e403380cf01220f0c03e80e7020603c45c68779230202140618393196606d2099c8b900ce033c25d80b9082204f4857411b9172019c06784bb0786039c09740e99172146403380cf0122014445c8067019e12ec1e491ff0e4e02e4329800117a2086c31080a101d21a1c19740a186e20ab2006c8b9069a049c07288b900ce033c09884bb00fa323405c809100c2016c114800d026603f401e89990bce1acc35780a1040900f6114805b00fa039c25180ad05b6046c71e8edb1b2e034401e812b0e861d0490c80350996161c6108f96826704f4006c8b913b6013c40280ad001904c628c88b8824f22e40678996823708a402d80ad05b63e52086c51f117103f6086844881e743cc76340ed8cee22e203dc06300f5039645c8355002d02ee1188a00813b1b343678b44810f0b941718ab88033084c00c407780ee463200bc0171e461e8445c40818a4222e202fcbc718022fdc3128c0a8053359c6e88049003f13345a24017803e0df470f88b90102005c52a8d2d0a36201400f8913158e013c003823b1101007e45c86f7082e22e404387a10102005c63786d91a5a1abc356802900be03940278007003e0a8416d8687053a431c31d809880bf22e463786b10a3e018c05d81511c3e232c2cb805e805322e404e88b9010e1e84040801718de1b6469686b30d5a147c0278007207e007c15082db1c3e054c014835b1196164479f806281cb22e404ec7a110a5021e45c8081071e0dbc63786b31131020645c851b1615005e45c851b06620dd40a58ccf0ae20e3c402808105b6197c3598319010e005c4294087917204dc076408185b615c448986b709b2013c1078f8d059a0a3a00bc04f1b9e3e741349016801722e408d86690d62005c005870d013a039400086dd0db2093c07380670aa21acc2ac921708f60fdc07e869701e610dc0408086802f22e408d809d01ca000411480670ab215441f9855712b2039c21b8017024e106405880731f6a3edc7238fab1b423ec42648164824f22e4072811b08f619a436c86af00ce155c384877f024e) (ReplayFast.packedGroup 6 0x3e64016802f0062038c078401d800a02fc00f8b7113b6006c00f816102ee04d4018801d004e0b8c10986131916017a018cbcb180a2fec24086de803b00140bb813502c2007c00d82e313b602fc018816302121eec3b28033003a2f2c60282bf17f5007609a82e316e200745ba40338d3e12045e08c5b179500c64c2898d003a262200fc005003601ac00f86531e4605840bb81490d5a1abc10380eb173a02fc1d9816f0f7a1df400a80cd12e500be0028ba70c1a2e8a016ca690c1a299200fcf230246276c00d8b7f176e038c5ba401b81a62b3a008c07712dd003e0b08014801b24c401d400b817e001601980a70066002c0068103007a059435985510e4e167c00280e5005a11dc23c8031018a0dc4403913b0701002e01e800b026204f400f400b8066145c005803d027e12ec00780730d5e004400d8851002200cc28b800b027e04dc00d800501261acc3448899006622ea00dc517006604fc359813700fa001460f804f0069004601e8517001612ec1e18033027e04dc25e872700fa003c002808f01f600e40088c1f08fa478c5b091fc8023145c005803d097612f407d8033027e003c03986af0d660014049815b23c6214434488bb112d003e01e8033000a039c0338091001e030406180850022145c03e8419078604fc04a8185026e1f5423e8b61005d003e01e8067012200cc00280e700860234008800f0a2e106439383c30035010e00280e7010a160a01ec0330d6204c409f4033807a03f4005813b000a057401a83710066043c46e4033823e2e1c065814c805b001437e8001006a01c4028400581a60014006c13101f2002c06584c0800b00142c380e7005a10dc38e800c805b145c0058005071e039c016803300b223740678561002900ce016800501ce22342b08052805b145c00580ed022e00141c78043019e02e425d8107076600b435b8ac701ca00cc0908046808703b408b8005071e039c016888d0d6e2b1c24480e50da600cc090891304262bfc38e8086805b145c2c384a320d23d9c03a8ddf01ae01642059059008600b40504059801604fc02c86b1016212ea03ac5170016105c2068bab027d016605a906a80a7159c0064005800a2284081811701da1adc5638053027e05a4358810713920ecc05880e50066011e023891280a7001408b86b701ce22340768ac70da622842a8805308ee040c03f86030816237420b84c1122611fc06780d5018e093c24e8207024e2bfc01980870e362032029c0051142040c2a880cb01f21302002c0ed071e014c04180e7089e171c23c85170016102c26088dd019e105c200807d094603e403a805901aa14e4121824f018e1a1c04b80df00f21e5c7658ed11e063bd40028f0a812f310448f893680f3037c409874101661d0c2f48d7f0b3e14e479280791e89020e28b800b094604fc35889b3097603e4058840d20d63c246f08f6901be035c0de8813014202cc8c34053871e014c016c07d0a2e039c0168401089e30840a7402d8a2e002c09f86b109760fdc058802c80a70e3c03f80530162102c081802d805a4182029c1030aa20e3c029859f00fe157c07384ab124211fc35880cf092a04fc06a860301924854076811708d611dc20b8687049e040c08380590d4a00d419780831532025c0a2816d0f6a1bbc4af4097953204a42d38097040e12744df409782721eec3da8765012e2c04558408381ca03ca03fc10301ce0fdc09784951241014e08180830b2e05f40a74045826a057201fc47701ed00a60698aca8047034c0118663159611dc014402381ca008c33190f31509008e011803f0cc6011436f80b6808b008c07e803f05c611fc02280bf001612f425d81070766034441e87890281011623f8023027603f4022803f0cce198c32c84810906005402983df09b601fc08d40d18c063392029c6030b460b8c36680d10bca210c39d8115089e014a068c23b016f113c4eb40238046177407480d1007e008c2ee85e1016e1b3417180e9002a20442d192130f6a05e4083912d07661c4426984e7095205cc05f411b82aa3c8a082c12d02dd02de01185dd007e1b3417185a310be11fc875823b02f2041c05b80bf22ca436205bd0eb05c61b342d1885f02f2129c25288088047011401f85a305c6199c33186cd0cb2008c05b837d06fe014c0aa846d01a2484c4198105017e055c358811a820b17641968105164e144c518411b8a2e002c3c984ba81a300542448481017e145c08d80d120fe131c78840d1899e131478c40b78d9a04543e187c510be1da42f280e9002a1c742678481098a034478c4023807e168c17186cd016e04543e1885f08fe008c05f848101d20052011c5d90a2e002c01140b78bb600fc30480450b460b8c33386630d9a176432c871700a602dc05f85170016055c3588023804612ea05bc155002a120442f881109a613a423b89d080a70df45bb8a3f0a260682022c03f05c61b340a582150f761ed43b287c1160217743898114807f199c3318659007e0a4c0228b6d16d6113c32180b6808b198c333800116ee19648d0403f8cce198c338865902a600fc00091a116ed00fe18f823b05c61b342ec8b6b14760cbc126818715e61adc02281010f8643ac3e6816f007e06241ae91f904120a340e1917f0f461684029885e831328ec5b5831f030e0e3c35b8ee4830f144c8bf83930d7a)) (q (ReplayFast.packedGroup 5 0x4362007c0ef107e10b2006c0010256000a004c0610091000e00d871b01ca3b1c00280bf001a00a4001800913ae2d8c0b08177002a04d424086df16e5003638e801a80073c8c00980290006039487d822913ae006c06981231a5a0034384870b0c8a173434080bd028604f406e81b7165225bc51f8b73013e008c299400d800a034c00180e50452048c69681770d5e00a443f85cf0766003c00680bf0902001405f8a8502f625ba006c9d701a6026c206838f051e0b3a004c029003200340048b6d01a6275c001820702de1ed43e08b73009a0a3c00d802316521eec3b586530bc62ddc365807b1e4500260068005001202fc4eb801b01a6056479180e90246015c565896f013a2dcc14781090239002600481588007006c38d8011003e000a008c011003304d40bb8f22802300640ac800513ae0394008801b01a634f405f8a8515962dcc5bb82e30da201342d381750f86448400a40118006006c010871b0021006638d801a802300641be80d3051e2db40088b7302463c8a008c0051a7a2ddc0698acb017e009400d80230b4e02040ba816705360f4c1e2801507662ca43bc848102f60d4400840218006006c38d801f93ae182400ec08101b62dca00cc0e5134e0394542860d0102036c540400381ca000c763400d81ca3b1a001c8530006006c069800d0e360a3a006c00306fa3c8c0bb86b3026a0584069800d0362015c65a824f0032007400f909902fd007e0868143120a082c036859e803b075c399401982a201dc0b580a2801b00747918177026a058408680d310fe11ac00c8143027a037440b800c803300140bf824d004200dc1ee8c9a801b00747918177026a034c09e824f000a21fc0bb8135001a02fc0848ea11d36094c754400d81a60394089800d01523e12001c003002711ac7914003803a3c8c4298177026a000c0d880131f4600644378fe704a6409c06388ec8033034c127401381ca05dc09a8161021a034c1c782df06e223240a1813d0026042c05581ea80271c242aa80f4800705dc357813501a621fc4648143027a037400980190006007c34387090c75007e069838f028605dc35786b3026a0584086859f0d0e076459a88450c81006643f8fa3204e084c0fe401381a605dc09a887f1192037409e81430d5a1a0432b80130116000c7d1801920dd000e43f80d3071e0d8c1b980bb000624fa009c177026a21fc06988c901ba1a04206813d028605840868063003e044404c80690032004a00fc01b01ca3e8c38d804a803b3c8c0bb86af026a0434069920102e221fc20688c910a5006e0728ec71e46007c00d89db01ca05840bb8135003a21fc056822900b6) (q (ReplayFast.packedGroup 4 0x437e80070d6e093c66a4001800a02fc004800d0016003c000801116ba13a400a8155002d004605281588013003c000801300160034562823b0bb20564040800908ee05545b8824f16ba10dc2b18ffc800300340058b71000a002c0798013000202fc4b48109001e1b5411d810100de0c7c0ae86b3015d000600580110002034c44040138016004a007c00b0026003c07980190036034c00f895501c625ba00fc0050036034c079820d0032000c301800b017e042409c87bb0f3a00340fe805d04762b1200dcbb7003300140aa800f01a603cc0058001017e2b144b480150212060c23b8b5c801f034c00c8bb7001e276c0798019159e038c5bf4019801e002c0008b70801f002c007801390a600044e9400f801e004c00080d310f9004e005800f0023034c562400f8046002c2ec80f3063e08ec007837f001a28ec1148af307e6038c1278b6d1f0e3e3c348809a801f1c6c02687c321d6253451d8001147d002e00580d3001e2b3c00885d9007d00460078029024a003e079800f13b6168c3048213020a1b7c2408485090e08ec10986090daa0b8c2d183b7094e046401581810f6a01943cd87c3107e0104026814701fe0154216890701b245bc0e481f908ce0222007c0f30046004430482130dbe10b400784a7030220fa008c85308ee) (ReplayFast.packedGroup 1 0x7280050d16000c000813301c10016000801d000a01140008918800b00040af847716e50006069800d0026002c2ec8ac50476)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35571 : (runProg 6 (evenMask 217) (s35571,get4 s35571 0) p35571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h32 h64 h75 h76 h84 h85 h87 h96 h100 h103 h104 h127
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s35571 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3674,Z7630,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z5178 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5865 u127 127),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2665,Z6885,Z2665,Z2665⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4136 u84 84),Z7829,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1027,(R (R Z5347 u32 32) u96 96),Z1027,Z1027⟩,⟨(R u57 Z2086 57),(R Z6228 u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7055,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4616,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,Z5538,Z1302,Z1302⟩,⟨Z2271,Z6524,Z2271,Z2271⟩,⟨(R u126 Z3198 126),(R Z7255 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z650,(R Z5041 u127 127),Z650,Z650⟩,⟨Z1568,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1568,Z1568⟩,⟨(R (R Z2451 u103 103) u127 127),Z6772,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3469,Z7497,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3738,Z7697,(R u65 Z22 65)⟩,⟨Z908,(R (R Z5209 u32 32) u96 96),Z908,Z908⟩,⟨Z1876,Z5988,Z1876,Z1876⟩,⟨Z2694,(R Z6903 u75 75),Z2694,Z2694⟩⟩,⟨⟨Z268,Z4236,Z268,Z268⟩,⟨Z1115,Z5401,Z1115,Z1115⟩,⟨(R u121 Z2128 121),Z6296,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),Z7105,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4707 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1346,(R (R Z5601 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6608,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7294,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z690,(R Z5070 u84 84),Z690,Z690⟩,⟨(R u65 Z1692 65),Z5781,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6804,Z2507,Z2507⟩,⟨Z3519,Z7532,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,Z7737,(R u1 Z38 1)⟩,⟨Z941,(R (R Z5245 u32 32) u96 96),Z941,Z941⟩,⟨(R Z1923 u103 103),Z6060,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z2771 u85 85),Z6952,(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4372 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R Z5435 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,Z6368,Z2188,Z2188⟩,⟨(R u121 Z2964 121),Z7167,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4927,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1393 u75 75),(R (R Z5618 u32 32) u96 96),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2344,Z6712,Z2344,Z2344⟩,⟨Z3353,Z7358,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R Z5106 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1739 100),(R Z5806 u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6829,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3572,Z7578,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,Z7780,(R u65 Z70 65)⟩,⟨Z978,(R Z5302 u127 127),Z978,Z978⟩,⟨(R u7 Z1992 7),Z6148,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2829,Z6990,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4448 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z5499,Z1235,Z1235⟩,⟨(R Z2239 u75 75),Z6448,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u121 Z3059 121),(R Z7216 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z620,(R (R Z4981 u32 32) u96 96),Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5634 u32 32) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,(R Z6751 u75 75),Z2402,Z2402⟩,⟨Z3413,(R Z7430 u85 85),Z3413,Z3413⟩⟩,⟨⟨(R Z780 u12 12),(R Z5150 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1779,Z5839,Z1779,Z1779⟩,⟨Z2632,Z6854,Z2632,Z2632⟩,⟨Z3632,Z7599,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3708,(R Z7641 u85 85),(R u1 Z10 1)⟩,⟨Z866,(R Z5183 u84 84),Z866,Z866⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5869,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2670,(R Z6889 u85 85),Z2670,Z2670⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4172 u84 84),Z7837,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1041,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1041,Z1041⟩,⟨(R u57 Z2095 57),Z6244,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z7066,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z459,Z4636,Z459,Z459⟩,⟨(R (R Z1313 u30 30) u58 58),Z5561,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u100 Z2276 100),Z6544,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3207 126),(R Z7263 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z654,(R Z5050 u127 127),Z654,Z654⟩,⟨Z1579,Z5734,Z1579,Z1579⟩,⟨Z2461,Z6779,Z2461,Z2461⟩,⟨Z3477,(R Z7503 u85 85),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3753,Z7704,(R u65 Z26 65)⟩,⟨(R Z912 u84 84),Z5227,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1888,Z6008,Z1888,Z1888⟩,⟨(R u100 Z2700 100),(R Z6915 u75 75),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z294,(R (R Z4264 u32 32) u96 96),Z294,Z294⟩,⟨Z1121,(R Z5414 u127 127),Z1121,Z1121⟩,⟨Z2151,Z6312,Z2151,Z2151⟩,⟨(R u121 Z2950 121),Z7126,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z491,(R Z4720 u127 127),Z491,Z491⟩,⟨Z1363,(R (R Z5605 u32 32) u96 96),Z1363,Z1363⟩,⟨(R (R Z2318 u46 46) u61 61),Z6640,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3319,Z7305,Z3319,Z3319⟩⟩,⟨⟨Z695,(R Z5079 u84 84),Z695,Z695⟩,⟨(R u65 Z1700 65),(R Z5788 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z6808,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3525,Z7543,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,Z7746,(R u1 Z42 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5267 u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6092,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z6960,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4404,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R Z5439 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z6396,Z2194,Z2194⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7175 u75 75),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4932,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1403,(R (R Z5622 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u126 Z2377 126),Z6718,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,Z7367,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5114 u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z5814,Z1746,Z1746⟩,⟨(R (R Z2586 u54 54) u58 58),Z6836,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3581,Z7585,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,Z7791,(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R Z5311 u127 127),Z982,Z982⟩,⟨(R u7 Z1997 7),(R Z6176 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2837,Z7005,Z2837,Z2837⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4458 u32 32) u96 96),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1248 57),(R (R Z5510 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z6464 u85 85),Z2243,Z2243⟩,⟨Z3091,(R Z7220 u75 75),Z3091,Z3091⟩⟩,⟨⟨Z626,(R (R Z4985 u32 32) u96 96),Z626,Z626⟩,⟨(R Z1497 u85 85),(R (R Z5638 u32 32) u96 96),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2413,(R Z6755 u75 75),Z2413,Z2413⟩,⟨Z3425,Z7459,Z3425,Z3425⟩⟩,⟨⟨Z788,(R (R Z5156 u84 84) u127 127),Z788,Z788⟩,⟨(R Z1789 u36 36),(R Z5846 u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2646,Z6863,Z2646,Z2646⟩,⟨Z3642,Z7604,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,(R Z7682 u85 85),(R u1 Z14 1)⟩,⟨Z878,(R (R Z5189 u84 84) u127 127),Z878,Z878⟩,⟨(R u100 Z1860 100),Z5956,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2677,Z6893,Z2677,Z2677⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4188 u84 84) u127 127),Z7849,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,Z5380,Z1049,Z1049⟩,⟨(R u121 Z2112 121),Z6260,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u104 Z2907 104),Z7080,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u76 Z467 76),Z4655,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1328,Z5572,Z1328,Z1328⟩,⟨Z2280,Z6568,Z2280,Z2280⟩,⟨(R u64 Z3219 64),(R Z7276 u75 75),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5060 u32 32) u84 84) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z5749 u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨Z2484,Z6791,Z2484,Z2484⟩,⟨Z3500,Z7514,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,Z7716,(R u65 Z30 65)⟩,⟨(R Z916 u84 84),(R (R Z5236 u32 32) u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1897,Z6030,Z1897,Z1897⟩,⟨(R u100 Z2709 100),Z6928,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z298,Z4316,Z298,Z298⟩,⟨(R Z1126 u85 85),Z5425,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6328,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z7141,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4904 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1376,(R (R Z5609 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2323,Z6660,Z2323,Z2323⟩,⟨Z3323,Z7323,Z3323,Z3323⟩⟩,⟨⟨Z701,(R (R Z5087 u84 84) u127 127),Z701,Z701⟩,⟨Z1706,(R Z5795 u127 127),Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z6814,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3548,Z7555,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,Z7757,(R u65 Z62 65)⟩,⟨(R Z969 u87 87),Z5278,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z1954 104),Z6108,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2815 126),Z6969,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4416,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1205,Z5457,Z1205,Z1205⟩,⟨Z2207,Z6410,Z2207,Z2207⟩,⟨(R u57 Z3031 57),(R Z7193 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),Z4946,(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨Z1424,(R (R Z5626 u32 32) u96 96),Z1424,Z1424⟩,⟨(R u126 Z2386 126),Z6727,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,Z7392,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1753 100),Z5821,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2608,Z6841,Z2608,Z2608⟩,⟨Z3595,Z7590,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4052 u84 84),Z7800,(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,Z5319,Z986,Z986⟩,⟨(R u104 Z2070 104),(R Z6192 u75 75),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2843,Z7023,Z2843,Z2843⟩⟩,⟨⟨Z387,(R (R (R Z4466 u32 32) u96 96) u127 127),Z387,Z387⟩,⟨(R u121 Z1271 121),(R (R Z5514 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2263 u36 36),(R Z6484 u85 85),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3119 u128 128),(R (R Z7234 u75 75) u85 85),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z632,(R (R Z4989 u32 32) u96 96),Z632,Z632⟩,⟨(R u126 Z1535 126),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2425,(R Z6760 u75 75),Z2425,Z2425⟩,⟨Z3441,Z7472,Z3441,Z3441⟩⟩,⟨⟨Z811,(R Z5163 u84 84),Z811,Z811⟩,⟨(R u100 Z1794 100),Z5855,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2657,Z6868,Z2657,Z2657⟩,⟨Z3649,Z7615,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,Z7690,(R u1 Z18 1)⟩,⟨Z895,Z5201,Z895,Z895⟩,⟨(R u100 Z1868 100),Z5972,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2690 u36 36),Z6898,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z262,(R (R Z4201 u32 32) u96 96),Z262,Z262⟩,⟨Z1082,Z5393,Z1082,Z1082⟩,⟨(R u121 Z2121 121),Z6280,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2920 104),Z7092,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z473,Z4688,Z473,Z473⟩,⟨Z1338,Z5581,Z1338,Z1338⟩,⟨(R u76 Z2284 76),Z6588,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7288 u75 75),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z684,(R Z5066 u84 84),Z684,Z684⟩,⟨(R u1 Z1663 1),Z5771,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2493,Z6796,Z2493,Z2493⟩,⟨Z3506,Z7520,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,Z7730,(R u65 Z34 65)⟩,⟨Z922,(R (R Z5240 u32 32) u96 96),Z922,Z922⟩,⟨(R Z1919 u103 103),Z6044,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2766,Z6942,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z306 7),Z4352,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5430 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z6348,Z2180,Z2180⟩,⟨(R u121 Z2960 121),Z7154,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4915 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1389,(R (R Z5614 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2334,Z6692,Z2334,Z2334⟩,⟨Z3328,Z7329,Z3328,Z3328⟩⟩,⟨⟨Z705,(R Z5094 u84 84),Z705,Z705⟩,⟨(R Z1734 u36 36),Z5800,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2551 121),(R Z6820 u85 85),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3566,Z7566,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,Z7773,(R u65 Z66 65)⟩,⟨Z974,(R Z5291 u127 127),Z974,Z974⟩,⟨(R u104 Z1965 104),(R Z6124 u85 85),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2825,(R Z6978 u85 85),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4431 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5487 u127 127),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2232,Z6424,Z2232,Z2232⟩,⟨(R u121 Z3046 121),(R (R Z7203 u75 75) u85 85),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z605,Z4968,Z605,Z605⟩,⟨Z1447,(R (R Z5630 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u126 Z2393 126),Z6745,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,Z7407,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R Z5834 u127 127),Z1757,Z1757⟩,⟨Z2613,Z6849,Z2613,Z2613⟩,⟨Z3610,Z7595,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4124 u84 84),Z7821,(R Z164 u36 36)⟩,⟨Z990,(R (R Z5343 u32 32) u96 96),Z990,Z990⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6208 u75 75),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2850,(R Z7037 u75 75),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z402 1),Z4548,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1279 121),(R (R Z5518 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6500,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7244 u75 75),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z644,Z5022,Z644,Z644⟩,⟨(R u126 Z1546 126),(R (R Z5648 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2434,Z6766,Z2434,Z2434⟩,⟨Z3447,Z7490,Z3447,Z3447⟩⟩,⟨⟨Z833,(R Z5172 u84 84),Z833,Z833⟩,⟨(R u100 Z1846 100),Z5860,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2661,Z6879,Z2661,Z2661⟩,⟨Z3665,Z7621,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z7631,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z5180 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5866,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2666,Z6886,Z2666,Z2666⟩⟩,⟨⟨Z194,(R (R (R Z4140 u32 32) u84 84) u96 96),Z7830,Z194⟩,⟨Z1028,(R (R Z5348 u32 32) u96 96),Z1028,Z1028⟩,⟨(R u57 Z2089 57),(R Z6232 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z7056 u85 85),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨(R u65 Z431 65),Z4630,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5551,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u76 Z2272 76),Z6528,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3199 126),(R Z7258 u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z651,Z5045,Z651,Z651⟩,⟨(R Z1574 u32 32),(R Z5716 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6773,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3470,Z7498,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3739,Z7698,(R u65 Z23 65)⟩,⟨Z909,Z5215,Z909,Z909⟩,⟨Z1877,Z5992,Z1877,Z1877⟩,⟨(R u100 Z2695 100),(R (R Z6905 u75 75) u85 85),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z269,Z4244,Z269,Z269⟩,⟨Z1116,Z5405,Z1116,Z1116⟩,⟨Z2136,Z6300,Z2136,Z2136⟩,⟨(R u57 Z2947 57),(R Z7114 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4708 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1347,(R (R Z5602 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2295,Z6620,Z2295,Z2295⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7295 u85 85),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z691,(R Z5071 u84 84),Z691,Z691⟩,⟨(R u65 Z1694 65),(R Z5782 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z6805,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z7537,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3792,Z7738,(R u1 Z39 1)⟩,⟨Z942,(R (R (R Z5246 u32 32) u96 96) u127 127),Z942,Z942⟩,⟨Z1924,Z6068,Z1924,Z1924⟩,⟨(R u126 Z2800 126),Z6955,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4390,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z5436 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,Z6376,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7168,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z589 76),Z4928,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1394,(R (R Z5619 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2345,Z6713,Z2345,Z2345⟩,⟨Z3355,Z7360,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z5108 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1740 100),Z5807,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6830,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3574,Z7579,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,Z7781,(R u65 Z71 65)⟩,⟨Z979,Z5305,Z979,Z979⟩,⟨(R u7 Z1993 7),Z6160,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2830,Z6997,Z2830,Z2830⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4452 u32 32) u96 96),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1239 57),(R Z5502 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2240 u75 75),(R Z6452 u85 85),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u121 Z3060 121),(R Z7217 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z621,(R (R Z4982 u32 32) u96 96),Z621,Z621⟩,⟨Z1476,(R (R Z5635 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2404,(R (R Z6752 u75 75) u85 85),Z2404,Z2404⟩,⟨Z3415,Z7440,Z3415,Z3415⟩⟩,⟨⟨(R Z782 u32 32),(R Z5151 u84 84),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1782,Z5841,Z1782,Z1782⟩,⟨Z2635,Z6855,Z2635,Z2635⟩,⟨Z3633,Z7601,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R Z7650 u85 85),(R u1 Z11 1)⟩,⟨Z868,(R Z5184 u84 84),Z868,Z868⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5870 u127 127),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2671,Z6890,Z2671,Z2671⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4176 u84 84),Z7838,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,Z5371,Z1044,Z1044⟩,⟨(R u57 Z2097 57),(R Z6248 u85 85),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2878,(R Z7070 u85 85),Z2878,Z2878⟩⟩,⟨⟨(R Z461 u12 12),Z4644,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5562,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6548,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u126 Z3208 126),(R Z7264 u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z657,(R Z5053 u127 127),Z657,Z657⟩,⟨Z1591,Z5736,Z1591,Z1591⟩,⟨(R u64 Z2464 64),Z6780,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3489,(R Z7510 u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,Z7705,(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z5231,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,Z6020,Z1893,Z1893⟩,⟨Z2703,Z6919,Z2703,Z2703⟩⟩,⟨⟨Z295,Z4292,Z295,Z295⟩,⟨(R Z1123 u85 85),(R (R Z5418 u32 32) u96 96),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6316,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z7135,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z509,Z4724,Z509,Z509⟩,⟨Z1365,(R (R Z5606 u32 32) u96 96),Z1365,Z1365⟩,⟨(R (R Z2319 u46 46) u61 61),Z6644,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3320,Z7316,Z3320,Z3320⟩⟩,⟨⟨Z696,(R Z5081 u84 84),Z696,Z696⟩,⟨(R u65 Z1701 65),Z5790,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z6809,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,Z7550,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3806,Z7752,(R u1 Z43 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z5275,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u104 Z1951 104),Z6096,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2809 126),Z6961,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4406,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R (R Z5440 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2196,Z6400,Z2196,Z2196⟩,⟨Z3018,(R Z7179 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),Z4935,(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨Z1409,(R (R Z5623 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u126 Z2380 126),Z6720,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,Z7379,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1749 100),(R Z5815 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2602,Z6837,Z2602,Z2602⟩,⟨Z3589,Z7586,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,Z7792,(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,(R Z5312 u127 127),Z983,Z983⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6180 u75 75),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z2839,Z7007,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4459 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1265 121),(R (R Z5511 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,(R Z6468 u85 85),Z2245,Z2245⟩,⟨Z3106,(R Z7223 u75 75),Z3106,Z3106⟩⟩,⟨⟨Z628,(R (R Z4986 u32 32) u96 96),Z628,Z628⟩,⟨(R Z1498 u85 85),(R (R Z5639 u32 32) u96 96),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2415,(R Z6756 u75 75),Z2415,Z2415⟩,⟨Z3427,Z7464,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z791 76),(R Z5158 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1790 u36 36),(R Z5852 u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2649,Z6865,Z2649,Z2649⟩,⟨Z3644,Z7605,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R Z7683 u85 85),(R u1 Z15 1)⟩,⟨Z879,(R Z5190 u84 84),Z879,Z879⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5960,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2679,Z6894,Z2679,Z2679⟩⟩,⟨⟨Z247,Z4195,Z7851,Z247⟩,⟨Z1076,Z5383,Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z6264,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u104 Z2910 104),Z7085,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u76 Z469 76),Z4668,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1331,Z5577,Z1331,Z1331⟩,⟨(R u76 Z2281 76),Z6572,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u64 Z3220 64),(R Z7277 u75 75),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z679,(R Z5063 u84 84),Z679,Z679⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5756,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u104 Z2485 104),Z6793,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3501,Z7515,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,Z7719,(R u65 Z31 65)⟩,⟨Z917,(R (R Z5237 u32 32) u96 96),Z917,Z917⟩,⟨Z1902,Z6032,Z1902,Z1902⟩,⟨Z2719,Z6930,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4319 u32 32) u96 96),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1127 u85 85),Z5426,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z2164,Z6336,Z2164,Z2164⟩,⟨(R u121 Z2957 121),Z7143,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4905 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1378,(R (R Z5610 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2326,Z6664,Z2326,Z2326⟩,⟨Z3324,Z7325,Z3324,Z3324⟩⟩,⟨⟨Z702,(R Z5088 u84 84),Z702,Z702⟩,⟨Z1712,Z5796,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6815,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z7561,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3822,Z7763,(R u65 Z63 65)⟩,⟨Z971,(R Z5284 u127 127),Z971,Z971⟩,⟨Z1955,Z6112,Z1955,Z1955⟩,⟨(R u126 Z2816 126),Z6970,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4418 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1206 u32 32),(R Z5463 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2210,Z6412,Z2210,Z2210⟩,⟨(R u57 Z3032 57),(R Z7195 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),Z4950,(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨(R u76 Z1430 76),(R (R Z5627 u32 32) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2388 126),Z6728,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,Z7393,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1754 100),(R Z5827 u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2610,Z6844,Z2610,Z2610⟩,⟨Z3596,Z7591,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z4100,Z7801,Z141⟩,⟨Z987,(R (R Z5327 u32 32) u96 96),Z987,Z987⟩,⟨(R u104 Z2071 104),(R Z6196 u75 75),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2847,Z7031,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R (R Z5515 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6488 u85 85),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3120 u128 128),(R Z7238 u75 75),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z635,(R (R (R Z4990 u32 32) u96 96) u127 127),Z635,Z635⟩,⟨(R u126 Z1536 126),(R (R Z5644 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2427,(R Z6761 u75 75),Z2427,Z2427⟩,⟨Z3443,Z7475,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),(R Z5168 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1799 100),(R Z5856 u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2658,Z6870,Z2658,Z2658⟩,⟨Z3651,Z7616,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,Z7693,(R u65 Z19 65)⟩,⟨Z897,Z5205,Z897,Z897⟩,⟨Z1871,Z5976,Z1871,Z1871⟩,⟨(R Z2691 u36 36),Z6899,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z263,(R (R Z4204 u32 32) u96 96),Z263,Z263⟩,⟨Z1088,Z5395,Z1088,Z1088⟩,⟨(R u121 Z2123 121),Z6284,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2923 104),Z7093,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u76 Z477 76),Z4696,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1339,(R Z5583 u127 127),Z1339,Z1339⟩,⟨(R u100 Z2285 100),Z6592,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7289 u75 75),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z686,(R Z5067 u84 84),Z686,Z686⟩,⟨(R u1 Z1666 1),(R Z5773 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2495 104),Z6799,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3509,Z7521,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z35,Z3782,Z7732,Z35⟩,⟨Z926,(R (R Z5241 u32 32) u96 96),Z926,Z926⟩,⟨(R Z1920 u103 103),Z6048,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2767 u85 85),Z6944,(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨(R u7 Z310 7),Z4356,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1137 7),(R (R Z5432 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,Z6352,Z2183,Z2183⟩,⟨(R u121 Z2961 121),Z7155,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4921,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1390 u75 75),(R (R Z5615 u32 32) u96 96),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2336,Z6700,Z2336,Z2336⟩,⟨Z3339,(R Z7339 u85 85),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),(R Z5100 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1735 u36 36),(R Z5801 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2556,(R Z6822 u85 85),Z2556,Z2556⟩,⟨Z3568,(R Z7568 u85 85),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,Z7774,(R u65 Z67 65)⟩,⟨Z975,Z5292,Z975,Z975⟩,⟨(R u104 Z1966 104),Z6128,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2826,(R Z6980 u85 85),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4440 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z5488,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2236,Z6428,Z2236,Z2236⟩,⟨(R u121 Z3047 121),(R Z7204 u75 75),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z606,Z4971,Z606,Z606⟩,⟨Z1461,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1461,Z1461⟩,⟨(R u126 Z2394 126),(R Z6748 u75 75),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,Z7409,Z3388,Z3388⟩⟩,⟨⟨(R Z754 u75 75),(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1758,(R Z5836 u127 127),Z1758,Z1758⟩,⟨Z2619,Z6850,Z2619,Z2619⟩,⟨Z3611,Z7596,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4128 u84 84),Z7822,(R (R Z165 u12 12) u36 36)⟩,⟨Z992,(R (R Z5344 u32 32) u96 96),Z992,Z992⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6212 u75 75),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2851,(R Z7040 u75 75),Z2851,Z2851⟩⟩,⟨⟨(R u65 Z418 65),Z4584,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z5519 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6508,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7245 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z646,(R Z5028 u127 127),Z646,Z646⟩,⟨(R Z1547 u96 96),(R (R (R Z5649 u32 32) u96 96) u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2440,(R Z6767 u85 85),Z2440,Z2440⟩,⟨Z3454,Z7491,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z840 65),(R Z5173 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1847 100),(R Z5861 u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2662,Z6881,Z2662,Z2662⟩,⟨Z3666,Z7622,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3679,Z7632,(R u1 Z6 1)⟩,⟨(R Z859 u85 85),(R Z5181 u84 84),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u100 Z1853 100),(R Z5867 u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2667,Z6887,Z2667,Z2667⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4168 u84 84),Z7831,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R (R Z5349 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u57 Z2091 57),Z6236,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z7059,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R Z436 u75 75),Z4632,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5558 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2274,Z6532,Z2274,Z2274⟩,⟨(R u126 Z3205 126),(R Z7261 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z652,(R Z5046 u127 127),Z652,Z652⟩,⟨(R Z1577 u32 32),Z5718,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2453 u103 103) u127 127),Z6775,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3471,Z7499,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3741,Z7701,(R u65 Z24 65)⟩,⟨Z910,(R Z5221 u127 127),Z910,Z910⟩,⟨Z1879,Z5996,Z1879,Z1879⟩,⟨Z2697,(R Z6906 u75 75),Z2697,Z2697⟩⟩,⟨⟨Z270,Z4245,Z270,Z270⟩,⟨Z1118,(R Z5407 u127 127),Z1118,Z1118⟩,⟨Z2140,(R Z6304 u85 85),Z2140,Z2140⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7119,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z482 76),Z4712,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1349,(R (R Z5603 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2310,Z6628,Z2310,Z2310⟩,⟨Z3317,Z7298,Z3317,Z3317⟩⟩,⟨⟨Z692,(R (R Z5072 u84 84) u127 127),Z692,Z692⟩,⟨(R u65 Z1695 65),(R Z5785 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),(R Z6806 u85 85),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z7538,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,Z7739,(R u1 Z40 1)⟩,⟨Z943,Z5261,Z943,Z943⟩,⟨Z1931,Z6076,Z1931,Z1931⟩,⟨(R u126 Z2803 126),Z6956,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4392,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z5437 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2191,Z6380,Z2191,Z2191⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7172,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z590 76),Z4929,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1396,(R (R Z5620 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2346,(R Z6714 u75 75),Z2346,Z2346⟩,⟨Z3357,Z7362,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z5110 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1741 100),Z5809,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2584 u58 58),Z6832,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3577,Z7581,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,Z7783,(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R Z5306 u127 127),Z980,Z980⟩,⟨(R u7 Z1995 7),Z6168,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2833,Z6999,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4453 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),Z5506,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2241 u75 75),(R Z6456 u85 85),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3069 u127 127),(R Z7218 u75 75),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z623,(R (R Z4983 u32 32) u96 96),Z623,Z623⟩,⟨(R Z1495 u85 85),(R (R Z5636 u32 32) u96 96),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2406,(R Z6753 u75 75),Z2406,Z2406⟩,⟨Z3422,Z7457,Z3422,Z3422⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5152 u84 84),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1787 u36 36),(R Z5842 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2637,Z6856,Z2637,Z2637⟩,⟨Z3635,Z7602,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R Z7658 u85 85),(R u1 Z12 1)⟩,⟨Z875,(R Z5185 u84 84),Z875,Z875⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5871 u127 127),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2673,Z6891,Z2673,Z2673⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4184 u84 84),Z7839,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,Z5373,Z1046,Z1046⟩,⟨(R u57 Z2100 57),Z6252,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2885,Z7073,Z2885,Z2885⟩⟩,⟨⟨(R Z462 u12 12),(R Z4646 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1322,Z5563,Z1322,Z1322⟩,⟨(R u76 Z2278 76),Z6560,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3209 126),(R Z7270 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z663,(R Z5055 u127 127),Z663,Z663⟩,⟨(R (R Z1600 u87 87) u96 96),Z5739,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u64 Z2473 64),Z6789,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3491,Z7512,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,Z7714,(R u65 Z28 65)⟩,⟨(R Z914 u84 84),Z5233,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1894,Z6024,Z1894,Z1894⟩,⟨(R u100 Z2704 100),(R Z6920 u85 85),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z296,Z4296,Z296,Z296⟩,⟨(R Z1124 u85 85),Z5423,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6320,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2954 121),Z7137,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4730 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1369,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1369,Z1369⟩,⟨(R (R Z2320 u46 46) u61 61),Z6648,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3321,(R Z7320 u85 85),Z3321,Z3321⟩⟩,⟨⟨Z699,(R Z5085 u84 84),Z699,Z699⟩,⟨(R u65 Z1703 65),Z5792,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6811,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,Z7553,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3808,Z7753,(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z5276 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1952 104),Z6100,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z2812 126),Z6962,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4408,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1195,(R (R Z5441 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2198,(R Z6404 u85 85),Z2198,Z2198⟩,⟨(R u57 Z3029 57),(R Z7184 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R Z4936 u127 127),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R (R Z5624 u32 32) u96 96) u127 127),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u126 Z2382 126),Z6722,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,Z7380,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1750 100),(R Z5816 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2605,Z6838,Z2605,Z2605⟩,⟨Z3591,Z7588,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,Z7794,(R u71 (R u65 Z115 65) 71)⟩,⟨Z984,Z5313,Z984,Z984⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6184 u75 75),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2840,Z7020,Z2840,Z2840⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4460 u32 32) u96 96),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1268 121),(R (R Z5512 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,(R Z6472 u85 85),Z2248,Z2248⟩,⟨Z3117,(R Z7224 u75 75),Z3117,Z3117⟩⟩,⟨⟨Z629,(R (R Z4987 u32 32) u96 96),Z629,Z629⟩,⟨(R Z1499 u85 85),(R (R Z5640 u32 32) u96 96),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2418,(R Z6757 u75 75),Z2418,Z2418⟩,⟨Z3428,Z7470,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z797 76),(R Z5159 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1791,Z5853,Z1791,Z1791⟩,⟨Z2652,Z6866,Z2652,Z2652⟩,⟨Z3645,Z7612,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3726,(R Z7685 u85 85),(R u1 Z16 1)⟩,⟨Z882,(R (R Z5192 u84 84) u127 127),Z882,Z882⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5964 u75 75),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2681,Z6895,Z2681,Z2681⟩⟩,⟨⟨Z259,Z4197,Z7852,Z259⟩,⟨Z1077,Z5386,Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z6268,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2911,Z7086,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z470 76),Z4676,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1336,Z5578,Z1336,Z1336⟩,⟨(R u100 Z2282 100),Z6576,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u64 Z3221 64),(R Z7279 u75 75),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z680,(R Z5064 u84 84),Z680,Z680⟩,⟨(R (R Z1605 u87 87) u127 127),Z5758,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2487,(R Z6794 u85 85),Z2487,Z2487⟩,⟨Z3503,Z7518,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,Z7727,(R u65 Z32 65)⟩,⟨Z919,(R (R Z5238 u32 32) u96 96),Z919,Z919⟩,⟨Z1905,(R Z6036 u75 75),Z1905,Z1905⟩,⟨Z2735,(R Z6934 u85 85),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4320 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,Z5427,Z1128,Z1128⟩,⟨Z2171,Z6340,Z2171,Z2171⟩,⟨(R u121 Z2958 121),Z7148,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z519,(R (R (R Z4908 u32 32) u84 84) u96 96),Z519,Z519⟩,⟨Z1385,(R (R Z5611 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2330,Z6668,Z2330,Z2330⟩,⟨Z3325,Z7326,Z3325,Z3325⟩⟩,⟨⟨Z703,(R (R (R Z5089 u32 32) u84 84) u96 96),Z703,Z703⟩,⟨Z1729,Z5798,Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6816,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,Z7562,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7768,(R u65 Z64 65)⟩,⟨Z972,Z5288,Z972,Z972⟩,⟨Z1957,Z6116,Z1957,Z1957⟩,⟨(R u126 Z2818 126),(R Z6973 u85 85),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4420 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u32 32),Z5476,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2220,Z6416,Z2220,Z2220⟩,⟨(R u57 Z3033 57),(R Z7198 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4953 u32 32) u96 96),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1436 76),(R (R Z5628 u32 32) u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2390 126),Z6729,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,Z7398,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z5828,Z1755,Z1755⟩,⟨Z2611,Z6846,Z2611,Z2611⟩,⟨Z3608,Z7593,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4104,Z7813,(R Z162 u12 12)⟩,⟨Z988,Z5338,Z988,Z988⟩,⟨(R u104 Z2072 104),(R Z6200 u75 75),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2848,Z7032,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4468 u32 32) u96 96) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5516 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2265 u12 12),(R Z6492 u85 85),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3121,(R Z7239 u75 75),Z3121,Z3121⟩⟩,⟨⟨Z638,(R Z5020 u127 127),Z638,Z638⟩,⟨(R u126 Z1544 126),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2428,(R Z6763 u75 75),Z2428,Z2428⟩,⟨Z3445,Z7484,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R Z5170 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u103 103),Z5857,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2659,Z6871,Z2659,Z2659⟩,⟨Z3661,Z7617,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7695,(R u65 Z20 65)⟩,⟨Z899,Z5206,Z899,Z899⟩,⟨Z1873,Z5980,Z1873,Z1873⟩,⟨(R Z2692 u36 36),Z6900,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨Z265,Z4224,Z265,Z265⟩,⟨Z1113,Z5397,Z1113,Z1113⟩,⟨(R u121 Z2125 121),Z6288,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2926 u128 128),Z7097,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u76 Z478 76),Z4699,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1340,(R Z5585 u127 127),Z1340,Z1340⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6596,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7290 u75 75),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z687,(R Z5068 u84 84),Z687,Z687⟩,⟨(R u1 Z1672 1),Z5774,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2498 104),Z6802,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3512,Z7522,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3783,Z7734,(R u1 Z36 1)⟩,⟨Z938,(R (R Z5243 u32 32) u96 96),Z938,Z938⟩,⟨(R Z1921 u103 103),Z6052,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R Z2769 u85 85),Z6948,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4369 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z5433 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,(R Z6356 u85 85),Z2185,Z2185⟩,⟨(R u121 Z2962 121),Z7156,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4922,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1391 u75 75),(R (R (R Z5616 u32 32) u96 96) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2339,Z6704,Z2339,Z2339⟩,⟨Z3351,Z7349,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5101 u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1736 u36 36),Z5802,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2560,(R Z6825 u85 85),Z2560,Z2560⟩,⟨Z3569,(R Z7572 u85 85),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,Z7778,(R u65 Z68 65)⟩,⟨Z976,(R Z5297 u127 127),Z976,Z976⟩,⟨Z1975,Z6136,Z1975,Z1975⟩,⟨Z2827,Z6983,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4442 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5492,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2237 u75 75),Z6440,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u121 Z3048 121),(R Z7208 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z609,Z4975,Z609,Z609⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5632 u32 32) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2396,(R Z6749 u75 75),Z2396,Z2396⟩,⟨Z3390,Z7413,Z3390,Z3390⟩⟩,⟨⟨Z758,(R (R Z5147 u84 84) u127 127),Z758,Z758⟩,⟨Z1763,(R Z5837 u127 127),Z1763,Z1763⟩,⟨Z2620,Z6852,Z2620,Z2620⟩,⟨Z3613,Z7597,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4132 u84 84),Z7827,(R (R Z166 u12 12) u36 36)⟩,⟨Z994,(R (R Z5345 u32 32) u96 96),Z994,Z994⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z6220 u75 75),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨Z2852,(R Z7049 u75 75),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z421 65),Z4590,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1282,Z1282⟩,⟨Z2269,Z6512,Z2269,Z2269⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7248 u75 75),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z647,Z5029,Z647,Z647⟩,⟨Z1553,(R (R Z5650 u32 32) u96 96),Z1553,Z1553⟩,⟨(R (R Z2448 u103 103) u127 127),Z6768,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3456,Z7492,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z845 65),(R Z5176 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1848 100),Z5863,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2663,Z6883,Z2663,Z2663⟩,⟨Z3668,Z7627,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R Z7634 u85 85),(R u1 Z7 1)⟩,⟨Z864,(R (R Z5182 u84 84) u127 127),Z864,Z864⟩,⟨(R u100 Z1854 100),(R Z5868 u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2668,Z6888,Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4170 u84 84),Z7832,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,(R (R Z5350 u32 32) u96 96),Z1038,Z1038⟩,⟨(R u57 Z2093 57),Z6240,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7064,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z440,Z4633,Z440,Z440⟩,⟨(R Z1312 u58 58),Z5559,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u76 Z2275 76),Z6536,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3206 126),(R Z7262 u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z653,Z5047,Z653,Z653⟩,⟨(R Z1578 u32 32),Z5732,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2454,Z6776,Z2454,Z2454⟩,⟨Z3472,Z7500,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3752,Z7703,(R u65 Z25 65)⟩,⟨(R Z911 u84 84),(R (R Z5222 u32 32) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1885,Z6004,Z1885,Z1885⟩,⟨(R u100 Z2698 100),(R Z6913 u75 75),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z293,Z4248,Z293,Z293⟩,⟨Z1119,Z5413,Z1119,Z1119⟩,⟨Z2145,Z6308,Z2145,Z2145⟩,⟨(R u121 Z2949 121),Z7124,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z483,Z4716,Z483,Z483⟩,⟨Z1358,(R (R Z5604 u32 32) u96 96),Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z6632,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3318,Z7303,Z3318,Z3318⟩⟩,⟨⟨Z693,(R (R (R Z5075 u32 32) u84 84) u96 96),Z693,Z693⟩,⟨(R u65 Z1698 65),(R Z5787 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6807,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z7542,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,Z7740,(R u1 Z41 1)⟩,⟨Z958,Z5266,Z958,Z958⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6080,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z6957,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4400,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z5438 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2193,Z6392,Z2193,Z2193⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7173 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4931,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1398,(R (R Z5621 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2347,Z6715,Z2347,Z2347⟩,⟨Z3359,Z7366,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R Z5113 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R Z5813 u127 127),Z1744,Z1744⟩,⟨(R (R Z2585 u54 54) u58 58),Z6835,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3579,Z7584,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,Z7785,(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z5308,Z981,Z981⟩,⟨(R u7 Z1996 7),(R Z6172 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2836,Z7002,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4456 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),(R Z5508 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,(R Z6460 u85 85),Z2242,Z2242⟩,⟨Z3071,(R Z7219 u75 75),Z3071,Z3071⟩⟩,⟨⟨Z625,(R (R Z4984 u32 32) u96 96),Z625,Z625⟩,⟨Z1496,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1496,Z1496⟩,⟨Z2407,(R Z6754 u75 75),Z2407,Z2407⟩,⟨Z3424,Z7458,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z785 76),(R Z5155 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1788 u36 36),Z5845,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2645,Z6859,Z2645,Z2645⟩,⟨Z3641,Z7603,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3715,(R Z7674 u85 85),(R u1 Z13 1)⟩,⟨Z877,(R Z5187 u84 84),Z877,Z877⟩,⟨(R u100 Z1859 100),(R Z5872 u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2675,Z6892,Z2675,Z2675⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4187 u84 84) u127 127),Z7842,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1047,Z5375,Z1047,Z1047⟩,⟨(R u57 Z2102 57),Z6256,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z2896 64),Z7078,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4648 u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1325,(R Z5565 u127 127),Z1325,Z1325⟩,⟨(R u100 Z2279 100),Z6564,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7274 u75 75),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5057 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z5742 u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u104 Z2482 104),Z6790,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3498,Z7513,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,Z7715,(R u65 Z29 65)⟩,⟨Z915,(R Z5234 u127 127),Z915,Z915⟩,⟨Z1895,Z6028,Z1895,Z1895⟩,⟨(R u100 Z2706 100),Z6923,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z297,Z4313,Z297,Z297⟩,⟨(R Z1125 u85 85),Z5424,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6324,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z7138,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4732 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1372,(R (R Z5608 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2322,Z6652,Z2322,Z2322⟩,⟨Z3322,Z7322,Z3322,Z3322⟩⟩,⟨⟨Z700,(R Z5086 u84 84),Z700,Z700⟩,⟨(R u65 Z1704 65),Z5794,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6812,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,Z7554,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,Z7755,(R u1 Z45 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5277,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u104 Z1953 104),(R Z6104 u75 75),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z2813 126),Z6967,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z334,Z4412,Z334,Z334⟩,⟨(R Z1203 u32 32),(R (R (R Z5442 u32 32) u96 96) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2204,Z6408,Z2204,Z2204⟩,⟨(R u57 Z3030 57),(R Z7185 u75 75),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R (R Z4939 u32 32) u96 96),(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨(R u76 Z1423 76),(R (R Z5625 u32 32) u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2384 126),Z6724,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,Z7384,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5119 u32 32) u84 84) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),Z5817,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2607,Z6839,Z2607,Z2607⟩,⟨Z3593,Z7589,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,Z7796,(R u71 (R u65 Z126 65) 71)⟩,⟨Z985,(R (R Z5314 u32 32) u96 96),Z985,Z985⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R Z6188 u75 75) u85 85),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2842,Z7021,Z2842,Z2842⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4464 u32 32) u96 96),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1270 121),(R (R Z5513 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,(R Z6480 u85 85),Z2254,Z2254⟩,⟨(R Z3118 u128 128),(R (R Z7227 u75 75) u85 85),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z631,(R (R Z4988 u32 32) u96 96),Z631,Z631⟩,⟨(R u126 Z1533 126),(R (R Z5641 u32 32) u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2423,(R Z6758 u75 75),Z2423,Z2423⟩,⟨Z3430,Z7471,Z3430,Z3430⟩⟩,⟨⟨(R Z808 u96 96),(R Z5162 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1793 100),Z5854,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2655,Z6867,Z2655,Z2655⟩,⟨Z3647,Z7614,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3727,Z7688,(R u1 Z17 1)⟩,⟨Z887,(R (R Z5195 u32 32) u96 96),Z887,Z887⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5968,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2684,Z6897,Z2684,Z2684⟩⟩,⟨⟨Z261,Z4200,Z261,Z261⟩,⟨Z1079,Z5388,Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z6272,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u104 Z2914 104),Z7091,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z472,Z4680,Z472,Z472⟩,⟨Z1337,(R Z5580 u127 127),Z1337,Z1337⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6580,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3231,(R Z7287 u75 75),Z3231,Z3231⟩⟩,⟨⟨Z683,(R Z5065 u84 84),Z683,Z683⟩,⟨Z1659,(R Z5760 u127 127),Z1659,Z1659⟩,⟨(R u104 Z2489 104),Z6795,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3505,Z7519,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,Z7728,(R u65 Z33 65)⟩,⟨Z921,(R (R Z5239 u32 32) u96 96),Z921,Z921⟩,⟨Z1914,Z6040,Z1914,Z1914⟩,⟨(R (R Z2740 u54 54) u61 61),Z6937,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4348,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z5428,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,Z6344,Z2177,Z2177⟩,⟨(R u121 Z2959 121),Z7149,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4912 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1388 u75 75),(R (R Z5613 u32 32) u96 96),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2332,Z6672,Z2332,Z2332⟩,⟨Z3326,Z7328,Z3326,Z3326⟩⟩,⟨⟨Z704,(R Z5093 u84 84),Z704,Z704⟩,⟨Z1732,Z5799,Z1732,Z1732⟩,⟨(R u121 Z2550 121),Z6817,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3564,Z7564,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,Z7769,(R u65 Z65 65)⟩,⟨Z973,Z5290,Z973,Z973⟩,⟨(R u104 Z1963 104),Z6120,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2821,(R Z6976 u85 85),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4429 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,Z5484,Z1224,Z1224⟩,⟨Z2226,Z6420,Z2226,Z2226⟩,⟨(R u57 Z3034 57),(R Z7202 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,(R (R Z4966 u32 32) u96 96),Z599,Z599⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5629 u32 32) u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u126 Z2391 126),(R Z6731 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,Z7400,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,(R Z5831 u127 127),Z1756,Z1756⟩,⟨Z2612,Z6847,Z2612,Z2612⟩,⟨Z3609,Z7594,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4123 u84 84),Z7817,(R (R Z163 u12 12) u36 36)⟩,⟨Z989,(R (R Z5342 u32 32) u96 96),Z989,Z989⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6204 u75 75),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2849,Z7036,Z2849,Z2849⟩⟩,⟨⟨(R u1 Z398 1),Z4536,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R (R Z5517 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6496,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R Z3123 u128 128),(R Z7241 u75 75),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z641,Z5021,Z641,Z641⟩,⟨(R u126 Z1545 126),(R (R Z5647 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2431,Z6765,Z2431,Z2431⟩,⟨Z3446,Z7488,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5171 u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5859 u127 127),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2660,Z6878,Z2660,Z2660⟩,⟨Z3663,Z7619,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,Z7696,(R u65 Z21 65)⟩,⟨Z907,(R Z5207 u127 127),Z907,Z907⟩,⟨Z1874,(R Z5984 u85 85),Z1874,Z1874⟩,⟨Z2693,(R Z6901 u75 75),Z2693,Z2693⟩⟩,⟨⟨Z267,Z4232,Z267,Z267⟩,⟨Z1114,Z5399,Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z6292,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),Z7098,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4704,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1341,(R (R Z5598 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u76 Z2287 76),Z6600,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7292 u75 75),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z689,(R Z5069 u84 84),Z689,Z689⟩,⟨(R u65 Z1689 65),(R Z5778 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2503 u128 128),Z6803,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3517,Z7529,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,Z7735,(R u1 Z37 1)⟩,⟨Z940,(R (R Z5244 u32 32) u96 96),Z940,Z940⟩,⟨Z1922,(R Z6056 u85 85),Z1922,Z1922⟩,⟨(R Z2770 u85 85),Z6950,(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4371 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R Z5434 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,Z6360,Z2186,Z2186⟩,⟨(R u121 Z2963 121),Z7159,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4924 u32 32) u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1392 u75 75),(R (R Z5617 u32 32) u96 96),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2342,Z6708,Z2342,Z2342⟩,⟨Z3352,Z7353,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1738 u36 36),Z5805,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2576,(R Z6826 u85 85),Z2576,Z2576⟩,⟨Z3570,(R Z7575 u85 85),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,Z7779,(R u65 Z69 65)⟩,⟨Z977,Z5300,Z977,Z977⟩,⟨(R u7 Z1990 7),Z6144,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2828,Z6988,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4443 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z5493 u127 127),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R Z2238 u75 75),Z6444,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u121 Z3058 121),(R Z7211 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z618,(R (R Z4980 u32 32) u96 96),Z618,Z618⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5633 u32 32) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,(R Z6750 u75 75),Z2401,Z2401⟩,⟨Z3412,Z7421,Z3412,Z3412⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5148 u84 84),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1765,Z5838,Z1765,Z1765⟩,⟨Z2623,Z6853,Z2623,Z2623⟩,⟨Z3620,Z7598,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4134 u84 84),Z7828,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1025,(R (R Z5346 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2083,(R Z6224 u75 75),Z2083,Z2083⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7051 u75 75),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4592,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5534,Z1288,Z1288⟩,⟨(R u100 Z2270 100),Z6520,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3197 126),(R Z7253 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z649,(R Z5035 u127 127),Z649,Z649⟩,⟨Z1566,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1566,Z1566⟩,⟨(R Z2449 u103 103),Z6770,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3458,Z7494,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5177 u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5864,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2664,(R Z6884 u75 75),Z2664,Z2664⟩,⟨Z3670,Z7628,Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35571 ok35571)
