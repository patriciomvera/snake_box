import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s22944 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9372063002007264231514) (lf 548869) (lf 548869)) (node (lf 135802102669463) (lf 130855037943876) (lf 135802102669463) (lf 135802102669463)) (lf 15369789603) (lf 3514795)) (node (node (lf 1812127763) (lf 7674512144379207122956) (lf 1812127763) (lf 1812127763)) (lf 1026937276495052932) (lf 59930564976683) (lf 139648178307096)) (node (node (lf 119857371898002) (lf 6125057710773940551712) (lf 119857371898002) (lf 119857371898002)) (lf 16040714443) (lf 679987) (lf 131955623329876)) (node (node (lf 3288637449) (lf 127555698245674) (lf 3288637449) (lf 3288637449)) (lf 1108007568553853078) (lf 3514795) (lf 136354743648356))) (node (node (node (lf 11074117765) (lf 999903578733396030) (lf 11074117765) (lf 11074117765)) (lf 16711622809) (lf 128108474425509) (lf 3375473)) (node (node (lf 10268876947) (lf 87970862596116) (lf 10268876947) (lf 10268876947)) (lf 5436399625) (lf 7315693645) (lf 8265123213309972791320)) (node (node (lf 12819095707) (lf 104464342564896) (lf 12819095707) (lf 12819095707)) (lf 132506252353681) (lf 8121147447) (lf 139653010145376)) (node (node (lf 7449600047) (lf 8191210149419573297200) (lf 7449600047) (lf 7449600047)) (lf 6510321749) (lf 3277079) (lf 9150548930943806783542))) (node (node (node (lf 9664831620) (lf 1044925282630533128) (lf 9664831620) (lf 9664831620)) (lf 139650795946142) (lf 135805726957799) (lf 3391869)) (node (node (lf 118209782145171) (lf 122055723565076) (lf 118209782145171) (lf 118209782145171)) (lf 1053955576194228418) (lf 132507192058031) (lf 1785946)) (node (node (lf 123156108083344) (lf 1044931881579446308) (lf 123156108083344) (lf 123156108083344)) (lf 14430134419) (lf 16577650871) (lf 125356540198966)) (node (node (lf 7583703057) (lf 999903583229689918) (lf 7583703057) (lf 7583703057)) (lf 123710025162911) (lf 3424567) (lf 9150548943038434689100))) (node (node (node (lf 3288473609) (lf 104462731952136) (lf 3288473609) (lf 3288473609)) (lf 8338874188302428700867) (lf 9076843046387410583718) (lf 119856968712216)) (node (node (lf 101715094462601) (lf 107762206408726) (lf 101715094462601) (lf 101715094462601)) (lf 114362968260748) (lf 1657386792662171728) (lf 116561923440716)) (node (node (lf 15369281669) (lf 96768163708966) (lf 15369281669) (lf 15369281669)) (lf 117112082825364) (lf 69826438225983) (lf 125358553464916)) (node (node (lf 1466533) (lf 8191246185913173721150) (lf 1466533) (lf 1466533)) (lf 1585320401457348688) (lf 3457357) (lf 9150593983432754987092)))) (node (node (node (node (lf 1335443) (lf 9372063005305799114848) (lf 1335443) (lf 1335443)) (node (lf 105015642742935) (lf 15570878534) (lf 105015642742935) (lf 105015642742935)) (lf 15772442819) (lf 3457381)) (node (node (lf 12013707411) (lf 90169349013516) (lf 12013707411) (lf 12013707411)) (lf 6912925767) (lf 131407411962059) (lf 9371765728147973521432)) (node (node (lf 6375612447) (lf 6494001599448057430048) (lf 6375612447) (lf 6375612447)) (lf 1712209) (lf 2023603) (lf 125358687682646)) (node (node (lf 129204361715875) (lf 15570649130) (lf 129204361715875) (lf 129204361715875)) (lf 12765570287955625001034) (lf 3244301) (lf 139653412798566))) (node (node (node (lf 13221798021) (lf 81372987424776) (lf 13221798021) (lf 13221798021)) (lf 172627486720026) (lf 127558718603428) (lf 3391859)) (node (node (lf 14295441557) (lf 96766955749396) (lf 14295441557) (lf 14295441557)) (lf 1663051) (lf 62129856929871) (lf 9371954879332323426328)) (node (node (lf 14966841503) (lf 8781541979780278698016) (lf 14966841503) (lf 14966841503)) (lf 1080987069898670224) (lf 7986798679) (lf 131956831289446)) (node (node (lf 16040468655) (lf 111062486171696) (lf 16040468655) (lf 16040468655)) (lf 53332690034775) (lf 3326235) (lf 8486529194683838267446))) (node (node (node (lf 1216014783430770704) (lf 7010528434717234380808) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 21475344416) (lf 135805324288167) (lf 3506557)) (node (node (lf 963870386017198226) (lf 8191048005539336503318) (lf 963870386017198226) (lf 963870386017198226)) (lf 44535388921925) (lf 131407411994799) (lf 1917034)) (node (node (lf 11476967587) (lf 127555698196516) (lf 11476967587) (lf 11476967587)) (lf 1744981) (lf 206716307161204) (lf 139650191573046)) (node (node (lf 131953275027600) (lf 13154844740) (lf 131953275027600) (lf 131953275027600)) (lf 140202699612367) (lf 3391803) (lf 8634103159368411021388))) (node (node (node (lf 10805715085) (lf 107761266884616) (lf 10805715085) (lf 10805715085)) (lf 6778691653) (lf 136904835916005) (lf 131951596797976)) (node (node (lf 6789122479188201341064) (lf 15570485270) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 5436465223) (lf 132507192074417) (lf 125358016593996)) (node (node (lf 6912663591) (lf 127555698212902) (lf 6912663591) (lf 6912663591)) (lf 52232641372183) (lf 1720444884026638398) (lf 136353669906516)) (node (node (lf 12416491669) (lf 8191291221909447508030) (lf 12416491669) (lf 12416491669)) (lf 15101313232) (lf 3473749) (lf 9150639019429028773972)))) (node (node (node (node (lf 1409392645) (lf 9150666049822886068324) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651925158) (lf 122059750096976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 59930162520133) (lf 3424615)) (node (node (lf 14161207443) (lf 107761535320076) (lf 14161207443) (lf 14161207443)) (lf 127008023109831) (lf 130857656139946) (lf 8634031073187070640152)) (node (node (lf 4228112407) (lf 96767761055776) (lf 4228112407) (lf 4228112407)) (lf 62128917192781) (lf 135255098540210) (lf 131956025983066)) (node (node (lf 15704875170) (lf 891813893100847152) (lf 15704875170) (lf 15704875170)) (lf 122060489244874) (lf 3244303) (lf 136355548954736))) (node (node (node (lf 83572548509828) (lf 6125039683181291503624) (lf 83572548509828) (lf 83572548509828)) (lf 1040447) (lf 1892455) (lf 3424633)) (node (node (lf 47832447000599) (lf 104463537258516) (lf 47832447000599) (lf 47832447000599)) (lf 120410416455883) (lf 61030076833871) (lf 9150638986443679940632)) (node (node (lf 6509830169) (lf 8781587015776552484896) (lf 6509830169) (lf 6509830169)) (lf 6107603027) (lf 16712130791) (lf 136355146301546)) (node (node (lf 12819226791) (lf 15570698288) (lf 12819226791) (lf 12819226791)) (lf 69825364451415) (lf 3309861) (lf 9150620988537844842550))) (node (node (node (lf 1433759) (lf 855785093397463048) (lf 1433759) (lf 1433759)) (lf 13624713411) (lf 127008828350631) (lf 3408255)) (node (node (lf 18143619768341) (lf 6494019608349008805910) (lf 18143619768341) (lf 18143619768341)) (lf 51132458639373) (lf 140203773452463) (lf 112162400469046)) (node (node (lf 12013854883) (lf 1044939578160955428) (lf 12013854883) (lf 12013854883)) (lf 12544308438262509879364) (lf 16712122600) (lf 123158993305676)) (node (node (lf 1499315) (lf 127556637884486) (lf 1499315) (lf 1499315)) (lf 9371954918371161194702) (lf 3440961) (lf 9150621000632472748108))) (node (node (node (lf 11879456905) (lf 114358336749576) (lf 11879456905) (lf 11879456905)) (lf 125908377182403) (lf 1117024664621465828) (lf 112160387203096)) (node (node (lf 828750302635278472) (lf 87971265249306) (lf 828750302635278472) (lf 828750302635278472)) (lf 7449731143) (lf 132507124957360) (lf 136353133035596)) (node (node (lf 100067236438178) (lf 107763280150566) (lf 100067236438178) (lf 100067236438178)) (lf 118211661586583) (lf 140204243271902) (lf 136353804124246)) (node (node (lf 34638307581975) (lf 108864805060676) (lf 34638307581975) (lf 34638307581975)) (lf 15101198496) (lf 3391835) (lf 9150566962934502342742)))) (node (node (node (node (lf 10000343173) (lf 127554087198752) (lf 10000343173) (lf 10000343173)) (node (lf 9076653868811560468630) (lf 15973810286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13134604253569890156580) (lf 3441003)) (node (node (lf 1220629) (lf 15570403340) (lf 1220629) (lf 1220629)) (lf 126458200178887) (lf 7315742821) (lf 8265105198911463276568)) (node (node (lf 10805829783) (lf 127555698163744) (lf 10805829783) (lf 10805829783)) (lf 132506252353743) (lf 2023543) (lf 126458870415456)) (node (node (lf 3154468903) (lf 1071957878195994672) (lf 3154468903) (lf 3154468903)) (lf 999919527894007962) (lf 3227925) (lf 8486457137089800208438))) (node (node (node (lf 10201727113) (lf 87970057289736) (lf 10201727113) (lf 10201727113)) (lf 140200551833759) (lf 13208400238163494748198) (lf 3539321)) (node (node (lf 100615582834835) (lf 107762072190996) (lf 100615582834835) (lf 100615582834835)) (lf 129206509461699) (lf 140203907735787) (lf 1490998)) (node (node (lf 88521290481808) (lf 91270471270436) (lf 88521290481808) (lf 88521290481808)) (lf 14295916739) (lf 17114783959) (lf 139654620758136)) (node (node (lf 1450033) (lf 891817192172601406) (lf 1450033) (lf 1450033)) (lf 140202833862875) (lf 3260715) (lf 8043735291414593568844))) (node (node (node (lf 1187857) (lf 12349145096) (lf 1187857) (lf 1187857)) (lf 14161600707) (lf 135805189808295) (lf 100065759117336)) (node (node (lf 88520954929301) (lf 104463671476246) (lf 88520954929301) (lf 88520954929301)) (lf 114912724082829) (lf 9372026984762097385646) (lf 125356540198966)) (node (node (lf 8338730055520019054755) (lf 15570599972) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12544308438262509764628) (lf 16712007864) (lf 131955086458956)) (node (node (lf 12282388627) (lf 1900728) (lf 12282388627) (lf 12282388627)) (lf 9371954918370892693662) (lf 3342663) (lf 8265105231896812109908))) (node (node (node (lf 14027202705) (lf 130851011411976) (lf 14027202705) (lf 14027202705)) (lf 125908377182341) (lf 136355549880548) (lf 126454038577176)) (node (node (lf 10604470418) (lf 12349292570) (lf 10604470418) (lf 10604470418)) (lf 14966989007) (lf 974947) (lf 123159530176596)) (node (node (lf 1035927981531652258) (lf 1071984265803972646) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1108007568553951430) (lf 1148553160883421374) (lf 128657893703776)) (node (node (lf 105015777091735) (lf 114362363281476) (lf 105015777091735) (lf 105015777091735)) (lf 7181492323) (lf 3342687) (lf 9150639020528540401750))))) (node (node (node (node (node (lf 1204357) (lf 9150612004428334268512) (lf 1204357) (lf 1204357)) (node (lf 105015642841255) (lf 1044957172494745668) (lf 105015642841255) (lf 105015642841255)) (lf 15772475619) (lf 3375461)) (node (node (lf 5570256915) (lf 7231799293808627335180) (lf 5570256915) (lf 5570256915)) (lf 8412670172895966150788) (lf 61030076604459) (lf 7822239225953552613400)) (node (node (lf 2214846491) (lf 6493992592248802672672) (lf 2214846491) (lf 2214846491)) (lf 14966972615) (lf 13651122103079349665842) (lf 136353669906516)) (node (node (lf 162730942431240) (lf 104465013653546) (lf 162730942431240) (lf 162730942431240)) (lf 9076798001593970114710) (lf 3547567) (lf 139653278580836))) (node (node (node (lf 13221601413) (lf 1071961172771455038) (lf 13221601413) (lf 13221601413)) (lf 136351858475160) (lf 125909316706469) (lf 3457393)) (node (node (lf 117108257235091) (lf 7010501419716539875348) (lf 117108257235091) (lf 117108257235091)) (lf 5436383241) (lf 1957999) (lf 9150566928849641881624)) (node (node (lf 14966579355) (lf 107762877497376) (lf 14966579355) (lf 14966579355)) (lf 1080987069898670284) (lf 8523800679) (lf 131956697071716)) (node (node (lf 11879702699) (lf 1044939578966261808) (lf 11879702699) (lf 11879702699)) (lf 6510321741) (lf 3326231) (lf 9371909859828724056118))) (node (node (node (lf 112159850864772) (lf 828753600028393480) (lf 112159850864772) (lf 112159850864772)) (lf 1144019320927797406) (lf 131407277777095) (lf 3416479)) (node (node (lf 118209782210711) (lf 15570468884) (lf 118209782210711) (lf 118209782210711)) (lf 1053962173398221003) (lf 140203907735759) (lf 1835104)) (node (node (lf 1335331) (lf 855785095276511268) (lf 1335331) (lf 1335331)) (lf 14698569923) (lf 9372063017957162926262) (lf 126456051843126)) (node (node (lf 11879694480) (lf 127556101013566) (lf 11879694480) (lf 11879694480)) (lf 140202833862863) (lf 3473719) (lf 8265123241897275113548))) (node (node (node (lf 3288604689) (lf 8191210127429340741640) (lf 3288604689) (lf 3288604689)) (lf 1613893) (lf 9076870068535266164902) (lf 125354526933016)) (node (node (lf 88520954912905) (lf 1044942875756363798) (lf 88520954912905) (lf 88520954912905)) (lf 112713499443340) (lf 1657386792662171696) (lf 117661435084876)) (node (node (lf 125355399856260) (lf 1044931881713664038) (lf 125355399856260) (lf 125355399856260)) (lf 117112082825364) (lf 1720444884563640414) (lf 126458065109076)) (node (node (lf 1466517) (lf 1044943977952362558) (lf 1466517) (lf 1466517)) (lf 1585320401457348640) (lf 3375445) (lf 8855464092651374805076)))) (node (node (node (node (lf 1597587) (lf 9150621013826612281444) (lf 1597587) (lf 1597587)) (node (lf 135802505322647) (lf 122059347443786) (lf 135802505322647) (lf 135802505322647)) (lf 15772442787) (lf 3506533)) (node (node (lf 14161191059) (lf 855785093665898508) (lf 14161191059) (lf 14161191059)) (lf 12027736550504854511682) (lf 131407411962027) (lf 9150503878454858579992)) (node (node (lf 2080595991) (lf 91270202834976) (lf 2080595991) (lf 2080595991)) (lf 7583965263) (lf 1859795) (lf 131955757547606)) (node (node (lf 11678343330) (lf 130853293113386) (lf 11678343330) (lf 11678343330)) (lf 122610245066955) (lf 3260685) (lf 131957099724906))) (node (node (node (lf 7231862348606289805445) (lf 82472499068936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 172627486654490) (lf 1044961022799544484) (lf 3252619)) (node (node (lf 14295408773) (lf 936849887495585812) (lf 14295408773) (lf 14295408773)) (lf 58829979623499) (lf 62129856929839) (lf 8634112137980363456536)) (node (node (lf 8191210140627843104918) (lf 111061412429856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1080987069898653840) (lf 7986798647) (lf 136354877866086)) (node (node (lf 11745452199) (lf 114361021104176) (lf 11745452199) (lf 11745452199)) (lf 53332690034767) (lf 3178785) (lf 9150611981338590085174))) (node (node (node (lf 1302673) (lf 828759097586614280) (lf 1302673) (lf 1302673)) (lf 21475229728) (lf 128108608413863) (lf 3539325)) (node (node (lf 963870386419859607) (lf 7010483406417541988374) (lf 963870386419859607) (lf 963870386419859607)) (lf 44535388921869) (lf 140203773485263) (lf 1966192)) (node (node (lf 12013838499) (lf 1071957877390688292) (lf 12013838499) (lf 12013838499)) (lf 51132995625029) (lf 206716307161204) (lf 116561923440716)) (node (node (lf 16107577488) (lf 127556503666756) (lf 16107577488) (lf 16107577488)) (lf 140202699612319) (lf 3350935) (lf 8855464088253328293964))) (node (node (node (lf 11879456909) (lf 1044942874816839688) (lf 11879456909) (lf 11879456909)) (lf 55531042086981) (lf 136905372803303) (lf 136349643374616)) (node (node (lf 720660063086346376) (lf 7010483408616565243930) (lf 720660063086346376) (lf 720660063086346376)) (lf 6376005711) (lf 132507191877809) (lf 126457528238156)) (node (node (lf 100617059360931) (lf 7231979452087373643814) (lf 100617059360931) (lf 100617059360931)) (lf 12618104422856248672326) (lf 140204310388959) (lf 139652204838996)) (node (node (lf 1351829) (lf 122058542137406) (lf 1351829) (lf 1351829)) (lf 15101313184) (lf 3490133) (lf 9150666041026793046100)))) (node (node (node (node (lf 2483134469) (lf 9372063007504822370404) (lf 2483134469) (lf 2483134469)) (node (lf 9076653869361651925142) (lf 15570960464) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 59930162274341) (lf 3457383)) (node (node (lf 12013756563) (lf 108861046964236) (lf 12013756563) (lf 12013756563)) (lf 117661570228418) (lf 130857655943338) (lf 9150539907251877609496)) (node (node (lf 6375596055) (lf 882806692772347936) (lf 6375596055) (lf 6375596055)) (lf 7584096337) (lf 991349) (lf 136354072559706)) (node (node (lf 3288719403) (lf 936849889374634032) (lf 3288719403) (lf 3288719403)) (lf 122060489244826) (lf 3260687) (lf 139654083887216))) (node (node (node (lf 83572548509828) (lf 6493974564656153624584) (lf 83572548509828) (lf 83572548509828)) (lf 8523341879) (lf 61029808136231) (lf 3449251)) (node (node (lf 10256632915856673923090) (lf 7305793440084505690132) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 120410282221763) (lf 69826438324271) (lf 9150666008041444212760)) (node (node (lf 10625756950164884619280) (lf 122056528871456) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 6107619411) (lf 16712130775) (lf 139653681234026)) (node (node (lf 16040452263) (lf 130853695766576) (lf 16040452263) (lf 16040452263)) (lf 105784551419033653416149022) (lf 3457321) (lf 9371981917422762115126))) (node (node (node (lf 1695903) (lf 882806691161735176) (lf 1695903) (lf 1695903)) (lf 14161584323) (lf 135805726941383) (lf 3441023)) (node (node (lf 13745439023113) (lf 96767089967126) (lf 13745439023113) (lf 13745439023113)) (lf 59928551661581) (lf 9372026984762366017742) (lf 116560447045686)) (node (node (lf 15235080355) (lf 108862657576996) (lf 15235080355) (lf 15235080355)) (lf 12544308438262509879316) (lf 136905708339384) (lf 125358016593996)) (node (node (lf 1466531) (lf 13960151120) (lf 1466531) (lf 1466531)) (lf 8265145767599913156766) (lf 3473729) (lf 8855491109851092566092))) (node (node (node (lf 14026940553) (lf 1044949471886704648) (lf 14026940553) (lf 14026940553)) (lf 125908377247941) (lf 131957033582820) (lf 117657945423896)) (node (node (lf 828750302635262088) (lf 7010555466210603302938) (lf 828750302635262088) (lf 828750302635262088)) (lf 7449862223) (lf 1085498367650955440) (lf 139651667968076)) (node (node (lf 126455515504802) (lf 108862791794726) (lf 126455515504802) (lf 126455515504802)) (lf 135804653068487) (lf 140204243271870) (lf 128657491050586)) (node (node (lf 11437512784544503578662) (lf 1044943978355015748) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1859683) (lf 3473755) (lf 9150593984532266614870)))) (node (node (node (node (lf 11074084997) (lf 1071944680097038368) (lf 11074084997) (lf 11074084997)) (lf 12416639129) (lf 107598678076771388835266596) (lf 3457387)) (node (node (lf 1243006692703223812) (lf 82473304375316) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 1035945575865442498) (lf 7315742797) (lf 8634040080386325397528)) (node (node (lf 12819112095) (lf 7231979448788838760480) (lf 12819112095) (lf 12819112095)) (lf 132506252353741) (lf 8523817079) (lf 128657893703776)) (node (node (lf 7449468971) (lf 7231979457584931782704) (lf 7449468971) (lf 7449468971)) (lf 6510321755) (lf 3162391) (lf 8855392018564662329398))) (node (node (node (lf 147335631970308) (lf 1044923083607244808) (lf 147335631970308) (lf 147335631970308)) (lf 105015575691422) (lf 131407277777123) (lf 3187075)) (node (node (lf 100615985504407) (lf 1044942875622146068) (lf 100615985504407) (lf 100615985504407)) (lf 129207314800843) (lf 132507192090831) (lf 1671244)) (node (node (lf 123156108132504) (lf 1044926384021225508) (lf 123156108132504) (lf 123156108132504)) (lf 14295916691) (lf 17114783927) (lf 112162400469046)) (node (node (lf 401455) (lf 909831590682116158) (lf 401455) (lf 401455)) (lf 123710025195679) (lf 3326251) (lf 8265096220299510841420))) (node (node (node (lf 2214731789) (lf 127555697967112) (lf 2214731789) (lf 2214731789)) (lf 15235342531) (lf 9076870068535266394310) (lf 112160387203096)) (node (node (lf 84122774184073) (lf 8191210135125922136086) (lf 84122774184073) (lf 84122774184073)) (lf 114912724033677) (lf 9372022478413690945710) (lf 131953610063926)) (node (node (lf 1351717) (lf 130852890460196) (lf 1351717) (lf 1351717)) (lf 117112149942421) (lf 893021) (lf 136353133035596)) (node (node (lf 1515699) (lf 107764890763326) (lf 1515699) (lf 1515699)) (lf 9371950412022486253726) (lf 3408201) (lf 9150548947436481200212))) (node (node (node (lf 7674638256168252833928) (lf 1071984263790706696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1026937276964839618) (lf 1925227) (lf 128653061865496)) (node (node (lf 119857371898002) (lf 127555698114586) (lf 119857371898002) (lf 119857371898002)) (lf 16040730831) (lf 974931) (lf 125358553464916)) (node (node (lf 3288653861) (lf 7010555475006696325162) (lf 3288653861) (lf 3288653861)) (lf 999917328870719638) (lf 3350935) (lf 136354475212896)) (node (node (lf 135802505339063) (lf 1044949475913236548) (lf 135802505339063) (lf 135802505339063)) (lf 15504023779) (lf 3408225) (lf 9372062999808240975958))))) (node (node (node (node (node (lf 1335429) (lf 9150621011627589025888) (lf 1335429) (lf 1335429)) (node (lf 105015642841239) (lf 114362497499206) (lf 105015642841239) (lf 105015642841239)) (lf 15504007363) (lf 3391845)) (node (node (lf 10134659219) (lf 7453160222693544607756) (lf 10134659219) (lf 10134659219)) (lf 1026937276964839556) (lf 13355938164705535475786) (lf 8412535036313332006936)) (node (node (lf 2214846487) (lf 90170691190816) (lf 2214846487) (lf 2214846487)) (lf 16040714439) (lf 2023651) (lf 139652204838996)) (node (node (lf 1400875) (lf 8781505956480817807402) (lf 1400875) (lf 1400875)) (lf 1794139) (lf 3383707) (lf 131956831289446))) (node (node (node (lf 11074183301) (lf 5903588682303826657288) (lf 11074183301) (lf 11074183301)) (lf 4228210715) (lf 128108474179749) (lf 3482023)) (node (node (lf 14295408787) (lf 90169885884436) (lf 14295408787) (lf 14295408787)) (lf 180325276237892) (lf 62129856929895) (lf 9371927857734559154200)) (node (node (lf 12819095703) (lf 108862389141536) (lf 12819095703) (lf 12819095703)) (lf 1008921229322190992) (lf 8523800663) (lf 136354743648356)) (node (node (lf 11879702695) (lf 107763951239216) (lf 11879702695) (lf 11879702695)) (lf 6241820749) (lf 3244315) (lf 9150593966940080570422))) (node (node (node (lf 13691388045) (lf 91268592222216) (lf 13691388045) (lf 13691388045)) (lf 4228259873) (lf 131407277777063) (lf 3441021)) (node (node (lf 819742003801809042) (lf 5903651740395191353366) (lf 819742003801809042) (lf 819742003801809042)) (lf 1053962173263995074) (lf 140203907735727) (lf 1867876)) (node (node (lf 2886000675) (lf 891813892295540772) (lf 2886000675) (lf 2886000675)) (lf 14698569875) (lf 2039929) (lf 131953610063926)) (node (node (lf 16107577518) (lf 891820490707484740) (lf 16107577518) (lf 16107577518)) (lf 140202833862815) (lf 3522871) (lf 9150566957436944203852))) (node (node (node (lf 5436219409) (lf 1044939576281907208) (lf 5436219409) (lf 5436219409)) (lf 5704884293) (lf 9076870067985174806694) (lf 126454038577176)) (node (node (lf 101715094446217) (lf 7674755344256643710998) (lf 101715094446217) (lf 101715094446217)) (lf 114362968211596) (lf 1657386792527724592) (lf 119860458373196)) (node (node (lf 1368103) (lf 855785095410728998) (lf 1368103) (lf 1368103)) (lf 14295793812) (lf 1720444884563640382) (lf 128657088397396)) (node (node (lf 1515685) (lf 111063425695806) (lf 1515685) (lf 1515685)) (lf 1585320401323032608) (lf 3391829) (lf 9150611997831264501844)))) (node (node (node (node (lf 1597603) (lf 8855491123045232099428) (lf 1597603) (lf 1597603)) (node (lf 135801968320663) (lf 15570911306) (lf 135801968320663) (lf 135801968320663)) (lf 8634112179769926238370) (lf 3359079)) (node (node (lf 10403111059) (lf 127555697999884) (lf 10403111059) (lf 10403111059)) (lf 118211393151171) (lf 131407411765419) (lf 8412670144302153367576)) (node (node (lf 4228112411) (lf 1044926383752790048) (lf 4228112411) (lf 4228112411)) (lf 6510223437) (lf 1859763) (lf 136353804124246)) (node (node (lf 128654538793122) (lf 855785096081817648) (lf 128654538793122) (lf 128654538793122)) (lf 122610245066907) (lf 3293453) (lf 136355146301546))) (node (node (node (lf 1122313) (lf 84671522357256) (lf 1122313) (lf 1122313)) (lf 1564735) (lf 125909249589412) (lf 3375481)) (node (node (lf 954846693886673028) (lf 12349243412) (lf 954846693886673028) (lf 954846693886673028)) (lf 12175256455500821782594) (lf 69826572574823) (lf 9150620972045170425880)) (node (node (lf 1318945) (lf 114359947362336) (lf 1318945) (lf 1318945)) (lf 1728595) (lf 7986667575) (lf 139653412798566)) (node (node (lf 12819226795) (lf 1044949474571059248) (lf 12819226795) (lf 12819226795)) (lf 69825498701915) (lf 3211553) (lf 9371972910223507357750))) (node (node (node (lf 1433745) (lf 96766150443016) (lf 1433745) (lf 1433745)) (lf 4765294659) (lf 131407143526599) (lf 3359103)) (node (node (lf 963870386419851410) (lf 87970996813846) (lf 963870386419851410) (lf 963870386419851410)) (lf 42336231399437) (lf 140203773485231) (lf 2031736)) (node (node (lf 15235063971) (lf 7231979450987862016036) (lf 15235063971) (lf 15235063971)) (lf 46734814781461) (lf 25233924212) (lf 117661435084876)) (node (node (lf 1466419) (lf 936857586492899398) (lf 1466419) (lf 1466419)) (lf 140202699579599) (lf 3375425) (lf 9150611993433217990732))) (node (node (node (lf 14026940557) (lf 108860778528776) (lf 14026940557) (lf 14026940557)) (lf 117111747289283) (lf 136905372803301) (lf 139648178307096)) (node (node (lf 828750302635278484) (lf 7305631313796454940698) (lf 828750302635278484) (lf 828750302635278484)) (lf 7449747535) (lf 132506789224625) (lf 128656551526476)) (node (node (lf 127005875298467) (lf 104464745218086) (lf 127005875298467) (lf 127005875298467)) (lf 122609976631495) (lf 140204310257855) (lf 125358687682646)) (node (node (lf 101167016476820) (lf 15570812990) (lf 101167016476820) (lf 101167016476820)) (lf 123709957996704) (lf 3359063) (lf 9372026969911710318676)))) (node (node (node (node (lf 4630618117) (lf 9150639029324633423974) (lf 4630618117) (lf 4630618117)) (node (lf 9076626847213796245654) (lf 130855843250256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 13134604257418382426180) (lf 3539303)) (node (node (lf 14161240211) (lf 8781541968785162420236) (lf 14161240211) (lf 14161240211)) (lf 126457663250626) (lf 129207784521898) (lf 9371900836136794882072)) (node (node (lf 6375858207) (lf 891813892027105312) (lf 6375858207) (lf 6375858207)) (lf 123709085573325) (lf 958565) (lf 139652607492186)) (node (node (lf 3288719399) (lf 12349472816) (lf 3288719399) (lf 3288719399)) (lf 122060489179290) (lf 3326223) (lf 139654620758136))) (node (node (node (lf 9664798852) (lf 828750301493461000) (lf 9664798852) (lf 9664798852)) (lf 8523341879) (lf 13208400242012121219142) (lf 3473785)) (node (node (lf 10256777031044749778962) (lf 7453367392674450538516) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 129206375243971) (lf 110620845065368920025317422) (lf 9372026936926361485336)) (node (node (lf 123705863954585) (lf 15570567200) (lf 123705863954585) (lf 123705863954585)) (lf 14430150867) (lf 16712130743) (lf 136355548954736)) (node (node (lf 16040583343) (lf 1071984266475061296) (lf 16040583343) (lf 16040583343)) (lf 123710025195735) (lf 3522857) (lf 9372026953419035902006))) (node (node (node (lf 1695919) (lf 891813890416492552) (lf 1695919) (lf 1695919)) (lf 15235326147) (lf 135805726941351) (lf 3539327)) (node (node (lf 18143619768329) (lf 855785094336987158) (lf 18143619768329) (lf 18143619768329)) (lf 100344827939109294114947140) (lf 9372026984762366017710) (lf 119858981978166)) (node (node (lf 12013887651) (lf 114360215797796) (lf 12013887651) (lf 12013887651)) (lf 12544308434414017740820) (lf 16712122552) (lf 126457528238156)) (node (node (lf 1466515) (lf 127557308973136) (lf 1466515) (lf 1466515)) (lf 9371954918371161194654) (lf 3522881) (lf 9150666036628746534988))) (node (node (node (lf 11879587985) (lf 122054918258696) (lf 11879587985) (lf 11879587985)) (lf 117111747289221) (lf 136355080093924) (lf 123155503644696)) (node (node (lf 1269787) (lf 96767358402586) (lf 1269787) (lf 1269787)) (lf 14027448523) (lf 132507124760752) (lf 117661971955796)) (node (node (lf 126456052375714) (lf 114360350015526) (lf 126456052375714) (lf 126456052375714)) (lf 122609976533143) (lf 140204243140798) (lf 131956025983066)) (node (node (lf 11437512784544503578646) (lf 8781541999571487998020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6913040483) (lf 3277151) (lf 9150621006130030886998)))) (node (node (node (node (lf 13221568645) (lf 855780694075883568) (lf 13221568645) (lf 13221568645)) (lf 16711622839) (lf 13134604257418382180388) (lf 3285391)) (node (node (lf 10182981044251920580612) (lf 7305631310497920057364) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 5436399685) (lf 7584194661) (lf 9150548914451132366872)) (node (node (lf 14966595743) (lf 7305766425083811184672) (lf 14966595743) (lf 14966595743)) (lf 123709085556881) (lf 8121147495) (lf 131956428636256)) (node (node (lf 4228243495) (lf 7453340386469849055280) (lf 4228243495) (lf 4228243495)) (lf 6241869909) (lf 3211543) (lf 9371900852629469298742))) (node (node (node (lf 1207006482650996740) (lf 828752500516749320) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 139650796011694) (lf 128108608643271) (lf 3219847)) (node (node (lf 118209782161559) (lf 8781541973183208931348) (lf 118209782161559) (lf 118209782161559)) (lf 129207314768067) (lf 132507192090799) (lf 1736788)) (node (node (lf 123156108132496) (lf 828759099465662500) (lf 123156108132496) (lf 123156108132496)) (lf 14698602707) (lf 16577781975) (lf 116560447045686)) (node (node (lf 401425) (lf 936853188446388286) (lf 401425) (lf 401425)) (lf 123710025162959) (lf 3359031) (lf 9150539935839179931724))) (node (node (node (lf 3288473613) (lf 1071957875511640072) (lf 3288473613) (lf 3288473613)) (lf 14161633475) (lf 9076870068535266394278) (lf 116558433779736)) (node (node (lf 101715094462613) (lf 7453367393773962166294) (lf 101715094462613) (lf 101715094462613)) (lf 114362968260804) (lf 1974385) (lf 136351656640566)) (node (node (lf 1315106069256880132) (lf 1071984265669754916) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 14295908548) (lf 208914994790492) (lf 139651667968076)) (node (node (lf 12416606373) (lf 1044942878440718398) (lf 12416606373) (lf 12416606373)) (lf 1843297) (lf 3457353) (lf 8265123246295321624660))) (node (node (node (lf 1543675923) (lf 7231790286609372577804) (lf 1543675923) (lf 1543675923)) (lf 954875284410613892) (lf 61030211084387) (lf 131951596797976)) (node (node (lf 14631026843) (lf 8191210137324945391642) (lf 14631026843) (lf 14631026843)) (lf 13893198023) (lf 811091) (lf 126458065109076)) (node (node (lf 2617548809) (lf 96768432144426) (lf 2617548809) (lf 2617548809)) (lf 1108007568553951382) (lf 3449251) (lf 128658162139236)) (node (node (lf 101717107859607) (lf 122058944790596) (lf 101717107859607) (lf 101717107859607)) (lf 15772459235) (lf 3440993) (lf 9150593986731289870426))))) (node (node (node (node (node (lf 1597573) (lf 9150666047623862812768) (lf 1597573) (lf 1597573)) (node (lf 100617327796375) (lf 1044949476047454278) (lf 100617327796375) (lf 100617327796375)) (lf 15504007331) (lf 3424613)) (node (node (lf 10403094675) (lf 7674521151578461880332) (lf 10403094675) (lf 10403094675)) (lf 1630279) (lf 13355929156955920744490) (lf 8855256894083166552088)) (node (node (lf 4228128799) (lf 1044925284241145888) (lf 4228128799) (lf 4228128799)) (lf 16040845519) (lf 2023635) (lf 123159664394326)) (node (node (lf 1342130966160039970) (lf 122057199960106) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 52232909840411) (lf 3178765) (lf 136354877866086))) (node (node (node (lf 13221666949) (lf 76974940848136) (lf 13221666949) (lf 13221666949)) (lf 172627486720042) (lf 127558718603460) (lf 3359091)) (node (node (lf 10268876933) (lf 91269397528596) (lf 10268876933) (lf 10268876933)) (lf 180325276221448) (lf 69826572574827) (lf 9150593950447406153752)) (node (node (lf 14966579351) (lf 8191246169420499304480) (lf 14966579351) (lf 14966579351)) (lf 1080978823360118928) (lf 8523800631) (lf 139653278580836)) (node (node (lf 12819243183) (lf 108863462883376) (lf 12819243183) (lf 12819243183)) (lf 1826911) (lf 3277083) (lf 9371954895824997842998))) (node (node (node (lf 13691363460) (lf 1044926382142177288) (lf 13691363460) (lf 13691363460)) (lf 21475344432) (lf 135805324288199) (lf 3473789)) (node (node (lf 963857191877664914) (lf 7010456384819777716246) (lf 963857191877664914) (lf 963857191877664914)) (lf 1053962173398212802) (lf 140203773485287) (lf 1884262)) (node (node (lf 11208532131) (lf 12349374500) (lf 11208532131) (lf 11208532131)) (lf 8043744303020015894674) (lf 206716307161204) (lf 136351656640566)) (node (node (lf 131953275027600) (lf 936856486981271620) (lf 131953275027600) (lf 131953275027600)) (lf 140202699612375) (lf 3359035) (lf 9150593979034708475980))) (node (node (node (lf 9731940489) (lf 8781505937789120135176) (lf 9731940489) (lf 9731940489)) (lf 6778626117) (lf 132506789404901) (lf 128653061865496)) (node (node (lf 101715631349897) (lf 114359276273686) (lf 101715631349897) (lf 101715631349897)) (lf 1695823) (lf 132507192074449) (lf 123158993305676)) (node (node (lf 3691307043) (lf 12349390886) (lf 3691307043) (lf 3691307043)) (lf 1761367) (lf 1720444884563509310) (lf 131955623329876)) (node (node (lf 1515669) (lf 114361960628286) (lf 1515669) (lf 1515669)) (lf 123710025113761) (lf 3424597) (lf 9150621005030519259220)))) (node (node (node (node (lf 106663500726404) (lf 9150639028225121796196) (lf 106663500726404) (lf 106663500726404)) (node (lf 7010591510958326464662) (lf 130855440597066) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1876069) (lf 3408231)) (node (node (lf 12013723795) (lf 104463000387596) (lf 12013723795) (lf 12013723795)) (lf 127008023044291) (lf 130857656139978) (lf 8486457120597125791768)) (node (node (lf 6375596059) (lf 93469226123296) (lf 6375596059) (lf 6375596059)) (lf 7583965261) (lf 1728691) (lf 123159932829786)) (node (node (lf 15704899755) (lf 882806693846089776) (lf 15704899755) (lf 15704899755)) (lf 122610245001371) (lf 3162383) (lf 139653681234026))) (node (node (node (lf 204809) (lf 6051252706886319079432) (lf 204809) (lf 204809)) (lf 516151) (lf 127558718357668) (lf 3408249)) (node (node (lf 1237015) (lf 127555698065428) (lf 1237015) (lf 1237015)) (lf 113813212455107) (lf 69826438324327) (lf 8855491081263790243864)) (node (node (lf 2214797329) (lf 8191291205416773091360) (lf 2214797329) (lf 2214797329)) (lf 5839167571) (lf 17114800375) (lf 131957099724906)) (node (node (lf 16040452267) (lf 122057602613296) (lf 16040452267) (lf 16040452267)) (lf 69825498701911) (lf 3244321) (lf 8855473083357955145782))) (node (node (node (lf 1695889) (lf 1044931879700398088) (lf 1695889) (lf 1695889)) (lf 13356277955) (lf 131407143526567) (lf 3383707)) (node (node (lf 1253401) (lf 90170020102166) (lf 1253401) (lf 1253401)) (lf 44535388872717) (lf 140203773452495) (lf 2080894)) (node (node (lf 11476983971) (lf 104464611000356) (lf 11476983971) (lf 11476983971)) (lf 51132995510293) (lf 136905775456441) (lf 119860458373196)) (node (node (lf 450611) (lf 13289062470) (lf 450611) (lf 450611)) (lf 140202699579551) (lf 3408193) (lf 8855473095452583051340))) (node (node (node (lf 10805715081) (lf 1044943974328483848) (lf 10805715081) (lf 10805715081)) (lf 125907840311491) (lf 1117024664621465828) (lf 100065759117336)) (node (node (lf 828746454143238280) (lf 7674566195271317061658) (lf 828746454143238280) (lf 828746454143238280)) (lf 6375989319) (lf 132507124957392) (lf 131955086458956)) (node (node (lf 127005875364007) (lf 1044939578295173158) (lf 127005875364007) (lf 127005875364007)) (lf 122609976631447) (lf 140203773386943) (lf 131955757547606)) (node (node (lf 1499191) (lf 130854635290686) (lf 1499191) (lf 1499191)) (lf 123709957996704) (lf 3359067) (lf 9372062998708729348180)))) (node (node (node (node (lf 9463472261) (lf 9372063008604333998182) (lf 9463472261) (lf 9463472261)) (node (lf 9076653869361651826838) (lf 15571075166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13134604257418382426148) (lf 3391851)) (node (node (lf 7748434236364146507923) (lf 114358605185036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 126458200121538) (lf 7584194667) (lf 8043744270026546003992)) (node (node (lf 10805829787) (lf 12349341728) (lf 10805829787) (lf 10805829787)) (lf 132505178595533) (lf 958549) (lf 125359358771296)) (node (node (lf 7449485359) (lf 127555698294832) (lf 7449485359) (lf 7449485359)) (lf 120410617757850) (lf 3195157) (lf 8486421108292781178934))) (node (node (node (lf 10201669764) (lf 7674566185375712411656) (lf 10201669764) (lf 10201669764)) (lf 140200551833775) (lf 13208400242012121219110) (lf 3506553)) (node (node (lf 10256777044239291973655) (lf 7674728321559367811092) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 129207314784459) (lf 132507192090855) (lf 9372062965723380514840)) (node (node (lf 123705863905425) (lf 828753601907441700) (lf 123705863905425) (lf 123705863905425)) (lf 14698586323) (lf 17114783975) (lf 139654083887216)) (node (node (lf 8781505959783715651750) (lf 882809992917844030) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 123710025195727) (lf 3195179) (lf 9372062982216054931510))) (node (node (node (lf 113261375897744) (lf 936849886690279432) (lf 113261375897744) (lf 113261375897744)) (lf 13624729795) (lf 131407143297191) (lf 1245208)) (node (node (lf 18143619751945) (lf 12349259798) (lf 18143619751945) (lf 18143619751945)) (lf 114912724082885) (lf 8855513644349823500462) (lf 123157516910646)) (node (node (lf 15235113123) (lf 122056797306916) (lf 15235113123) (lf 15235113123)) (lf 102762974726246480931749908) (lf 136905708339384) (lf 128656551526476)) (node (node (lf 12282388643) (lf 14899675230) (lf 12282388643) (lf 12282388643)) (lf 9371954918371161129118) (lf 3547567) (lf 8043744303011894837332))) (node (node (node (lf 14027071633) (lf 15570370568) (lf 14027071633) (lf 14027071633)) (lf 125907840311429) (lf 136355549880550) (lf 125354526933016)) (node (node (lf 1270064574955216914) (lf 855785094605422618) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 14027448519) (lf 132506722107568) (lf 119860995244116)) (node (node (lf 126456052433063) (lf 15570616358) (lf 126456052433063) (lf 126456052433063)) (lf 135804653068439) (lf 140203706269886) (lf 136354072559706)) (node (node (lf 105015777091751) (lf 111063828348996) (lf 105015777091751) (lf 105015777091751)) (lf 7181475939) (lf 3318163) (lf 9371981935014948159574)))) (node (node (node (node (lf 10000375941) (lf 936845487368699952) (lf 10000375941) (lf 10000375941)) (lf 136901614297241) (lf 128108474425541) (lf 3342703)) (node (node (lf 1243039678253408260) (lf 7674566191972782178324) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 4765294601) (lf 7584194637) (lf 9371909843336049639448)) (node (node (lf 10671579287) (lf 7674701306558673305632) (lf 10671579287) (lf 10671579287)) (lf 132505178579089) (lf 8121147479) (lf 136354475212896)) (node (node (lf 7449468967) (lf 104465416306736) (lf 7449468967) (lf 7449468967)) (lf 6241869901) (lf 3227927) (lf 8486466144289054965814))) (node (node (node (lf 1207006482650996740) (lf 90169080578056) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 139650796011678) (lf 128108608643239) (lf 3375485)) (node (node (lf 100615985488019) (lf 7674755343157132083220) (lf 100615985488019) (lf 100615985488019)) (lf 981897982156300482) (lf 140203907735783) (lf 1753174)) (node (node (lf 1008894837821472912) (lf 96768029491236) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 14430134467) (lf 16577781943) (lf 119858981978166)) (node (node (lf 925745) (lf 12752191550) (lf 925745) (lf 925745)) (lf 140202833862871) (lf 3408183) (lf 8043744298613848326220))) (node (node (node (lf 5435957261) (lf 7453340364479616499720) (lf 5435957261) (lf 5435957261)) (lf 15235375299) (lf 8781695141208057757862) (lf 117657945423896)) (node (node (lf 101715631349911) (lf 7674728322658879438870) (lf 101715631349911) (lf 101715631349911)) (lf 936861435992506508) (lf 62129856716849) (lf 139650191573046)) (node (node (lf 15369281699) (lf 828759099599880230) (lf 15369281699) (lf 15369281699)) (lf 14295908500) (lf 2089087) (lf 117661971955796)) (node (node (lf 12416606357) (lf 108864402407486) (lf 12416606357) (lf 12416606357)) (lf 53332689952801) (lf 3342667) (lf 9150566961834990714964))) (node (node (node (lf 1812111379) (lf 7453151215494289850380) (lf 1812111379) (lf 1812111379)) (lf 1026932878448541828) (lf 59930565173291) (lf 136349643374616)) (node (node (lf 14631002258) (lf 15570518042) (lf 14631002258) (lf 14631002258)) (lf 14966972619) (lf 811059) (lf 128657088397396)) (node (node (lf 3288653833) (lf 12349423658) (lf 3288653833) (lf 3288653833)) (lf 1108003719927611542) (lf 3482023) (lf 131956697071716)) (node (node (lf 135802102669479) (lf 15570862148) (lf 135802102669479) (lf 135802102669479)) (lf 15369789635) (lf 3490145) (lf 9150621008329054142554))))))
set_option maxRecDepth 524288 in
private def p22944 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45c07c4b3381f203f404a839095e301c401c41c980f20722229c40b15e1113622684530a212cc62068510965f01d409c4b2d80a204e2595c53b0ae12ca61df83e8964f01d409c805103852c9612d82590a212c8e315827c96430cd41ae4b1f81ce00e258ec4c30ae12c6e19883888b5b01442d64b1980e2070a0e3c079038d2c5e181829a962b01ac54a4b1387ce04fa588c539077e15d2325c1190c952c3e09380c4961b132c2b84b0b87fa109a584c4b909252c1e02a8324960b04a411d4b03834e04a45554a5182522942580c4bb00ad2bfe0d381c295fb02140664ab7824a2ada105c62b0501081610582050a2129460da8a5095f70ff424a4af986060a4a576c019006d193e00c8aec8c97037c09c4649801a09fa2d5c14b02c5163e2c785aa8b4b02d42d280f68c7718ec11d4647860a0f52321c01b0061190611e823b0a7218ee0da85708c670f9c09e45ef8a7215c22c4c5ef0711026e01d85890b32026a16dc06d05b6010a2aec55d0baa0922315c25504a61442312c11b0271187e29c83bf0ae1187632285ff07c1186e0678ab2842f085c063461180da010210bc5410421083e1078509042d0dee1bd837c8167041405944198a2a106220dc51508350d5628b835486b3145c1ac43578a2e0d5a1a9c51706a51536289854c86a3145c1a8441d8a2a107220ac5150829105e28a84168c0f18cc30845c18c661702300c6330c0d175e32186408b3318ac2cc458f8c76163a2eac5d70ba916d62eb85b48bff18042ff45eb8c0217aa309c6250c35183631286128bc318942f045dd8c4a1772304c6250c11019e32780668bf3193c30645cb8b96187a2fbc5cb0bf116c62fb85b08beb18742fa455d8c961572322c6490ab91906320855c8c7f18fc2ae46278c8e1572281c6450ab9019e3138502802f019c00b803095ef14cc2aa4a4980ee2922535c53114d5295e12b8a569487006c5214af580e62a9a55bc1b5156d2bce08c80df01892bc6204800e95df14cc2a84aed819e00da575c02115d301a40204ae7823a0f6a2dcc4b90aed169e2dc85a68bbf172c2ef4ae580ba004c01d40b380fa03440594ae380160a0a2c9c14702c501262c98048955701e417c80568f7f0da43df403f955600fa570c1a300ad1646024859101692b7e104824295bb01ac56dc1a500ad2b6617c83da8b2b16540244ad783d2084a2c7c58f009118a632186290a052b5610d821295a7014454841c789da071a2d2c59f0b492b460d484da95572aac0244acf835213ba566c5d104952a7e0a38a9e9597069c1204ac18a262b02564c231048d172632185c88b7318742dc4ac780d6070a31ec06b0c7917462f285d08a931524562c55d0c5e190c32045b38c4a16ca561c04b1549152e2898331073a152a2c0c5810bd52b0628d85488be3190c2f84631837e091a2f2c6330c61171e32185e48b0b091c2c285c6957f0c6c27a4abd839e08d41144abb80d22a52326c64f0c9a29fa55cc77707621dc255bc2fb00ad176603385d8956b04940fc80c49567006c01b4ab18c9e171a019c019006528be281855d145e189a557c567155b1574517864c8c7b008402045b78c7a16da555c58f0c76161a2ecc017008115ee2ec80490af61652554c2ff07b52a9e00d8034954b00640184aa385ea015a550c591009116862d080488b3f18ac2cf45918b3e18ac2c845a18b261684059459b8c76166a54fc1b103ee05c254ec61d0b4d16ae2d581328b5b012c0e145978b5a18f42cb4a9b8ca2185e3218616953306b40c74a97811a040254ac01f00812a4e025804d04852a460a38170951f06c4311c14702e515fe2bf8622951b146c2b28a8b944a151a544c01d1479289e28d8a26847f0c0c1f4423d847e014411e4a8780a609022e2c4bf0ae5160e2c185c4950b05440a985108a970d4c2f5854b0b03160431b4a83817a0852540c51d0a8d29fe28d856694db29b42e3457d8c6215f42e8824694fb01dc09e436b8a520a241b54a7b8a6a08742aa45cd8296003a2c2c5850b9929e60df877e94ef149c2b34a758b9a16f632785bc94e702a41af4a71816207d22f3c6330bcd29be29785728bdf193c2f74a6d8c9e18b2535c46b0aa129a603a81c28bdb15f42e081f48bc7178c32785ec94cf0024005840c94cb06b40c545fd84e60b72195c54707c218c431985fc86470c8c027832a94c7149c11981f294c3145c197835094bf000c005827c948305240c540e384ae2902019c06f01c600ca2d0c61d0b41297614a8a5b887a111c2884a598aba181c31986448297052c0a6851086f714f41bd82fd0529295e17e829294ab0bfc1634a5389de13dc0d48a51860e015a527c08b068d2936282850b06f9050603780e7006104ee0a0804b0275292e297855494930f9c523c2f906512916028813c948701c401a4a4185fa0afa1c0c3810a0e0dea51bc251146d28fe17b83d5849e0a521e8c3d500a60f4251ec073006928ee17c83d694730bdc14a4a3785ae28d617a82be94670bdc14945cf8aba091c32086430b9d28c60b0815f001d28be327863e945b06bc0c74a2b829e062a514c62f0c0b190c3024a278a921594512c62d1447193c326421f843e155207dc09501f5288628985210a95287e19c833b001d28760e7822f044d286e0a781ab02f11f1e1cd83a906660e222a3c5130a8d0c3e18783130f8d) (q (ReplayFast.packedGroup 6 0x10da3ebc3ad075e1f5a651ca4f0a2132861a08510902f205c0784c9f84d2298264ec29308c92d365a68a20993712b45e64c99822e015a3f1c1af09e11aae24b84990fc51a6e35582890d35159e29385669673049c59c4c518a463142613c06f184d31761848c5c98b301fc62c4c4b98962822600c4991801316e0088c5a81b3046406c4adf824a2b7a412c0611049325e1198a76992b0e845cc4587823a161a649c1ad148103ee09180fa945706ac5154c9185860b0419b825106c5323e0d78056991b11a42a84c8b834a05da644c0850006002c5b78280990f051c0ba4c85893a1052641c50f0429205e0658afd01e5203603680448fa70f1c5cb47cb873a205a3e4c7cb0fa6127c24e87c88fa71f2c40684a10fa51f2e24b849b09321f2a40bc3a50dc91496294851f0a4a205a640c5410a7e0a5a62ec2a118b931fe29f83fb08b5312643b8c4914110dd62a08375042931f600c808501b602b263dc6bb0d8a09ac35e4c798292058a63bc337072531d60918b6698e714443158c71880e003a545c51b151531be2218c1e98db01bc01c4b2b84822cac11d4c6b88120ad424744d5841a081c542851104be003a269c4d300aa1352634c0230081319e01c8037009e001c1494c6589421052605c51d07ea302c2a34c6383ca10b25d6c39d06620d42545ca8b0ac520c60bd88308afb15f42a643e5975a0f922c8c10500c61642630c3470a21317e0bd824a98bb27cc1518a0698b7016c01e4c598022027262bc50706bd3156285836298a70c6c61f45f78c6a15322d1c3b30bee168a628c4ad0869313e2c0854c987b30f44b34c4d8542274a625c29f13fd31261508a12988f05f44bb464d8c9a2b02622c52f0aa12fb61ce8bec988712340c64c4187f610a2427c50b0a0a0dfa423c84f108d30fe23c847707f610b2231c46302fa06044ba84ed12c1118e49c895502fe13b449f445f88c6141422f4c3d82fe26524e3c29f138d30ee212816298730e44080489b81aa226a61bc2b7091d29fe1188a7e8bc7271442a436b865e178c1b54c358ade0862619c52f0aa5271615082a3138930c60bd817d109930be12386558baa1952427c17b109d178e2f18350985b05fc0be893c98570fec2304c29800a05c2613c039026a015a53aca750491309600e80369847001c0068c21943e0d8260fc30505293076225862295bf06c456f4c1b84a20afa60cc53b0ae5305e5428170982b0cfc609c25f0a21036606c80c69823042c04080d10b49303e5a6854c981b0c04244825f05811c461c6837c8c271c441ce87008be7184c2f94c0b8c5e181420a4c09897e301e29b8570980b0cd4601c5410a212ff62508bfc980309a45ffc3f708292ff6133841488370cdc1f38393166e2dfa1a6c4fd069a106a5c9c3fd15f62e4c2474bfb856e0b8a5c6c429084e00a45c64ae380062b8a5fcc233049128be011804691bf05a44b445c58a6e1712443c3f50a2a28ba441c8df110e0b2444148df85960b3446f4bf7975a0f8a5fac5eb06a12fce25b84f0944f144c11a8a2697e30fdc20b4bef85560e225f6c33106a529c62968a7097d711b42a84be9887614425f3c6270afe13825f2c62717c7182420a4aad955a15925f0c52117b917b62f6865297bf2f6c0fa4bdd83ea151c5edc5830c712f661df83ea96b72d6c2814bd797060d425eac4b909e92f4e289854897a306ac0a78172979f0c0c52e415582aa055c288482580ba018c4124bcd8a4615925e5c11b00ad2f2627681c4978f01d45e2c11d00ad2f0e18282989783068c5204bbf80162e8450f80ac977b12745cd464d8c9a18b25ddca290a8d0dce19f837304b614425dcc029041521f616582c910f92ede2898ac514412ed62718bb38afe18d25d8c3050ae1238615188e08b77172c2dd4baf836208ea5d6c5ff0c892eae0d881709753069c11d4ba7823608ea5d2c029001d2e8e1df823c974310145cfc53f0a212e7602a804f02e6001401a4b91823e02340664aa186060a62512c2fd172102de0828aa1016d072e09081ad047507160e5804d0389159e11a8a21144a159a5cdc3f5082d2e661978352972f0cf41c94b95866e0d725c9c1af14812e4612b82948c33079c2aa42858c02186213dc27b000e0a125c7c6270afe1392021c06d00852e36128827c971715445c4c50508512e1e0f28428970b07b4286842c970717ac3224b81844215525bfc33706bd2df62e38605082a13f41a84b7b866e0d8a5bcc33704e60d8a5bbc54107052dd62a0821296e70cd41b04b718a1610a4213802904a609f25b7c33506bd2db6139836496d707440f64b6984e610b25b3c08701f12d9618d83f096c7150405e821296c30ff42474b5f856e0e425aec401001d2d6e2f3835296b306b41204b578c5e151a5aac40107fe003a5a9c33707212d462838390969f131402b4b4d8ba209225a5c31b07d12d26184812d07d92d1e1ca85070aea2d160908b3291fb0ff421445e18bc217ca46dc2f90642015a464c5390af118ce03480568b37093c149411585860b1c12882e4821f0454085810e822b0454463811311f90456088810d022a23222c3c0770c65043e087810d11b500ee008805b007602ce059859b0b0d2d0e201848e871b047c04680f881f70e3407d4b41812603e259fc071167b007401a4b3b867a0ed41c84b3981e6031259bc087166b) (ReplayFast.packedGroup 6 0x376e03e80b49bb3376441580d71199376606880d31071375e12e82be9bab08541088125018d374e6898d739b6635ca61ecc3d10b136260258d889ba302f45418b751b9f06c40b94d5b9ab60e5a6e6ca251aca0de26e5c1b509b5372618182949b8f21dc4d8817f12ed261e4c58561130d371611787b69b8701541204ca98a2632a26e0c231049136fe1fe8b61092a05246d84d1383a2300a3efc2bd16c1085e10b820e89e728e460f84f28fb71f6c68987de97bf146c5ef8ac08d331a644584dbd8a7e36ac2884dbb9b5e144259ccb3901d1257e0c88db116c120f64af883c9b7308546dbc0910a2136d6026804b048136ce2a08ca09b63125425e818a9b5f074c0ea800e9b57075c6d542db80460b6a6d6c12701e130b6026804f09b5257e616895e9b5707640074da9934621940bf896e9b4f06cc0b94da5931227b411288fe8faf0ebc3f846a18fae1a826d1c967128e05f442c4c2d830205ec4214bcd90b6265c0bf89688fff15041a081d90a2115a61d38a8a875b15a45e687ff075a2012541c54115051f7628782108d331a6446c47d9937e1a964ca8245122d1a863ec83b10fb91a6606988608d2f1a5c35083b10d311a7e35283a90d3d257e4af8c2d10952dde0618b769b43170432940898112022c2884d9f823609026cec16914c51ed611787b49b37023c1bf430d861a366a3fbc51d0fed366e13289f89b330d0c16042af85c204541578a549b2f129c5134d958a7a11726c9c37f161e0de26c8c51b0a421ed26c7c47913b124f61278296926f0fdc242483d907a24dc0bf893c8f830aac3e04d8d8466091a65fc515197d362e1df8c088cab19542b24d89809e0f6a3e2c7c5073a0e7c3de47c58fbe0e943e247db86620ccc3ed4315863a0c5402b4d878a2615226c2c53d1b071444638c40518e1340e699800e97e30cd41b18bbd805209fc2fac00d02c5105e2fa84168f870e9c3e145e189321782514c0290b55180e24c878c8bef12fc60484f1160613ba2fac6090bed17862a38a2917e10b562f082d48b13162430143b38466129c6814049809217d41d946018c022ef26c0c0250b2534e669c849709321dfa34bc3ad075e1a5a2e9ca5917fd13962e984e49aff0fe429584a51afb05a421b4d7b8602304c16345f38be61212677c00d068d33b66768cee99a32c9414d49f78a2a3342305c26b0c15224613289f913ee0b2c4484c178366305a6bcc04f07b1174e2bf85d29aef014c1924d7589460e9c67d4d73867e28c26b8c091019135be29b85729adb0cfc6654bb3976613926b5c33f0a2135a61318bac8c43129c65e45f98bf218826b3c5d70ca2158a6b2c2ff0581358e1328a609ac30cf46a047c3894615c2215c3fb08551ee63e187b89abf1d2c24d87649a170014006827c8f770dbc28847b98f760e8c1cd87b88f771eec1cf87dc973f0fec5cf4779874e342a3a8c77909361d426aec765092e1d9a3ccc5210a3a1e62627c3f9086d0d5662783549ab70bfc1ec4d59865e2f5a658c4771961355e28d85210a3a1eca6aac3351995248602783d287bf24844f383df13d5354e2008158998b33141714d5180da0ca26a7c1a30319027604e85978b2e04ca6a6c25105811e3e3c7849b0eb91e2e3c5849b092e1d626a5c78d092e1e426a4c78d09361d6a6a3c4690aad35166178564976b2ed45604d43895a13826a0c46108ba34fe18282929a77097c213478b9a761e2a69ec251058934ee24f87569a731e2c24e877c9a6f128c2784d3588ea13da699c53f1a63101c2884d2f87620eb43f94d2d8e3e0e6c3894d298a16141c6944d2b861a0f82694c16d08c9349e19b835d16fe0944692c02704fd348e1fd8467084d34161fc8d049a4314f42884d1f89321b1268ec6f107461c7a67ac337005200941b14a9b895e33d454d8bcc8df31bdc1cd86f89a37128c0dc84f49a3312645dd8bfe8c17182c5ff4d1784d22fd6600860b97ea182a68ac3311a270cbc3f84d11894209ac5eb4d0f873a0e8438742c385ea0b0a686c0290501342e25785230ac534261988bd696fb09ac5be47c3873a0e941d087c285870c6c1614cd3959e334a671cce30c1534161448d049a0f0e8436b4d058a8e18d4306843496bb10bc214827716b92b3e56784f69a0730bc65e4ad195a213da680c53f04292fae2998bea97af145c5eb4cff86360fb267ec31b09dd33ee297857099d733ac1604cf98042011a609c25d182533de23684ee99db12646764ceb80aa013c6754cf587f212bc2424cf389de13c40d28cf180f2070a677c77d09421d5a676c49b0ea533ae0e18cdc99d309f42164ce799ce1b841d186f899cf0e941d086e699cb0bd41f44ce38bd60d62670c0f5172d337e1fd84670851337617a830109e9336e17a82c097072e0c1ac4cd984ae0bf41604cd793ce277c14e89da99ab12bc5e64cd38602136a668c3f70932333e52c8416999b06d427a4ccb8a721442664c2f50651331e29e846497ef0ea45fb4cc5858e0bd41724cc3845e2d32660cc3f085d152628f8548997f12746544acd959a151a65ec5270466159265dc25f058d32e629b83fb08c932de2f5860a995f0c040d78cae996b14dc2324cb384be09442134cb182ae05242144caf831a00341634cad8a1614141bc4a97823e2a5a655c077065132a62eb862f0a99305660a82c6994f17ac1ab4ca582f6))) (q (ReplayFast.packedGroup 6 0xbe427a4dc59b8a21a415089f89b8b0a7414f8870875b159428d83ac8ebb12843ae48bf830225623d9c22f0f651eb611787ac916f08c411787488d1308bc1188688910308c46e2487f818615041be487d90fa22da166c87f117e0b34440487f859e0b2443f4eb788ea13ba70ec3051c3a115c006829a9d6b001c14a4eb380fa1682758c3c3163925a60148282929325244b4817d10b53abe09a83ea9d5b07940324eab82e60862552c07315491e76117879c9d5308bc3d14ea79bd212f4278486b85420a744354ea5971a09ea751c1e706bd348619a8d209d43086c5b54e3f8a16141c71f4e9f944229b65368a1c9d3b02a45b745f389ae15c21c4c2ab093617cc1c44e9b8a12143422d493b8a6e100c49d4399867a0e6274cca2514720b8262ac27318aa2da2698c5371a613a5e00583431cbb0e5c72e83909d2b1c0c1d0871e9d270e8437d4655878e17ba30ac2310caa37022c1c5830c293a4609a83c107d5174e24c85d29d1f0f3458e46a986421aa241bc83709dd1aa609b83f08d3f1a5c34f86a89d1b14fc10c4d9588f23652745c403092135f62958d7c813b11b467b809d09e1322e7228c8b09e13a262018e69898e124270ac12907a536ce11785ce9b27366c6c94c598472031a600c25d07160b1a4fdc211042a04946dc8c05018d258e19b835f12830e5c63a8390840714442328a85040524ee263845a8c93001432442038362080c0b848cf85462692463c27306b9211e6d9800e908312fc2338e1509dd20de18388ce8b2f14e41e785748abf08d4290810717b62b021a4c537098e1172083c16913f50196032884710810196032817f02fa2502032c93b0302258a030c06100c9027e0df876680cb018c0328836813b33ec5818a6e80b70d241ee8011013e04b404c855f07ba165c02d8011013a2dbc1f88b7f07d639a417c83db024e04a4463409d80fa041404e409f80b6041c04f81328b2f016c62c81030b2d16261ce833107ee09ac63282ab0b112eee5dd8c009d0f2dbc013835c9d0b08d4741c1cf044d2fbe1998bee941f100c5074e8186360b7273fc4b716851f7628387dc9757051c1048baa9cfb134c26b83070ae939ee0d7818c9cf314ac0b48e1e9cef0bdc14c4585943a08bc2c24e759292265c0bd89688b630fa403b83ea8b1b16c42c640d590b2035446b4e7382ee05cc0ff8a84816b020405a459982aa062a04fc5af0b32027a738c2ff183539be5b7812706be0cec0634e6d84aa09fa735c15514c939a61f580fb06bd399e08388c69ccb012c02983269cc702440664d4d85ea3532730c0f91cb3000c72c4e5f839e08a272ec12301f1396e09380ca9cb3002c13f4e5795120fc272ac0730071394e38c81310cc928ee0938a3a83570fec2348428829f053c0d581709587021456180c49ca32a4400d804d00610bf6714817701220144062425785fa095c14d4c2f993606fc61743af875e04c432f4e4f8e4204c43364e4d84a23592725c2b7072d39261dc83929c8f02140644e45836605da721c125019533961db8ce50721390605e80f09c7f12fc22d4e3d843a14d42a94df5843607446fa8dd09c77127471cc51517a613e46674e378a362f4a2b1c51d095e158a12fc50b07260e5c12f8d649c6b14e42b883c71c670bfc15f4e318a1e14241be4e2f89462a32716ccdd0976123a715c2bd07212ed625381bf1769374610d8dd08bdb149c2f68a769c532a140ba4e2788960f5262dc06f07e1055e0c7818b02ae123a059c0b318b538961fe84909c4712e42784e21897212422edc5c70bb507c64b381f1137d123624682c093f7073c0f94855853e27ea421c8430866215270fc1cf045e07ca161cc550859045616181149c3b115c6d34d0f81a2387249bc499126d1be668786f8995f12346574bff89322ffa06cc08501b1087e29a821e977f00345df4c8d8a62323270ec1051bb5386e00d85cc9707145c5c14e19873e140a268c53709a215ca5d9cbb30a8d385e0df85ce9c2b302425f85c508ce2c0c2784d63874a358a709c02704f938462978b809c1f0b244964ba7823618ea5a7c5710aea06d45d34ad189862d3a467c1a9178d22b61dc83ec914b2b442774889915a216406988d68077241445288890076233a706c49114561192625cc4b10ed382e5128a3905b93826060884e9c0f03041bf8dc906f9381606082149b6736ac6d941fb83f61442701c0b9042938062838509012d37fe1ff8271084d34261ce8d089bfb1434282821288ab11542884dfb874e0faa6fccd9f01d1256e29f846092af253c4ab895a9a5f0e8c6c347d79a5e1f5c3fe4d6b92ca05f442848a1880222823fbc5411ad5149629287f6988f256462388769bef30b427a4df5828e2a0a6f9c1d1174137c610085109bdf12f46f484f499430ed45cb422b830a03d41154c2384e2308a507c4b70921282e29e8ca0930f261c4c149fd93fa276a500ca011415255e2b089569403283c2b089e493fb27f42b08a009ac3141c6b04ded88be365452b4deb8346063a601c33d18051fc602a87f09bd3068c0d484909bcf0ff466f84b7178212426f2cb8d16c1378e0d1818a9bc3088c4df4d77809635da5f9c46717e5377e6da8afe8fe3013c0e1411f82920642046c11f011a03123e0c7f10f821fe26eec25d068d3766128800e914300140068ce891373764450889b1051) (q (ReplayFast.packedGroup 6 0x31fc2c94e5181c207f472841c9839201547914f3987e204741f44e6787fa132478b48eb86b6293a1c4c39f07f212941c448cb8aea0fac5e383e8918b014c15f4187864213d20a2c1450332061a2d1c3690b450436086810b020a0444475410d918a040c08688ca918b399c4624ed994562a641084ec39e721bba246c30109192e76761844b001a2e740268172949b012c029832888df3d0c52641fb9db200d204dc46f13b101fe38183a50de101766d581fa8023004402e807f01353d26512853d06f915ee081857a9e4701e41944ce3863613dc170806b1a1d31961d2826b19c63192687c2e118d20b72530c78109421d6a301c6030f01176e2748e24854b29842ed82a48e7308c439c4bfd87ea2ff2608cf0308c92f66463850b16d12dde23b88fc952f145424e85d6870703fc07e8a97012a002c02982950705174e06f813a8b5f14542e9459f824603f22c8c539049e2ec414a43ab80de2a9a049c0ff012a002c2a0809301fa2a5c029812316ee04847918294826708bc0e78a21169a2f84317863901a2042403e8d0f0b9217542cf8a1d1cbe091c2d781931822018c2c883ab02652e9e29c83bf0aea2e9c5ec487f878221fa666c241034e333211fc2f7047d3d1e0df8734849317441244f458a1a142c04bc0c1012d3d0e6e4884e9e830fac06f81191e7913262648b429e7f3b7c0d889f097472e8c32048cd907203844664f3d8b6204e41f54f3b887a0f526fdc12d1bf53ce61d1871c9e6f08bc72f437b867a0dea79ac017184a3cbe72a82e49e473b3410c4ed5863613da1bdc37b07211f4e1da8b4a8e230cf41e387d30a721c4274bcecd04293a3e72c8e5c9d0f3cbc38d437b867a0dec5cb4ddb981a0e426e2c2310c992d060908b409ae732841da8d729b730ff42148b8d17251eb611887ac8cab12e432a4bb1879a2ec26b9cb3507dd024e04980fe8f47148428d87a290031f5c4004b7d89422df25e3c0771e4510de291843685670acc74b4b13823a2c4a5d7c50b178d17de2fb85c4841308245d7434988060d22561c0db158535860d38d9e8a4b15142924d338a723a3a647c3351d0d320e0e88d728a93145c2a44c3983b236e2305c4990c152f1e1a18d608a4b146c29241d783ae34ca2d1c5a31bb50c162478495060a323a2e6c3351871009601285cc834b06945e340b5821602d25f7c2f51da927c62838c82939b37145f789f08bc7178c4e64f3390b22bd44e94f31836205da797c1310ccd37066e085d18ba22b02796c22f1e491f0e2e081f28bf714b414483f502d210e21f0c5d7062617ec5f387c307c13cae29581069e530f2458e4f2782da0562792c1cf14e12d6e28b8b5a95fb398c57e835e96fb0e945be4f2385f600f25f7cbef140933d619b8cf50b553c862d8832707d13c7e1f88a8901d53c7613d828100460b8221bc3f9095e10da78dcb3307293c662638b4298b314ec1088c5904292fee15b8941068a02b4013801f17f53c5e24a848f035e136241bc83709ed0dee1c6837a9e2b11b42144eb5842608540d88eb49e27079c57b46198a0e1862788c1bf132d374e0e88dd29e1f2a146d34f0d839e18a2785c3c7067a2d7a784c6071af9392e175850b1c953c1e67884ee9a570e8c69548a9888a3912453c4cf0ae120a6454882902fe229a782c0f901fe048c1c848dd91062372781cb2505253c06002800901593bfe0d88b04965b01345964efd801200346858b5d05013bee013820a9df301a40224ef78046082a31dc63b0ae92ebe0928bae8b07041c2c18d7c9deb0744681cdf31a053bce59282969de30d141a18a309327393c09d8916921312e429c857290131f5c4044903801a062c0c881af18d5240629b852f08e920ce15b8b089063212c4c982a3131d20be4178831106605f44844831830220c2417c903105e05fc4804eef8012000c0b1497992f225740be887a960312e42b944bd897a2c02632c26b18c93bb6285816104f210b2775c27506c53ba60e8821b014e07b25b1c1d104362d8a748c1d104362d8c74882409dcf009400d80ee9303074410d8a8291f7270c4c0822511f53b9617282e104a20b1a771c30f0f212f1617f8bc49dc314fc1094edf8a0e143c1094edd9b4e1242736c05102e5158643a88790ac221825f7cdc5054621b216ac39f09360aac16a8bee97bf2d84736848e8d533ac4354805681ab035448b4bcb866a231a54ec4791bd9177e11a81cf01622f7a2d4c32f04d60e941a8458b83020a9a175c2b709290b2e16e82ad8c220b8a02fc50d0a0a084201ec1b517950006175805f05960e1c07b85a9153a177c2c582ad000200f23dfc3870f7d010e16c8043000e336a76dc4d309b20c0424a4ed9809a05c276bc14717493b5616b83269da7068c0e14eb5950a05ca5cec035173a3ad2768c3fd0859310e0d78c429d9f024c04a8ecd88a211642884455889e1152765c5710a0a123a694c1d71a5234ca6f8c1d9012237c2101c0fb04053b26225817285370c1414d4c3b828e30ea103c2070a2218ac0488a1f068d2c7e0378b1e9d8f2c9414a4ec5811e36da145c28b14713b0e2258b9d05293b0603880569d7f2c945194ba58c562e9275ec127018d3aee02780348b77066c0c385bb0969300617f8c009d7302ec1094d4d85ae3532145c00714790936219824d05e20a2a5f4c44117d12b4602b8ad1163a) (ReplayFast.packedGroup 6 0x334c6714dd7801a001c0b14d9998ee0bfc6ba4d8397a2102c2484d7f82ae124a6bec0ed01e2006451e4d7996f6398463b4d75866e2502095c0c302551bde1cf86f69a37012c6bc4cef83ce0852672c35b0a21338625b84ee996f0cdc2884c85943e36f2070c21101c2086263fceef068d2efe0038bbe97ff02ac5ff4c5d85ba3bdc1704c579c321bda61dcb2f07e1305e53483f0810f021c07f403d826e00f2608c3bf16452ffe052800e97c707647014bdb82da256a55ec231151929c64428ef4944f021410a45df987237522b3c3490abb28ac744454b9d261c5a259ccbd1a36363219fc33f1b0910462ae8dfb155d04ce6708abc825f0cc420840498a42177c2b38a271b8204cc08482f3096604bc2a580488bdb3d241c040b18162073c11a85ed14e12ac611a8a2315622f6c53b45ed8b7e17b42e48bdb874e397c07a8c769687053c6f6492f925e2d0a0aac15503212eae27383e8973b0c0c7814b57878a3aba5a8c1311985162658085890ae12d1673e857296570cd46c24b29943e0d7a591c8cb0ae12c3629b8d82953f02a47504a759cca0fb2019c03303d929160268a4493f7111421d89fa945f15dc08d8b2a943714dc2638578942b013c0298138879b0f3402b492b9246383c4954a07878a15d2453c539079a229a268c23709a12816117813114ea3c924faca2d153215e24d7c5cd043126a6285850f1821262e035804492fb128c6be497b8c3e0efc59482fb1e4125161dc8b5e92770ee47248d99072920ce25c82b7106630dc0ab8505126306b4580492f94ae11920e5c4b90b7215c428385050a760e4c0e58e2092532d44437448989720ee443784890b72141c29d8e2103963922493c1f91c85247e1dc88731e42141c672491d8a7621ca486cb7d16ad241e1d08bd291eb052471048ef8a1214340e98b0114ca3882476c18d1cf606b42b948d79a1e235c020406986362d2c1f882af00d22ba468788d7800e2952469c4031c1921ae0118ae888233c342088bac8b1316240d68157117a39aa2c4cb0910d63882155c4b909de388c765848f1606141458040a384d60aac2c48d75014523460048cee917b141c6eb8895161922e6266818a808f011c517801f06c522ce15b8b45072922ae23b8428913f11dc5c6489d910a38ac00744898772142c2828391091221ba439c3b9119621be1dc857090d710247194855898e301a41dc3b907d51efe1e3837c8dc301e456d45f9810a031a2e6cec5018d16861978b5a8b2f07a444d44e384d20fd464f8cb71909138662b855088c3241c41d817d1219116610c850f06fd113e287836286d311c4032430b87ea2f8a0f8c1f111ad0ba6174894485e306fc4c642e98866252a167c18110890b261b488d8850b02a45bf4243840633b20fdc1fb10e6215450342078a1a14242878461182e3a6a101c48f092a06bc2cc41fb98ba21ac437419b9afe17e4271419389520c2c270417980de2cf41b2402581120d6c01241518802051c21441118472165a083c22f020e2f6c54040a397fe0a1449b407d973a005400e824f00fa00d401b804f01ca0a54088829280fb00741278b9d002a01f40518a1b127a372414a8a2500aa014c0bc800902a2054c77e85cd066a332c12188fa8147309400e8b9d002a3aec127810b08b20a4c19a811101462a14007411196de042e620828080fb007401a824f003a013c6d58295052605b42288846802b006c0a3803503f601340278623002a2e74228810b049e36ac4238292802b051c00d81fb006a01343118015088a113c03e801b006a074429f88dd15663d0c2888a1f00e6013c2ec8db51276042c7728b228217006c01f410593fe282414e8a1281670b24469407d8036051c01a801503f60134311844f03a2211c29f88dd088a081c01fc42702c5005655982e9002a03944e7401585d2176444982f105d2066c0c9801b006a01343118ab3028e07ec63f843f0a7e033c0f780590756005444e892900fa0bb42d0810b0222044c476891d0406249a00ac2f105d2066c00d85d9028e07ec5598035009a188c63f8c3b0326033c0f78059020a02cc45e88b305da0b3c00a803e8167041403e80b30b420bb43df42f185d2006c01a807314090ba600d814703f62acc10d801b006a01343118ab3028e07ec63f83ab00b201cc0f7853f087e064c61d819b05d21b8406788ab113e24c403e82f10b42042c08988f511de080c49748ab9566033c0a3801b03f607bc01a807300b222ac1788a14915704142d0807d11551b8601680e51e650ba60a3801b03f62acc1d5803500b2064c0cd829d05d2033c0f78923020a168403e88b901ca27220cdca430336234c0cd83ab156600b437080e511ad1b860768a9f0dc1066e52183ab175639443ec4193833628ac52188d10325066e00d8147006a01343118ab303f6290c0578f430336051c532419b8326066c0cb897c832726cc0c9898a91a3290c0d0819b032e23445d5897a91eb0414088891e912b0e2c17f8dd68f7f27d416788948593269c4d289af135226ac47a82c90f7d233628a85170fc91e8e28f87a2908f1fdc423436993d60da44ef46e18dc223327a1c53f11c937ce6e78ad59b4e3062472c1d115a923762888885868a0d0c007425d84ba37ca441c88311ba221416788e49e4715cc1ed46e1848a23622a4c6e10de21b8c3e5854898ff)))) (q (q (ReplayFast.packedGroup 6 0x3bf2041c5c7025d019e19e85390f7d012629081930a8e18b4511804908fe188460886ce8093064c23e80491796020c29086bd0d96125c1984049810614842a3862d1446064c69c806700922edc5d38f6303e911fe04186ca8093019c0c9804901063a74608847e80cf01240c980831d3a34e429080670663241c361406780ce0cc223fc5210a8e18b451186e286631aac5db41f58e461884393408388fa064c1b38049019e1f4c5e587010d7a1b0c29085470c5a16f431789070b9208bc79b8cc30206172429081cf1e6e11fc0fa8083066216923e9c47d0326148402487011d3a019c68f8bd280cf14842a3862d0a96073c03386bc8e032d9418d87d3169604dc46b82ae88fb064c380847d12f63d9223ec7010326012474e85210a2619045b685470bca2e8c29085470c5a288c3178513176e346424d878f0e9e32f4198847d1e192e8e3e5897d92fa1d2a5b6c3b51e9d25f624d8c5692f7012474e897b1b2d190629c8eb11b162c441df864117463b1c7a64701832614840248e9d19ce346438086ba926f27644e984ed13291c0624d83a5176d1b8e38086210e0912ce0548b6c865f156c2a441938092033c7b5832f09661b2c1ee855b032512ce19789371ed61b8c29085470c7217543168a230c6a18347b9831b096625f43674f738d7a0e9435d432f865e2edc24b86ca9ecb14843c58bd2865f24dc7b586e30a42151c31c85d50c5a16f4511862f1eca0c6c2598bb7065e1dac4208e790ec53d967b28bb69a33357c5e949378a42151c31689371a722edc68c8f630d89346637186bc926f3dac29085470c72175431786171ee60c6c3628d1904c63a041548937094613d40dc822f048d3dce3718f730a421e6463d8d189ee7347c5db4f6b8dc63dac7b8c6bd07421b0a7b5c5210a8e18bc5e986bd065f1afc197847f8a42144c23f4f5387f63d4a7b2c5210a8e18bc289849b1abe1d34197847f9d3e11fc78646e380921b8c05483650a42151c31685bd039e08bc66181f5025a02bc78f46e3809202a47b28b6d0dc534be0b08c208dc73dac5db86e30d7634bc3614f6d845e18c27b5c49b0d753d9602480a90d8a14842a3862f0a260fdc68c826306c60cb478646f58dea0a2437e46e38e0e0e8c3714e6186ca3d940bc8e609ecb0d7c07980ef067604d40664f2d9d8a28c45ae4671893619c2024c6c90d7201242a282231e5a07140df89949e5b01243654d8f87f634825a8c2231b1d01262a282231eca2d4432b85210a8e0f7431685bd0c6a18340178f2d0d7a25f402486ce92fb21043638f6b07f225f430f4f2d9eda3cb435f4b518d862d4432b4f6f84e236ba7b5c6c71ed61afa7b6cb6f15da21627b5c3f902d20a2421c4f659eca1b127b4c5070ae93d9e0bf898c9ecb14842f08a210c72175431685bd0a4208bc70f817b048d33561188cd49b2714246c94f63839e019a1e6c3cf07992a96552829f10b53d86461887701ae24d2373cbd90f151b9637386e48e13198c79687089ebf04c438e446f87f611ba608c5391821041e28e81068b23164449e4f5d892e2ed25a0c50916813d6e18d82e491d7094c4754bb18a722ec2589c07716253b161ff8ec4919b144c4664efd8a2a140a2c1c52b0b05320e2858c829ba3001477e471783a23742305c3a50c15126674384990daf198c09887168cb31b5c09886589a2f272c4e8829d13a92eee5dd84fb1a2d38c61ed8f3c97472c441df8ba3024a38c20e0c53d0a1a07046d74d999aea0b040298b671b311ee63dc8ca89683143c5a08e489eb318ac7abc027050535e60298d789b2f365c3774f558a2218ac1ad8e129b0b08cc4e14c8f866a2dbc64780a51b090d2e45b824680cf144c1fb8d190696019a069c0d311d135b62028d6c83830a3c23241938a42151c31c85d50c5a16f431a857f0c5e172474f8cc3045e3cdc70f824702061b240cc81c10326163a6cbcf250dda365c7a54b4f87722d3c4564f538a6e23727a4c3391461270619d835e836706cc0a881708def1bf41d087188dcf0e6c37346eb8dd61bf2376c6ff074a1bb22a4c7cb0dee1522377c6ef0e0126ee38083a10e3900064de89bb138223dc000888a8bdf0f3c2f74d1191121a244df47b384621eca3cbc79717a51e667a486fa8f2f13ec290851d0f321e5c68887a88f3f14743cf4f51951210ba7a7c33d172e0e441c68cd90701364e2878d929e9b04a409283809e971c141d286f29a0f341c3694f49874a1ba27a1cd1f0d913cce0018e5c9e4b1b4c1d286d08f3f147c290879e9bb714146ed4b4187722d042ba46ef874a1bba77bc3a10e413b76262853b140e1aa26edc50b0772376c4374ec584de109a75cc2391d713aee7128afb1d37132c15f4089811202b2749c16d042139f629d8b450ae606cc10c4e7b8682381a262c237098a3062721c2711c85399624f87549cc3395c0794e0d87fe383202fc5050a1a142c75a8085018e0144092805e9cbf03047074e5184362f8c5184e4387f609e46424e2b942a0fb243fc33510fd13065e88edc897712ec60d405f880205cc02f445d8a7e13040b7845c9c0f15047034a7d9aee29f2679cda719e538665598c25085d383e51883ff1ba52d76217826f16b938362008bfe9c0703bc1d580ec88df0ffc2374dfb863e0c5c02b4ded809e014c09e4a078a7608e450346eb874a1baa669ccfd0636) (q (ReplayFast.packedGroup 6 0x29940288a3587a616e2447c0f7146a223a15ec2bd17fd2b160e880a1158a07b259bca07077e3cf2562c0b917c6005407748b988a6003c609848f11721252502cd89152d0b2e09886c284db09b460982ca916738dc5e9851d0e591bf6459854c86a71be41a986fc928b144c56247158e2a1c12397c7370e5e335439448b390262b123d4c54d0a8a144c3ac854915891dd65a0883b10e607b432ac507166e3922041c0490a2619543d788b30ab61ea42a3862f0d8a12743b3877501061d12459c0490caa1ebc40987a917a519563ac879711661e622d3c75919ce175a07ac04901ea3c2c37c87a9141a2f4a07ac79f0a26151c317862d0b7a020437c8a0d0bad02062e480490a260e1404085d711aa1d0479b80f514390206024847b0102341a2c4c4b91c4613bc6f1800d1469040e25c85390caa162207bc4b90b1102062908cc3039e3a7c1178f371c3e2f84081808101ee169c0a248b39e4a148435e890d0d75204e35e839d0d811ebe1dc894511663da23d4c51d0a421ea428e8521197e1eba33bc6770cf902c6058870c8fcb156c3f2480f837234da3d3c2310f4d202e33f8a050ee103d60c280f51c951f965e984a10d751f36098871e8f5730b40c343a5919a0124301880f0f9a1f9440587ab10262f5c25783a50a562ab2664c453196d201e1fe8159100d326e3ca8c9b0a2a1e0264dc88113f21e1c2eb865119361e4238ac39d0e2932464d388b48c8f2894323848e860f0c1c1ed4bd78f5608cc4094b83880628ac22a849080b7016c3364b3998960d7417b85071e0526a62858507135211941818a1505ee0fb2384c7090db127e63c8849d0f01224e491892d054620e23eac7d5082627e23f7c7ef1d1d209e449882695472f0c73b84ee93c32894632800d13c126165d281ec880b27544c2430b8c4e0c2c2024a979e7204e41f84a0d941a1b2a11fc23f0531276e54b89da9227082c489827a93d736b440b4677893a19da4f4c2791edd279e59c83ec922b100c2648a410929244e1408505056923de17282e3149a01cc55148d5893a1b2a431ccc905c520d611e89ea8d3f1a7c43147ef9a7a39346bc8c908b5f0334074410f906a24544894001821e235447b80810001116e3f487e7095e1fba202c5af10290986202826108b50d363138b8317ae18241a6490388120ad648182b48f4f08bc3d344d9809a013c26c49e18812315a3f0c2311d511f0e0398c4a8f7b149c2b287c30ca51d863b084a10e950c463f087eb06221ef2431c86313c20a844f44753929e25b40bd899e8827104c3a987e493cb01243c0485390a61c0a1bdc3b506f51e76118879c911f141462b41af892a06bc247475384ca09a43e6441384ce09a43de42d3929e223c4ed82d308261d4a101ced11bb2080a346c5150a2e1a321d0c3a10cb9260e4f28983090627ba4efc9e710c20a844ef4915853e245263cc0c501a9269e6d78903134d319614a8c1f144a01546bf4c579b62123a5efcdd91b622f7a572c00b101127ae34489ea952f218414f89de93d70f4434f89ea9433111424847cf883a2e6c13587ce857b0af46ba4a0d893a1b124d3c50d056a36ba0c9c19317a5202615e8e5c8bc30f442f042b5856a1252400cd5b072517863eb89d68327152c2f081928eb31d6424f849d0ea51d663bf84a10eb11f5e3eb880910020ea43fd49898f262a5c3c148cf884a11d244bc47713b1081e14782069127224c44b484d919e2132193c2f9064d034e46180d310ed239e5068a19131117d601485f4860b0ff418248b588060cfa43ec15f07f60cfe505833f001d0b36166887d116923862018d2083f70b7451281fa9057002c140458d91ce2384415415d909a26ac15089a68027004c572858d02b931561fd805e942727fc50982a310ed2d0e25b8e7f1686283a626c15f084a34ba618c4b711a52ae6200842c938f27fc62589c710ed224e150889292eb053c4548e2492e72ae43ca42618a0e0982403ced11bb22bea3eac30f0faa1fac186880692e325cc4b8829d12e92f2e5078e2508e92ede41f8c7908a63cb46f24ba398f220fa4c7c9cf189a21624b0ca170cbe19841d8866c927f3b6c248493994ae110c5b041af835e062a41fc45309210b3e1678c31107e05fc49f42cf92c20b3c49c4955804e02224a9c83f12aa0a844a94985804e0a02467c8cf1355212e4228971054625d20cfc4250be906764c8898f053e212a0ccc199033e06744c245f58bea0a025b6c9ff10ee312c1518e77142528662418a1893ab002c00380ac938f0a8c5198a12938b0a4c4e6497b80aa3c8a483cb25001d215e14c89cc8fa7275442d82a31395178e2f187d3138e215a26fca191362137c50948d790b6275415089d090df396c2ba470f8e1e2722429c39d0e251f4e4e2829d10a51efe181829305660f4a387c859053e273a27ec5170c4e1824134841509fa2f5a152c26505491bfe7898b6e8dcb0fd463246e396aa36ac60246d59d020b1c52a8a1519fd17f62fe8c5487471b941d1839f0e1d17f61398c23198a0084020804f00da0b1c2fe46ab8a76131435446218d760e7c36045a5940e14ec1dc886f1e360c04160893b001603e228fc51f1a0911fe29d857488fb010400180f8889f1b441cf86d486632aec020831d07e1012602486b883eb113c0f641938dfe0e8438d404980921b22097c5470bca) (ReplayFast.packedGroup 6 0x16a436642bb89720ff47128b6106660aec2d145a9809212e41fe8e2516c20aec5bf83330b4701341928dee86672904450818a8103032c189811306661b342d18b7f0f3e151c31685bd010218ba2d1c7590b4634745bf88cd0b4e140c3c085bf0bce1c8c2d445a38f3e151c2d1862e917705d403245a38a262dfc2d3433381960c4c08983330092352c3f784b31d2a168a3f7c4770092071439ac9ad0e69168e7a387c682270e1406783dd07722dfc3f7848900922d5c18c831b12762e444948e7704f6104c23a89f31176280c47182ef0226168a494c31b1bb60ee40f28429085a139c6a6892896af0ee41f447ef923e1ebc6d5433383ca2dda189c31306661fbc58bcdab15fb11d451ac4b91c4613bc3f885ad00f22bfc51a49f99b5612e407b85051c42123c46285b905fe38cc1e9800d00a2062a3f7c31306661ca66d5870b897217ec23a8cfc8bf711d415543338666032c1898dab097225f41fe8ed11c4a2d8451b8def09ea29a40c585ad167e002406680ea86670c4c366804909720ff4199831b1bde13d45348b64866712e45b08e2507fa23142dc8e7118c50c4e3f785fb13f21c2c69683330f2227e418987810a2a3d1c5c747239cf21b72385c5fb0fde11c406584e306be141c19c836516ae18ec57e8b17174517ee3f7879f0a8e18d43068bd70db61c8c38585fb0e512f5e3cf85470c7217547b686b8976f0c241f84ba39e3e039c2c38c48961f1e7c1978bd284ff0d7c13f850b117a0d9424a86491ab51f1e38186dd0a2e36ca368c04907fa1b44154879f0a8e18bc2f887c6935b0c8c18781bf13591fbe0f287ee910f1e945f347ef96ee36aa322c7690a2e214c6a585eb8c8a17ac3f7875a900b0d7c401c50b115519667778ba2822f2cd458740cb844607b406581170cb11ff65de8b7a8fe70adc5c94659990e04ec4b389170cb205a472947c78d861afc3e386c08f4b1d6c24f879086671fcc3fe83330f4a2014401852b039e221a065c22303da032c6d78d1711ea2d06024858891eb12e44be8eef1bae23d431e8bd7000a11d45db463d89ea18f45e082e5005220fa4bec4b902be0ff47128d9712fa2d02657caf505c915de75d8e33192632bc2bb4daf844631346d6c47513b123d607b888f0a0a23d211fcc231bad032e11181ed0196375c4ec8ab3084a08fc38740cb819636ae02486cc989b057c0b08b288197088c0f680cb07fa102c0b1801b005200846268f5b111d313623889c68197088c0f680cb189a345c6cbc88f1af32f5c7108def1481345e11188969a2b316c54b4c4d800a00240a4815f068e388424a84910a2211c42b58c4d006e271a626ca3707d1032e11181ed0196142c28283fd08160d8c77789848197088c0f68d150196058c3bbc02906c9032e11181ed02c228c46108a1f189a09cc28882ab01961ddc7004d15844607b464380050292057c7108471038a00dc5e64d0981562caa683c403098e081465a8259068d329e19b8b7f1a622ffa52ac31505c128be29d8eb886173a543c086030ed209a418544c394aa0b1c67f8055098628ba38fce950e3e140a64acc610859180646689f90c011c7e2f387030e1a325438f44e390a6138a1abc09910a6098c1e685030bce1da468a8356879b145c381412b80ae0f3411c812a954b0c54157472b919a27e442986018e6a1c9439586010a0527461638a551c55272e4e889cb154a345a5fec50d1b5e09dc2164931968a24c43e54bf7881622e2502c0050081045e43983b91076141c79e811707251f5613d83230fa925064a082c11aca014c5b38392817f0e3405f8800903328141f4430b8a2a0c2a405c7031a121c4a2f4c41300fe1e043b48d1506ae17a4304875b17fa1caa3f3cb5508591f462838505085a25046858dd88f9712e43e58b008b531fd43f385a90fa11fbe3b48d630ee11f1619b87ef16f5138e395870d0e061c9427187348da3125424784cd14811ace6cc8c131ae91a9e29d82131d7a15d2117c22f0da109ae3ac87c5119a1c943b486f10c8a34541358ca68d4720fc74d849484ff35e413f43a99cee312a1c4c6b30d161ab434e86a30d4e1ac419983a907111dee3e6870d0e3e2fdc38945898e8e202c3bd42ab855603dc2c485051c410ae609d85150dae206213fc5070a0a341c1b1849504fe0ae460d4d798a0e141468383631cb219246ec818b099a123a587c5071c910f966a48ee307ca1dea55acb0f15692d165168a990ae529d611d8b448197396c065811914e91dde07e8117024629d216ac2d50eed1b963ad87870ed21b943c04be79dc62f9a6adc18b14ca014402a84cd1e4615e20efc1df1ea934f62888c0d1cb9341e00385051a0e34dc7658491118a15da69bc007000a1334265818b057e125268cc34106de2ad655a857490df249c4374b0581fa04840918574918b29940d6823b001a23120e0c1c1116925f615c84cb091d1f2e58285708bcb144c5e985470dda1f2c2f2897c864f34646c48327152d34be3108ca89a433a7c3694d1f84e22ffa630c62b18c1346679080531e79341e2b58e33091d341648e806899ab010403587aa89f7144c3228bd30bd613ec28e8352998713b44e64cbf897a1242374c26504d21ba25f0c75d0f050ad622982b5001d223e25c888f01ee13d42828de31c412f5e25c831b062e2d047108505160238542b84b419482))) (q (ReplayFast.packedGroup 6 0x69e29b84c710aa15cc17f8e1482271d9c24f874a8103020429c8113078e15d431d8121172d044e0d38113010219040d680491a5a13f44208e9d0e4a0f261e48768835b044c04085390f96242427181ad141d069e040811309fa30241e785c5044608ec77f804d034e00e461e44fd9b56138e08980810a721f2c48484b9034e06b471284c388ea388a244c521039e2f72147c7cd0cd5044e3668113010214e40248403098e15742328d951c4a2d84244828f035a17bc11d428f851e100c29c8a1b06da332c6dd816117f9122614784c71c69044e36684890e8a148408944898d72288431c85d51ed90f2e23b8bcc873f1c4c1cf86f08793180c27e43b9927211e21cac50b1de210b21abc3fb13d232da040c6cd0102012217fc2ff1e310206040853706ae24c450743578102131c29b856708f20cae5b08a5711a50c7630586f08617012432240e981d21e8429487b081d314ac29687f4810336ac040850901d223bc23881c50a1e38a40ed81e11ce9045e5bc85fc81d302040f0808101d236aa07ac25119d503a64778b76819711dc217408393d23b42040c0cb022e020404c80e9010603d436680491066339c3cf879705771d842a3862f0b8e2e643b68b7d0e99045e065808301d2045c0f88daa856b273c13fc78703f70a243b841f190660aea08bc1170d9906be0ba897502a1045e02483fd022e0adc1758cb1035d045e3cf8ce717a61e7c08b81138a8e18b42de8112819703a404080a90b12020406580e9010635d40fd81f1009220cc69341f1815204ec72380ab014a2d540f58cb717b210b4576827101aa33ac49481cb0ada07c433741fb815207ec2388589038a35d402482b70eb209fa155ce75029e391441f427f9952265c0df8ec283f702a45a082bd02be2dda041c0e901ea07ec04181fb01ea03a4065808104fe0aac6d542b180921cc2155c3fd09721f144be8ed11c420b5c6f784f5031616b45348b3f102e3c0213fc0e913f203d20fdc0f501d202044fc81eb17b22c5a07ac0cb112d03a604080e91076195443940e983f6020407a80a901d2026423a827f063633f467183e9097215ac6bd427f855601242f441fb9b56020407480f5015209fc23880a712260ac42ec861103f50ac604080f5014e02a4074827f12060a5c489847105ca0c7401a8c4a84ff1d6415840f5810207ac07a411593aa101423a8aed138d03d6074808101ea11d413f8ed519fa338c3f88b150972045213fc1c51b56020457680e908ea032c13f8949029e391424840f581d203d42fd8daa81eb020406580e9038a11c413f8dab08e22bb407a8257189228dc4e5427f8a1614147148e7481eb11c424a848f099a2f0c0c58649139503a6065808101ea029c05480a101d207ac3ba827f056a0c6c1f48b55055e325458a856b09e90ad613f8049010203d40f580cb0eea02a46a58357198109fe04080e901ea07ac05080a711fa0ad44ba8477100e0c6c25c8189182e13d2089c7851cf21d1207ac08101d207ac5ec8f011b560ff476888fd035e0b5c23b83f11e722a5c25c8b2f030d03a66d5808107fa03a424487c51c4223142dc8e7103d63b42074c08103d62dda065c1e70101020e57e827e8103032c04081ed0106044c19580f501d236aa13fc049061503a677784b911ea072c32c83cb003603340748a450b0e29a427a40f582b609fc07a8e950c0109fe466815b0eb2339c1ca86270c1209fc3f587cf10210e5667387590f3e2f4a195ceef06560e5423a8b17066e2dec72e82d709ee2b3c2d68a4314d216ba1cac7fd13f10cae23881c51dde321c5e68aa70096033470143138bb22ba40794113810207b40418113062636ac25c83fd12fa30dc15d4313822602040f6816102be36ac1fe8e211842062c2128ea68227020c04081ed02261b3402487f30da109fe0df87a519ce1f1a08bce65093e041c39d4113822602040f680cb08ee045c6dc8e03071a0e5412f889e822f2dfc089c08103da020c0e284770226012439a4113972636e46118576810702040f680cb02263bbc041827f06360c4c5a7811711590c4e385806884ff032c04081ed0226020c6eb8eef04fe0ee42448ceb168e397213fc0cb010207b408987290107375c64381c508e209fc0418b7f179a17646868aa7063a0b92041ce610106138a13fc91f1b561d6413f82b1961e138a089c08103da032c0af816102260c4c18d85a30db20cac1dc8ef1115a0ac41e4839286570cac26146d98636002c1288f5b0bb22ba44f345a39d021094671431386260ee4778848907260e445c88ceb00162cd407c80e900962a9a189c3131b550f2609b8aeb19320b942128ace86570ff46bc43139cc2057c25c83fd111e38940058c93066616e402680511bde2a9c06683e701d1044e04081ed019636ac73083fd1726044c5c981c5190e11dc5858bcd146e08be1d583f082271ebc44f4081862602044718dab01960c4c08980810b460f240e583a70d9a12e4673879f0d860cac18484f5037208bc0c28e210a0a2c040d387ca845f34842a386390baa091c117890d0b0a1b6249dc98b101a13d2494c175029e054c71047c589722c24247850512610f263e281cb08ea12e41e48e2309de0c9603c83248b47020418985a311c720cc6d54395871a0e5c1ca83cb1cc5039e0738a4514d216a60bb82ce8b47032c18980810226) (q (ReplayFast.packedGroup 6 0x3d1c3e6891086d3004c059834906720cec5188eed0a1600dc040813b03a20da42d0c159143d0da60408b6b050707f433940138166142c040853b03a224741b48eb119a2004c2d0828308ea16e472a8b6c8b7309ec23a81048b43004c040853b0166142c50385cd123a07442c3815f0da202040e8853b0166142c48e801303ca161e64a8a5f0859004e00983650102281c79e853b03a20da426280b30a1617342d085ef0ade086432481728027020429d80b30a16281c2e686d901663bb41b48037081e02045038f3d0b0e14ec0e88eb119a213142d082cf02e6015c0a1832102ba254c00988268acf375c63f436986d21cd4040891d0acd0da6040853b0166142c50385cd0692074419d8f3d112a125473e85b90102281c79e853b0166142c2e681d10692225424a8e7d0ade0d9439a8b6b062205060a083688e6b1c2c0594729917a2bea389c80301651c2e040853b0a16281c2e684770db210a22dcca8f0b711b660af81e50da3142c0e885df1e7e05ca35fc5a50b321ea439283f70e6117ee00b8f2e8ad733b469742b999da11c42b582b91a3a1dec1c4428395c631820a5c4911a6e1a8a059c0810166052c0e88d310506058c01481e50bf50a0e04081d1029634c429d828301662dac36586bf027615dc2628c090b8a12fc11c89270b4e3ca46fd84f51d8219ca2bbc1c508f215da35fc08103a2052c69886cb16d62e8429d851108060a0c48e8069038a1afc032801702823312365c08103a2040418846bf810224740e8853b0a22052c201828300d202cc23c414b850602cc04081d10a76144435f814b0d95105e20b8e948d97375c0b1840d0036008401486cb0c8a132a365cf5b0ab91afe05980810bd218ec26286bf08ea2c642bb46bf8102074429d851101660a0c2f486410c761914533813b059e16b406386739136195a322c83315f91906040891d140e3cf431d84c500d21684261463b88e207142bb45e9810214ec54283e59b4e0c42141c081050617a460480b307ca0d7c3208ce702760744698853b0a22100c777816319da3af400d863a8bd302cc04081d10a761444141840307ca0d7c5d0815b07e63bbc32285e88cab11e44e3464584be397407c8053058117ee0e88d3102c6006c7778c590bf608243534641810202cc14183e503a22e841af8969140e3bbc0638d3102c6006c2fdc1d10a7614440f282151d2e10fc62543e5810207441418ba10a76144420180b316d60d7c67685fb0276339c1f284c5181217146758239124e169c72e8003006e18ee44d863a8b4f0f4c0e18ad087cb339c466840319da169c317863b0a9a1f341f2463b8cfe361c33945fb81020d7c5b581d10a761444141840301660fcc50384d11e7a16842fd85c5097e07dc0c38039059d17ee48e8598850702cc141835f010214ec0e88dd71dde25a426584c50c4616e60f28dd4850702040e8853b0a2202cc1af85b9050618ec20680070bf518ee2dc80810a76074428880b306be0a0c00285fb806e11d45b642838c560a0c002840c8b73020405985fb16d60d7c30084c50276074429d8511081610242dc8b011e5208b411c8927098606e4760889b0c1715f4335460199ce11c40e28759136217f66548f468bf702cc04081d10a76144448e835f0bf6052c6eb816312d2103400d888f0ab917ee1af8081140e247405981d10a7614445b58f3d0ace131407b85a114ce031c2f78e73186917be23a84f08bd31f2419788cd1952333c39245b9911e159a2cccced065e23343d4872514b231ec20a45678f521b3226fc0290b250f4e0258920862302045b581f71831040622a8da6816702040e8853b0a222e7c2008df30102074429d8511173e16642b3808103a214ec288835f02760ffc1fe8b9f03de137c2178311098a3bcc2dc80170072395401b82e50096013c03884f5000633ac69e8101018e0f4c01d80b302f625c22dcc2cf038f071c4e64311838a0b3c00b8e5505ca339c3c58ca90e621e447a383110f0e129444344df984a02040e8853b0a22107c6234031838a0b3c00e8a890062013402786cb09ae137a2b3c08103a214ec2888401173e159c2d7cda70b47373c2b94567810214ec0e885670b3310842118ab31de6312a2b3c081140e2dac79e83c30ace13142cc842f028201942d0cb2f15560fc22ccc589059e309c72a83f08b13071c61d45879df220341f8456781022dac0e28477085e01940a0c01d0282395a266c1c500c90ee633586631c7619a21a4c349010214ec5a243499456020429d81d1099a142c1a481491482299402889ae869302042668a2b07720d242b381c50ada11c42bbc9b112ee05ec4ac456d90aa0e2c78c4567898a20cc0e584b9112a055a1a4c081099a142c515853b0ace0d2451a84b919fa03da1a4ca2b01021334285853b1ab6159c1a48005006e0da21dcc081099a142c515853b085215b4439833703e211dc26383b9197115b62858429010214ec0e88d5b001232545b480f7117a3c6423b456b8eb234ba2b3c0810a7611d4263892e899b14ec7358599099a30622aec4770a6f312c51c8a128a5b385c3c84369838a0da227ec6bd0d76358c35f44e38ee216843b444cb88e20f3a188c5170622207a24fc0a1014e003a14dc25705350f3e14b8b6d15ea041214dc29b09250c3e0a58b3085ff0c8c18781bf135506b626684cb00ad) (ReplayFast.packedGroup 6 0xd7604081d10a76004c05281e71ba90d26676856b1a3a19fc3c085150ef5063e2d08510822f02ac0528cc901ed02ce00981eb010214ec00980b306ba045c1b481d106d602641a4813b038a063c4dd81bf0cae0b2c488418f9a72063a1a4c081123a004c040811703a214ec059835d06d60da469c834913aa293c22a8d6f074308b40d3436b93aa100c5fd8ca2834f233437e88530a59045e08b835d0166004c04c8a2b1d121e2c0d3808103a214ec1ae811714563a2400980b313aa16945278511173e0fcc2cc436987f62554216411781020d7400980b31e02026429d81d1022e3a243c581a713aa16945278b9f0d7d045e0c58a65022d0d7600981eb0102004c0598f011be60d260e2801315da0b3a16fc5f919dd045e08b8218834f339c0c7cca909c5045e02885f8816702040e88013022e2efc059853b05be142c19b81a7031e2ffc0b68f2703d2177a0c7ca2d031e2a644fa805112f50b7e08b8081002602ac05281d11619045e08b8081038a004c055853b08e20b7c2d5835d184a0c564d888bf10ed0b7e19c835b15da157208bc013014a045c4638f4917b1045e00980ab014a020429d81d1022e052e66486b2822f004c05280810a76074408b8511067228c4009808103a214ec08b851111d610b208bce0d002502ce04080130156029429d81d1123a281c79e83c315da02cc08b8f0308f2312c4758c72822f02040e8801301662efc48e80ab014a2e7c47582df022e0cc466241178026020405281d101662efc48e8b9f11d60b7c0a540b380262bb40408a07014a031c48e811708e202cc47583390a6d02ce0598080822f004c040853b140e074405280c7123a02ac08b850b11d60ce416f8e7d019607a454785de85bf28c47684117810214ec0e88b550a2102ce29d81d103ce3ad204ac9f70e61004e00980b30a160d24040853b03a202542628e211a0a045c60485c5097e1b64600823902da0c442d387bf196e0acc71f846702c6343401082e2822f004c04a80810a76074408b82df1de6309401c831f02090b7e04080b30a160254009831516d60b7c1a48e211a0a04ec3394315898a142c29d81d10da1045e23a80810166142c04a84c50a760744368811685bf14ec2e6812703f211fa08bc0b30a160d2404a8e210026020468281170276131429d81d116d610a4216826304ee309416f81fd062207dc44d84a308fe0e9c18a86650cce147c32f43159d2a1ab4349836b0d390b7e2858159059e070c274888507a615c204ac0130166020429d81d1038a0c5416f83e505660d141fb83b9012a105c1c680f90472086476b8600812b0fdc0ad8315010214ec0598013012a142c16f83690276176401080410742012c2e6889a882f04ec00843b985be11e21d0c67507420ee21fbc0810a760d24059809505be2dac2bb831103ee11142ba80fb1b490f96040853b0166004c04a82df06d2159c040853b0692025416f8b6b0aee0c440fb844507132c146d24369838a142c19c836504ea309423c8d41136221dc2c988be85bf02cc04a81c50b0e3bc404a8315069202cc28580131cd2045c0e28587156604ec37c82df0122226c33386690cd6197c24b8d8685bf0d24059850b002602547348117010207142c3816102be2acc29d81d1068e3184483825d05be18444e642df812a0c54059850b002602040e28587156604ec29d82df149a17343394095862a04ec0e280130166142c1a48369012a11c449a89b10dae0e241758d391d0e0fdc1f2815b082e27da1f2c08103a22dac31d81fd03ee39f21c4ca0d0df217f204ac0b30a1622ac77880b30a16004c4558161062a020429d838907ca002c04a84d10082013402783d30be5134645581c5198a04ec212801087cb11dc79643898166142c455815f010214ec0e884c10b710da604083150276071400980b30a76074419b833b06ca03fc1398c2508ea3bcc00882db18910c5605980130102281c79e83c30692142c1b48e6909a2300418a8a550c660fc21b4c081123a02cc1b4870b0ace02cc040891d11a2004c1f2864086d3020429d8a0700263cf41e181d119a202cc28585cd123a0d241b2870b04ea11d401b8c4905b628dc24a8e7d046e2952009c3490166004c744850b010214ec0e883690712171425f82390b9a1954305813b19ce1b64188801502b6226c33189f70ccd1b6625f8c09173a32d2305c0b3010224742b3860a8cab020400983890b8a08e460484c5016614ec19b85a700260e241b48365177a182e25f80b3062226a2300cab30ca90e261c4860119ce0da41a480b300263a241968c7b0d8a1af45fa86c88c030d240098e8901020e2435f83698026210400980b3038a161c77883688b0f02cc2858c41085a3094167844506210e26059833706d30d240098e8902971e2c31082b88027004c1b4814b0166142c1a486011c42339c67682b999521b320a5c3690166142c1a4814b1c420cdc2b586cc802326c446188ff126a2264165801082970da4059833b066e0ce4009850b0692052c15c436981660da477883890102131400980b30a16074429d8369196e0d0c09d8429114233a42168173003a0b3c0dc85ad09d2173460c889b045a182a1c4c0b306d23bc438943698166142c040853b03a20da41c484c50b0e1b4631185b983ca177a1c4c34901661ca41b480130f16071409d87b90712))))) (q (q (q (ReplayFast.packedGroup 6 0x4401884771d4205840af8b55007d00c62118c608023004c0408ea10a7607440088cb719ea108c5bd40118102004c10d81c51d4200c4238801100362f32008c03108e20204009821b03a23a840e2853b042208dc5178be301f201a403d80870ae20f4c020813d0021021e040801304360744517853b042208dc750803100d201ec23881c517c603e426b804f1bda0104008407b8a760d945de8b2306262a92034c01301023a840188163029a14ec238821b03a208fc0e28211046e29045178be301f219640d684950d460a6c2b785b106ca0c4c16b8c4902f20042018c08100263a8411f853b1ca1004e0408013006201a404380cb1b0200c4040801300d201ec5158a0f010e17140fb82091b1604440b7853b03a217dc21f844b180a255457689cd1bf609b2043c081002600c4034807b097e17140fb816f03a235b418880150bee10fc2338c1d180a3434387407b80261c4404a808701020714018806902de004c453835d027603f400c801f022e01ec0954117812a03f400f8013010207440188d6d00d228ac7448027198a0d7419140fd8102004c0188069012a03f429d8089015a114470440fd810201a404a803102da004c0e88d6d17fd032e29d81d107f6363c044895502c210b204ac0130e220d740658069012a164c0108eef01fe04ec0e284790021032e0348081022e0254018816d00261b2c188833d098e2cdc15c4095810201a4018801303a22e7c6418311088a3102034c0950026020401880690a76302425f82df07f6142c2d58029156613140e881e50bee0dd40e38c3c80d3004c018809500d2020438880cb034e34e429d81d103ca0e8410840cb802600c404a808103a2058443e4069810214ec0e88d8f066a16ac0558068812b03f4065803103860254040801318120744576840503ce0dd438742b98df234e415c40958386032c23c809483870204018801316d6070c60485c5097e17dc0fc82df087a213a16fcd1306da331a0e1c0810a76004c0e88711160a00c445380fd01962cdc0d38c1503860b7c09d81c5010214ec0e88c5d1aa2004216fca0d0df232a43ea41c3819611e20d3c403098e3652098cd39034d03f604080130062074460284071ada2ffc08b40cb8062337c0e283fb085a01e661282ce8063004c040853b006201e4098815b028e188c5478da700a2131458888c9078e03f406581d11c1e374c0608ad71e8904c6040807900622f44009853b03a204c416f8111098a05cc0a98f01180638841888b6b1af607dc58881c31bf6317216fc13100f200c400982df01323c046e78da7162223241e386f9141a13ec36642df826211c4040803117a2004c29d85e916d60cf40fb83888263020403c803117a2004c0e8813102221314699817302a63c044508ab9180638845b58dfb184a07f477286330ce504c60408079006214ec0988f010b5d04c640185e880f300c400980810a760744602833502a604042d14031806207ac03c4103883e255203cc1310062040c04089d5002634cc26281110a7607440f38215018231f4056802700ae0a5461e8079139904c6098803103ce2bb411cc475129104c60408013006202ac05281d116aa3012081c03103d600c423b8095838a2bb40324031822e0204009853b03a200c4098815b0e2208e46eb835d02060c3c1b4822d05be1c9437c809486d314ec3ee8d190431040e04080131dde04442628103097237ec31e435d81022cdc009423980260204388823902610b7e37c835d181d04c60098081022e1c440988b3705be0da439286f907910da637c8475027624d41aec49919510b7e08b80310102004c3888131166e070c08884c5097237ec75b41c38026040c13d847513fe104c67687b88263004c040803102222dac29d8b37027604c40e18b011da207e4612889b05be19aa0e1c08100261c4469984c50a76074460a835d1dca0b8c18f8a8903860b3a1aec5d9158e0b3a165c2cb0cad0d264858c5f12090b7e262853b160212e46fd822d09ea06e42be41318d9a004c04087110062040c08b8b370df22dac09881f9027611bc2168c251136199c3388ca88263020400980310a7615d41d387110206045c59b86f900cf153465486370ea217fc1f181311a56196a018c081022e004c018815b00ce1c4459b80ca80cf00c4040801305be397c03342df8102004c11c803081972834065872a8473074470782391ba500c616f803108e2071479a806485bf00c400980810e22045c3ac8b370d9a032e37c8ca8806322ac06583fd083e00c211cc53b1e8a030407e82390431045e5b7801281673c1c27840699dd62fc2009c01303d6020405984c5002614ec0e8806913aa3c0408b81730b8a08e410481f70316283c2fb843f089614445768a4f10e609b44aa8dfb139909b666f88cd18120e9c4ea8f5719da27341848a7d19ce035430e8674822f0204009853b03a22bb416785ad05bd01a604080b3098a004c29d81d1014a02ac08b8bd903ce09b462c86a7145608e410480690692302465385a6869302040e8853b015609b40f384c51d6a191419b835b0b4e33146fd8b1d0bb22712034c08103a214ec136800f02a632dc7108068822f004c04081d1022e2efc1ae816d17fd045e009808103a214ec05981170d6613141ae8173001a2a141ad8ab90692131429d8a071d622bb479e88db1389) (q (ReplayFast.packedGroup 6 0xc60f6822306be0d942858030826328b46f585ee806301ec0668f1f026e00c425e81a30bdd045e0088759022e0cbc64d812b8f462f4a08bc1ed02820d92043c0110a86021c07ec013012b22840c8408783da088c00d8c2306be0b0c2858eed001e36ac03d8189006101ee09a8eaf024e3c7a018c0cd1e3e29a409b8e2d00ad006e0088543100a0c2c009c3fd1929004604080130022006c018898102da07446b68841017a086c0658ee70b2500c600980810036004469980bd1302086c74e84c503a228bc29d87171bea2f4402b8eb502a63a8419e8e21182a00c403d831f18b901ee04080130436004400d8e9d130234cc38b8df5098a07445178057017a14ec75a8ea117a2054c710833d182200c404c832d19da1be403d8b5b0ed101ee37c84fa80630cf4450831f010e3b9200dc011006212fc0098841010213140e8821b145e14ec04a8dd700f63ca408b8d0d052634a40b180a70036015c0798077139902560088031097e004c040853b03a23a8477480a100f63ca47818d2914e101ee0408013043614ec0e88011006228bc60484c50d52169a018c0fd010214ec018809500f6247467a815b119a04c47a1812b1c721bdc28e8192812b0204009801100f600c407e8eef0a76074410d84c5012a130c0f5801b14d203ca098ce950c06189c304878113ee2e6c40a412b8a9632a207ec0810a760744008807b1e52334401884c50026086c5178057025611d407e409589722fdc0e5848f0716144203dc03100220204009853b03a202547778dd700f604c41a38afd061d04c600980110062025403d80810a76074410d84c5145e02a42d38365163a04f45448ec11a6902560188081002213140e88013043628bc29d8ea1012a085406d807b0b4e2c74668812b08ea312a095c0810a76074400980311d4202a477d407b9dba0202018c08100260044262821b0a7604ac3118be3006202040e8853b02c2057c034403180f602040e880110256057c0b0853b0026086c262862317c622e451785a70ae235ec098803103d6058409e85d905c6176401a8073029a1ee4405870304ca1bc20a6cd5f11221aea09ec62301e629a461e413182be05840548b28825700440408013098a074410d8a2f0a763a8404c80a900f604ac0b98095150a228455c81511e5207c41968dfb04c6389c09e8ec109ea128c09886cc827b004c0408ea1015214ec00884c502e62a14196809904360534104813d0ae5053600980811d4202a404c8011098a086c0788a6909ea04f625182b502631b241aa87630a3e1d7a095c0811d4202840548ee9043614ec0e8812b03e23b645aa815911b904ae040853b03a22d5464a407b8102004c10d81d1145e1aac008c013002201ec0408981017a05b410d813102563b9c0b1412b81020744008801300f626040b6812a826302040e88011002601ec5cf8c83130205b40e8812b9ada032e24f8ea080f701ec0408013043614ec09880cb002a04ac2c980a7005203bc62582091c3a15ca065c07b0256375c0408013043614ec5f180110262032c0e28bcd175e386a098c47902570204008807b019607447788b9e822f02a467a835716f5032e03d81eb019504467888612819701ec06580150022020400981d10222115409885670196004404081d1002601ec00a811108aa14ec10d812b02622b1408b413186760ce451887770b2504ae03d80cb002a02040088013088a07ac088c21b1832082407740cb819607ac03d40cb810207440088013043614ec5f1811100f6032c08b8dd7068e071470d8bcc822f0fec018842682230204009821b03a201ec11f8011019614ec5f18d410a16101c5d28362819711e4008808103a2004c10d8d010a7608445f180cb1a0e01ec0e28a3102c200c412e8b251972044418982e3022e0bfc3c841178f161ee2088c56f1195032e040801300f608fc29d8e5108f101ee008808100263a8477480a1038a01ec065816d14e1032e040801304363a840e88d0101b630f203dc08103a2004c10d80111dd23a8405480a1145e14ec065816d02de01ec638849f18c209745928261099e03f402b410580e6041203dc01301023a84054821b019628ac0e880111dd2028403d843f088a39a460c822d026103f63e18104819702040e88013043600447748ea10152028403d81c508f239d203dc53b173e0fec64a856d1db23c9c7a940118102004c10d801113021c5c03d809a810f176455d8e4080f711dc0a840118102004403d8a8f028e2b5203dc087002202040e880130a763a840548095123a032c159807b1df615742ec88f6819702040098011012a247410d80871d4202a40e88a2f16ce14ec07e825f0196144207ec08700260204750853b03a202a40088095123a02847748bd1107e34f4065c32d01321d6467386e5128a2a045ad8762812b3a84054853b012a08242b98da711a22a1204ac21b03a2239475a88d11b9d021e008808103a2004c10d8a2f0a76021c547815f0c4605844728da700aa02e42bc8a3116aa3c8c1a18510810f02040098ea11dd202845aa88aa80f705ac24f40118102004c10d81c50a76074410a801101b60f2a01fc47700c9004604080131d42004401f84711bae01ec01484ca80f70a041e7403f8102004c10d81d11d4214ec5f1815f02c200fc034cb5511b900fe04081d10a76004c10d8be31d42) (ReplayFast.packedGroup 6 0x12445b8a8d0c9a128c1d38e251da22284199813114be014419e80b08107004c1b380110106033c3a4804908f614840e785470c5e18b42e485bd116e1224113822903e602d42ce85b70289020e02488fd12ea3b4411e8223184a22dc053403180263a7402488fd0022020c4ba8ed104f209c411e8069044630940528bff100e0624053883d0d1216b45348c788037378c2ed40138d9a0044009850d0062039c28781cd0a12006c0718087009208f40ea81d3158238dc317862d0c7222dc7928799065e18142de85d51012298c6c6849f02f61af420e834f1145038e0248011047a22dc07180fc81cf006c009850f14e5038e3ac80e3048500c6009803101cd02c607c8392814f35ac4a140318106012200dc01303a614340248011003600c40588c570a12029c071ca571861029e00d82231b5900c6024801b002600c40f181d30a1a315c111850903ea309452b8c3102ea08e2018cb510037004c0ea80c903a61434284850f002208f402482231da223f404182030206007468840138022004c004801b006201fc11e888101c6029c4668a6115c6140c2f380e9110208f40a98107141e27943b48c9f0ee1041e209814f1bc625ac0bd810681d30044440823d01f9029e0088013000600c400d807f047a2204071800b19be33a428583fd19d63524008807f0f2a03a444080a707220e9c1e68aae814f1c0c28b81168063006c00980030012004411e8049014e2b8c0188111141e39fc0c58a57009a00d4095c8b713b504463ac814a8063029c0088030814f004c024801b14be3b42034c22303d9006e00980a51381004e00980690036029c0a8410784f6104c4cd40a78022220411e807f020d006e034801b002610c400887a30222029c0248c7108f604f40a0812b0ab622dc79285490a8e2a34326862f0c720e9c17985c90baa22741238143037e16ec741412b822201240088099014e04f43d182bb025505067a58be1025504f676888fd12ea342c7aa88071bb211042648156822302b400c80270022088c0248ed1016239fc52b870e8163088c11e8759038a021c71b88b705e21bba043c7a31e962f4a034c01b002202a403480870f2a19ac05886dc810f04f4009801b00d2044404383370152088c02482bd02822e0c52d8aed0c92178c276883c827b004c00d80690222021c0558c711aea0cdc02482bd15ca2e0c0ac848d1539021e09e80a9010d04f647e842b04e23662043ccdf08922bb411181c5107901a6009801b00d202a400886cd0092088c0438a0f030a1e8c2a3862d0b7a04f45e98e9f089d04f63d187e50e11021e11e8479116e270a034c01319be006c0558c710152004411e8223010e07146d58b890882123c7688c1b142a1f6200dc0130022006c034813d02a1054e13d841312990546466807f14c217aa09ec7a3009204f40a58a0f030a04ac7928a6d0a8d052e3d1814b116e339c7a58f250dde19345a681bf17660e9c5a4414b8f46151c71b89890c5d050625b840309e23a9c6788ce080d3004411e8cdf038a22dc073807f00d1039e00880e6827b012411e88b70eb212dc49d827b05a504c67128b610316015460d401b80262dfc008823d00360e7c440810714c21e0428a81178c7e288c3a3879512e6325a083ccdf01c70714034cf470f4a20742e7401b8022006c31080490f460d7c28380690eb22f4a034cc3101c639fa00dc0490022337c6208975038a08f445b87528027006c0088543002604440348f59020e0044440823d03ce104c4db410780221e8c04c811717a61bac0838f24822f156c15d41159e961bbc7ae86ec80d300442a180130036044408a88a100d2001c013839512810456008854300360ff47aa8ed0822302ac0a5401b8022006c01840fd88ea27b200dc01303da006c6d58011047a150c0d783fd1da218ac45b8ce9003a253c4b6817d10c1039e3d1854701cb18bc2e384fc80370a1411140138222004c073801b013200442a1823d01ca03f407580a7116e3782088c01b002636ac00880a90156150c229851111d611d45768b6c81fb0f4411e80491a9222043eb88210e3d039e009801b0022150c07380e5022a029c09880eb88a60502072c01b013200442a18471038a0c2c07580a708a614444688175055603946e340eb8eb20714238822304d604443cb40e7802208f4009801b01fe150c054822301ce03ac288813d08ea23ea075c0a915da0044475881908ea2ce2073c0a900220c9a009c01b0022150c009808781562d54672842c8037004401880110a86004c00d8c23058609e40078d53035e36aa00dc011003600c611e8475116e27b200dc0110a8603f400d8031002207b41618279010e012c2d68035029e0b3a043c0cd0d9a0f4411e82230f46151c3168a23010e03ac59f8a8909ea128c45b83df075a1c82043c0e7044500c65bb87ee80370044018801b010e045c098c049074a1da43ed831d0561045e008823d0a86045c204829b08ea09ec45b89e313ba1ba437a41178a22377424a40878062006c04381ed04460d7c1b2850b00f6033478f8137197e36aa043c011022e05d47228153092201241cf8c9a803700c400885430036021c009c0131b55021e008854306be142c7768429031e22a45e58daa806300442a1814f010e045c0988031027a0506288834711a2304c62b413d8262102c2458de30bdd))) (q (ReplayFast.packedGroup 6 0x1cb42be824b07f212140d084b10b1d022e1ac876a80bf02d401f821b1d423ba40508545019610b42148477008602640838def00be045c045898116c62f441168e2f1c49022e2a2842d08ee041c131803101160adc0a585d905c1022e560862f0b8e151400886f907a20d6435089d680bf02d401f85450022032c2148477085a3a8477480a10086041c6f78263013200c402f80679a260cb41aa876a80bf02642a280110a4a045c022c5470c5e171c3b58ef706b1010e13180b5006207442a280111a163d545ef85190fa204f4560858102f900fe2a2803f085a0ffc2858ed1006202d4022842f1982010c2378e0700be02b400f8aed0a8a0044045813b03ce0b942768c3d15be1f6202fc0430a8a00fc21680b507fe0114660846f085e2dac0fe8e0b0bf6330c1674043807e10b405a804303ce017a021c03f008a17ec05a803f1da2019c5608545008a10b41ff82970c6a1834282850b02aa010c4e680bf05b23ccc30840bf80223b446608133027610bc216850b05ca00ac2768b55059e02fc0b2889b0cf610dc33c4043816a15140088ed1198200c4099813b16d610bc21683ff0a0a074466286f911660f440728d7b058e010c074c7f109e9039616e84e709da0b3c0fb81fd130e280444d84810cf5019e2a2803f008a3304768842d07fe02d40088067011604ec72789930a9a11bc31c81fd0baa0d22045cf5b06361b5466a80031ae5019e2a280110a4a151400881330bf60502022c03f1da210b4282850b07fe02d401880e90a362b0431785c701ca11bc7038dcd071a011404c808b16760e6467383a700cd022e2f281791abe099407a404580623b4408a8545085a142c008804501162d540158e55029903d65f6874e808b0114616893a81cb00fc0188ed101ca03a2075ce551a29039601880e481172b043168a230a3638dc2f286ed0dd61de41c8403f82ce02d4075803f0286146c0188ac10c5e171c07a826f04ee0514056808b1c0d051605a803101d600fc28d814302ce2b0431785c701ea09dc1378545002230940e88b6b028a05443ff815702a6003a07ac26314be03d40be833d1cb905f62f281799abe2eb43a7849b0ee5059e0a18c25127a059c0f38859128e273c0c082a1126d059e05a803101d600fc0a180e50a8a2b0431c85d50c6a18340088c2516d604cc0a8842902ae04ec16783490b5a377c3f884e91ca63a1c1ec89570ac205f421b415782760a0a0a9c2cf1bd605620a8c401083e33cc62340e581ca2b020a1cc250a8a071423b8314822b151400881150f1638da01fc0b500623094075803f0a8a00440e881430a8218ac07481450276393c4828839126a06040be841f1222242c60185ad0fe213b456e8ee4828b09dc669831b19aa107c1708c0313a103a62a280111e9603a20a1c54500223094292813d028204ce18d8132828304ec727890510720604566413d9e961e3c5e9403f8a8a004401f854d02ca18d431687330e5a1834511872f094a147462740eb82860ff4323854511fa11dc612803102a6050408380eb016a2dac56086390baa04f40dc8ac8827b0b3c27a81fd094615a41c040eb8a8a23f423b83fd184a04f461283fd11fa151423b80b503a200c40a981410296041c6f7827716d6050c00488d101d639cc10082cf0b5a2cbc2c4889b0d2e37120a0c8fd08ee0ff4612814082870ff461280b5006207442a2801102a605440a1814518061c54654415391fa11dc1fe8f01027905462a280b50286156c1fe8263006200442a6862f0b8e0514689832d06a21daa0a2c8fd08ee0ff4612814b028a002409e414b986e0bac2748bd1059d051647e847707fa041c6f7827712062dac61281d100220d1c0758e7304020b3c2d68b2f113619b20a1c54511fa11dc1fe8c2500620506685813d8982006c16740cb88020ffc065413396ca2a5c79c8b2f0f55045e1f48b65066204dc5e282e0820f0b5c2738b60806300c4081403f838a00fa018c0b5153e00c45ec81d10a8a0044083853f07f6337c1ab8117180a1b9c71b83270745045e66f81c50a7e2a7c61281d111fa2384088c32b088a0b3a083c1110062041c1388bd9022e38dc3108ceb16a60e9c6e241178062041c05a8a9f04c62f640e88117180a100468f8b6e822f2b043168a230c6a177453f8dc1074e04b41d7875107da0c24153802f0ce219ea088c031020e2f6413886e71c6e18846cc8b7e820f00c45ec854511fa11dc0888231151a128c0834111958218b4511862f0b9208c453f8a8d074e128c63b822b1c49041e5b080e309ea1fc460d4103858602ac05287e681fb381c13c82710dc503a63c78ca881cf05b416740e389ce28dc5b040b58a8a004c0248ed104c62f6401880b515821cf431785c700920ff45d68231151a128c61b873e816b00c402483fd010f2b0431785c9046a2a342518491030a3a12018c54500221b3a009c0130062021a058c75919da128439d8e850abe06145078754810f00440588087158222dc317864d0b920e9c05a8f250266188205acac10c5a188455886b88163021c71b88b70a361f943ac80490e822b0431685bd0c5e1724546864d05e6137428d847b0abe073c74281f302ce16ea043cbe1010e1c9c36f8f4b0a42151c31c85d50c5a16f431786051642098c20e834b02f6387a043cbe117a6020e29087488063020c00980110062) (q (ReplayFast.packedGroup 6 0xc6c5a58a15165a2c9c08e8239189213d431981670a9e12e443982ae814708dc111827b02562734625890110de21cc11480f71136198c32e865b0cc2028c333423795420a6473b8e2a82cf2d9418d8b4b142a2cb44358b2705c23ce427a8167056e136a082c1e500f20414612847303ce092c11b425f800620aa125c47309c2088a124c95110ca06044d142379ba205d4266410580f211cc111855108e6088c28482270072319c0824227875208e203cc22300f211b40f28b8a80f307940e28227035e01e411b422783ca089c11b81e704920714612824b1ba222ea125c237044e309449e81e7044607141258d4d09a6153c167823d029e0bf40bb8b2d116e226c4c1867a84bb05d4167424b847a22dc4ef4249927a30941398b7f047a0d7c193833b02760c8c1e880c911361a2434f4243804e153c20f8088847f0134583423783ca08da095c23d025508e650989cd0a9e3bca11bc227047a08dc72a8e77025508de111842f047a153c0ed8ef3116e335a113c22704460794622846d046b080c2978ed1041200e4026804b14e9089e1138222845b080c167422b837e1dba114cb131645089e1018c45084a30942368209838a0b3a101cf311c8a29ba0f8c13b122e1c341448e5283c739dc14c8bc301d106b63f884ed10ad069e1568322834b074429a81a7034a07440d6412f9e7e04ba0c7c541031d075e1328d5883a716b43f883da839b0ff44508ce9085a002c5ef409783b2025a0b3cd8902cd072e1fe893e822728b42458c4312bd03d65ca811301e9071e6b48b0a8387051c26041b5880628ac50c414d8a7e0532052c0a51a11069e0e881a7035b07b47778dd5151e188c1098051018d06960d280a50c322a146ea41a79e0206960d28dcf144e37520d2c213042239b42fc41a190c60c8a0c9c51504d20d320c7c1d91c09062602b84bd19ba35fa0bec3d10fae0c8c7718a1082cf2aa468740978682025a0acc5d9195d0546028805309b5053602a81b5193904be1208ede822f100c5a140b180ea3262043c59701a9020e1c680ee810315140408087010602c429081168163021c2a280810dbd021e02480b10806021c56086390baa020c0ac86310db502c62a280810162020c6ab81178a8e18e42ea87491eda1cda058c12f0a8a02040418d570a8e18bc058814d11aa054408b414d82ce0122097c083081e0f742a280811aae151c31c85d50c5a288c23880b1009208f44818c65025e08cc6c68c97197a36145a689e305de065c111810900c6033c2c7412f810604bc2ad86db029a1d0a0b3c03f0a162d7c1d3864d02b3151404088b6810701240ac8a0f030a012420185450102059c04185470c5e172450e874882cf012404386b882b315140408d570a8e18b42de86b902b239e43c441598d7215140408d570a8e18e42ea862d1446103c23a84dd009211ec0588233192e32f46c6824905e6042425181970372018c63584f302b2059c25a81798b9616520b3c545010208f40b2c9e3086625ba0accd8302e90546360839b0d8504be71b849d0e8902c620781510a8a004405886f30026056c5608e370c5e181420e81eb04c604bc5bd862081631514008875d158218bc2e480b082a3004c67c85450022056c0a881e503d62dbc3d1823d094238e42a3862f116e181444582d10839055e3168639144617542b2880f048d004e00980310d89054e25c861e82872d8c0a181b11301004e00986ba825f3dcc71b401382a204bc2a280110d9e004c560862f0c0a0744250862104ce302c20a83f3196e14fc36341519ee604be2508267025d004e2a28012825f144c09784f917c9053656086350afe18341fa8c0b1a860a74628414382863a420a5c1d11b2505160058e7a8287384400841418a7e27ea09ec0551ccd04ce2a28010822f144c2eb4115800a05d2089c337172a075c72140d981b23af41f5411187fa125425d8e24820f015454340fd82da086207ac33504e203f2073c96316fe2e541288d9881cb13b41f840cb8a821eec5ba40bf928e21640c08994816b1f8414487b281170d0429c8d9b1995019e4a1896502f6263202fc135026e12f2022c4ed1bd2305a01fc2b7186e3c5c26c82fb1a1d00c62a28011016a074401f853f07f600c410d8ea1085a2e7c315849f008705b47938d010fba02ec5ac40318a8a00fc66f8cc1016a00fc66f854d0c5e171c0188043008a09dc1378c2504c607140e88b9f065a017c4098345059e05b4007405f99520d446ae40458a8a00443c58ca91e961bb45da86ee8087309413180b5007e337c0e283fb0a7e00c40e88b9f065a0114601804304ee039c6484045822223f2021c54d0c5e171c4098ca906a2044a01fc545016a00fc065842d04c610a423b821b1d4202640508ee900620744021805f008a2b0431785c700ce2d8c6018d130e0208b437c832d151a0d641a984af0ec9019e56086350bba15141318477127a251c03383090b1624da033c54508ee00444c78b3f1bee2cf2022c5450022017c05a803f1d423ba405080cb085a10a423b804304c6026401881d100ce098c04c8525008a149413782630132033c1ee8cd506360fa4170800f18ea0abc1db83bb0552300466685470c5e171c30b808b0ab61ccc39683f9090a121c251818509ea05640dc81a515b6135402c810d0a8e18e42ea862f0c2e171c045855b0e66) (ReplayFast.packedGroup 6 0x54a08eccd70496277a01ec05f026a337c00d831b07ce047478d803d01bf28e451f8148807b006c18d80311a92017c1f3817719be1e1c008803d01be086c1c0823d05921fe43fd87c1153500f602f8cdf02ee04dc01e8035167a00645c2403d863204dc09a805700221c3c4df803d1ac206c415c84f082ef00c4008873882d7148c6a241539b920f540a4c25b085904b629185290ff5047666d8d4d07fe10b2089c4af0a46126c1188aac80bf2c9c02f40ab9332252c0c0885c80bf017c27a8187165a04e408d8119014f0c6c0188e5519be029c11180ab114205cc16740ab90fe02aa053c031014e07446fe820f16ea10b40b980ab1a15029e0bb883c80bf337c008801d80361eac0a8813880370ff400d831b1bde007409680a71daa38b45f984f517aa11b461384a300be044c323886b084a0b8415b8b4b15ce00c43c3814b1b3e047403481e7131d01a60348d1306de1ce434c411d8d6e148c1554113803a006c1fe842d01c72bac7ad40a7803a006c1fe831b1bde29a200ecb650037006c0b0801c808b01fc381870d0de207ec152401d87fa10b400d801d008a2fcc00284c1059d006e00d8a3d18b600d200dc04517e6029c08e83e909ce054c00d83fd1c5a0a640a480e30225052614c87df083609f40a4411d82a6029c0228bf300360ff4716829907ce04745ea89cd07b610944c781e716fe07320a9c04517e6029c1f884e71c4a2f4400d83fd1c5a0a640a48425059d05261fe8113885a079438740a791fa02c45c94045814e0ff402240a781620ff424a8b6109d22f0447e401b814e006c57a822e8037029c1fe8149038636fc058815f0036079461e41119ece2142053c11107fa10b421480a709ce038c3ef837a82230ff421681d11806301408888a10225029e1fe8149085a2fac018842902a606bc440823d1bde0fc479c80450496062409b8223014d055e118851b151a151c6e0864d02ae04b41d3846719fe05ac0c6c757095e1d520b5c49b0d9105266f38bf281cb052405fc18d1a9e1f8a055c2d3015602fc29f83fb19be10b40ef82d0817f0b4c53d80ab0022079c161827916523094200842908ee2dfc05f881902761f5c1e88933118221d406b866a817f098c18480e30eb61dc43c6897305a902ae53d81d116d602ac62a842d08522bb4138835b1a3e3d546de8c8108ee273c6d180bf03e205ac53480e485a707ac62642d196fe04c4008832702f90b36421885c833712940df819a858f0dbc73142bf80ca3c3c4da887b0302257215ec88113850a9e28e82a68347068c67842bb85ee297215cc47708ea13b4212883c828f051c0fe8ad3190e112421f833f1cc6144215ac52b046612b46a242b3946200c2158cf5f0cd10abe212827a855b0de41c0834115e50a9e29582a68557185435b42a78a461eda150c92510720a844964207840e0cfa14dc0a904ae0d7a144c5311a8d07ce29381f31b4229da141c21d15de099a13bc0351dd200e2137c1e5006109b6008825d04d70874133c22100e909862e88d8c84af141c5c040fd8a1e141c07e424b80de2cf20d3c9bf12fe089447c40b1834e13dc2778acf060230342138429183609441608ce101623284125825707763b040f288d681630e3c05883ec849729a41f641a7834e336c6a68d3a834f0bd45858c1b07fa3a945bf81eb11f9034657a8a4309e903164df80c5034e193c30d80d1129e07f40bd896c8357150422c41a7819e2bc44cf40c5819e00e401b8aed0096000c06280d191b203444584017802e004412581ab0a5e0974110807516de2e9c38881a684bb292c00841a78df219dc346867507c219f200bc011049609743888017034e292a00bc8a7019e005c72a8037007230941728003000e012c03782bf018a1aec166888301a224aa12ec011019e01d4525424b88d617da0d3c1db019e00440d5852f047601d45b78ba7114e1c4409d889b156a0024001825f141622d421e8cbb034e273211dcc45002104c610e8b6a8227044c098423986da297211bcc1f147213ba09ecafb027a2902116c3f5087108a6026804b0475089e29985568257110c5e141058a8214ec1ed40c9837e19f2051ca131d7e312a03ac1e5044601d4298855103b601d411181e714d614c406488a9087e06d428880a3025635c40828039006e013461441058276226c082412b94de3bfc67d4105847a1a244f786810cfa129c33d40a3844601d406481e71152028c075810514de3bfc6034105847a0414344812a820b08f445b86988193088c03a81e7020a032400b8c251caa0d9417286bb0d860c3435e412b8d32195a082c22300ea29ac0758208819329ac10440a39cb63d0203ac1e500e901e64918925053e20e203ac0a300ea2bb4612836480eb01d409d80a303ce0d7c19d80c90ce501d60518223020a01e403a831b025619240ba81e709c2059e27682ce8257079c1b24075952e0fc402680750b51028e051803918ce3094026807302ee25c407bc6b902d21b1a051c1e70446041403c80a30276076c0f1812b01ee097c064889b02ce0b5c1138551188a141c72e8834844f088c2a784ed0416001412e4167844631242a7820b000a05d40b382cf035b16b42748ba914dd059e11e868913bd03de07b822282570414111807903c6076c13d80f7844e06b4116812a8147079c111810500f208dc0ed80a316ca)))) (q (q (ReplayFast.packedGroup 6 0x2a4441c891102fe242a02cc2b10dae12740ad8f710326197200bc011188a11a4525813b14f601d41b3805f0a5e00bc0f3801703ba2acc068889b05622ad4046800900060d046448a0b116a051c52d8be9195a3a1c42289cd10da21e45238869105a093425584a900b215ea06bc1e7002d03460088c4508d229ec52580750a5e07a40ee8ab311362ad41a08c8914b601e202fc01104ba088410e823b00ea017c1df8bab0c3d017e008825d044214bc09d821d047601d4699846b0406034406b80d9105e395401b8039184a2f54002800704521c4402f88ed052a335c4788225121d0366008823b04ba08740d640d78022097411082ca81a3079412e40cb984a2bb45b940bf91d2276406e88c2816328ac6d2407f85520ec403f40ab892e066a053c6ff04d5025645481b280ff0e7458d407b880e2f6a021c50f008501a604280d880bf167c1c1405b8052067a028caf7043e0fc41f589eb147a35f400181270199011e29882830aa5011657b81a4807b119c08b4025856e245200eccfb0021006e023846d0022009400e805b00d2006c022804708da119c13f401b808e11b401e804500fe006c23387871a921d6c3ca80510fd2075c3fc405187f204b425784350ed2183c28b85d6808f009401e804700be01440058e5c80a3009402f8b3b007a011c1c8807b064202541db829300d201446254095954e3d42041c89b03ce0352034c03d004a006c073405f9966017a028ca5f1cb9011e19b8b70808b00741f5803d0036009402485a5008e348c02280510a260e9c1da85250a8e18bc3168a2300d2175c24d878f031a2a2a034cf4b0ac61baa02fc03d003a006c6b28cdb07d9011e01e803108461094022802514be2dc45c68e5c808b00f40188545004a0cdc008828503d62acc0238b7b084a0112028c01b007a0144073802480a3009401e801b00a21694024405b876a0faa028c03d00361bb4654801b007a055c3c74045803a07940f5885b1232223445780d700b50096012801d07d500960228a6b008a11b4012801b00a2017c619405183a6020c0a884f0808b004400d803d00d235240128045074e00740e9839f00a2119c3c3812d012a04a40a889b3014e1e544118410814f091440d8d670f2902561838ad909e90146012803d03a601a41d3801b09e2020c27b81510612348c13180508107362456c8a5280d31514008801b006201a407280251b12074c27b84f115b2294409181e511f501a6012801b08ce04cc0e9808300d213d2041c01b0a8a04cc0128d8900622a9c058406982a20c1a012c01d07e2006c04184e701a2011404180a709ce13b405580bf085a00f45f58031077e009406f8083014e139c27683c111b6076c0f3809516de06c46858175028601a433f40bf804a00c406f80450106029c27384ed0782142c282846f015602540fe8e28814f0c845f58aa7013b00c43664083864200941de804501060ffc14a809d014e2a9c59e842e814f141428582bf0846312a04ec083003600942008cf3017e0f0446d8321008a06a457f80a703ca10bc544897881070c845f583bf003600941de842901ca020c2788aff03ca029a041c4291b96374c0f28152804b14f469183fb19be119c01e808316de37fc012408380520fec13e8b711a16344c1034045808a01ee00e83f0808b128c022807b010613b458185ad06320c845708adb013a029c1df81e519be1e1c06f873902c9029e2cf88fa813b0c6400883da810711b45778cf7013a16b456c407b8062006c2a287f1009216b403d84210022374c1ed407b8036012403d85ad006213bc0418ad9028a383a03dc46707f6117478340518de21cc416a870c808b128c27a830909e2119c236803d0036007406580510252049c1e080e30f0e03440538d7d03ce01ec081804481c7034401840cb894613d4278846d00220c6400d83db019600c402484211ba5032e25184f511b613c4236801106320f6c0c3803d08ce006c00e8787073e03bc07181b101a2032c01a82770229032e236801108ce032c0f38b6f1142116c0ba851716c607f444d868b0d6e044c35840cb80221c3c4df841f1102074406540d188da034405840ef88ce11b414580b101bd038e25184f109ea11b423381870f0e038c04ac4f108da13d446d801106320f6c00d801d012a26040828e5501de07e40f3889b0cd503be0db81ab06de055204ac4f1007a11b4008801b047a088c0db8e9d03ca0252071c4a312ce10cc4c880e3154e05ec17440e385721c3a041c3c5098a236a01ecb65003b00f400e842501c6020c00e803d075604dc00d80b189da10942108467002207940f0870f1cee28e43fb8c87009208f44b388810221020e041801d09ea00f41d5842503ca07842f1812b18de0dcc1f4408387d204dc0088083003a00f41d584670fe216b421083db164e07940f081eb1bea03bc16383770a21020e058803d07562c9c77881e503d6020c1cb40b1803a00f400d8425075633644e6401d803a0f9c41b401d87d200745e3801d0b622bfc278401d807a00740a4813500362d2c058811f166623ea0a9c0490579007601e85b10c86052409b8139023200440f081eb11122c9c278801d1dc21a244e1414983ca00f209bc46d023b2bbc02f8558807b00f478a846d15de14142a9805f9c7a099a01ec17719be004402f8135007a0fa4666811d0606) (q (ReplayFast.packedGroup 6 0xc433f8db50c4a0352003c0070a7e14d4004800d88ea233c04e400984362762003c8e50436074410a81b1002236d46cf808f01e1000e0e88011000e093c640801f00120034001821b11ca08540d8849f1bf1000e0068009000e007c1278c8103a200440018021174a003c013898503ee377c1674021800e093c00881d119020024006802100560a54001821900ae11440b78c0301fe062c6d240218006093c64081d10022166c52b8d3f15f228cc483805500a6041c0148023004e08640988a151d9213bc1f68f1b05c2004c0be4003849e32040e88011000600842cd893d14ae01540278053020e08642288ec91d9e3214140810b060a047c6d24021849e32040e88011004200ae02a810705223aaa010c341049e007c3ff80031902074400882951e763b3410c8db515fe01b4032400d8012001c1278c8103a200340108db700560dc46894021849e32040e88020801b0024003824f1902074400680218172241c0148ee8801b001c127800d0b3624f452b8a330056013c1fd8d0f1cb100362858009000e093c64081d10182003414a802103f231cc01389848043001c00480c1001a3cec127829508060e340c88da4801b007c1278c8103a201541488ba502e61fc41674009800e093c0028009001a101c5aa8a25052a28e4324804f1a1d0036004801f049e32040e8800d004200ac1b885108057166c02980c68043093c64081d10022086c05e859b127a041c749401f849e32040e88011184a023c03e8db501c1003600680cf049e074400f8021142a0a5464782928043093c6858c8103a200444358511165a3a646cf80fc803f020c006c005049e32040e8801f052a05b410a8219001a017200fc009000a093c64081d10022041c10c88e504263b5c0b6821d052e19fc6028031050100360048005049e32040e88295052605b45958981042a0a0410e867f190600c2003c01f04b6001c0e8800d108e002c12c8d03053201540c5801f001a002c0e88259000e340c12d88470532013c0478e771426007c005825b000e07440068021108e0964681829900a600ac063805502e6085c027808f05ce39dc5e18b250a6a07bc06e8475003610b409f81e901f21fc4020884b109a021c414858d021a20940cc8eb28057007c12d800703a20034423800b04b2340c14c804f011e39dc592821b0fa6078c06e4021803e096c12c8007001600340e88011108e340c0838298803f007c010802b18de017c0fc81f703de025c02580530236023c149884b06ce079c00880611bbe213204bc01f004200ac02f81f91902074404b80a3179e0df2051c097003e0084015821d0682028c23c8a311981028e01080a300bd01860ca858d1126226c030817f016e21c4176887881470044666409780be00446e1829281273dc474386d71776197202fc01f043632040e8805f05260a5c63380530146112c21e89ae80bf008400f821d043600ac02f8057052211d423b8145003628544498a3100620a3a02fc08f009e015e02f82948057087410d8a13156631b4047807115da38641b284f71e6a0fc400987d4804332040e88a3314720084015805f00ae05bc74683711a2611342018155036d017e0e88a5b08960dc474640578056008402f8a3914660bdc0e880930652015c27880c308ae3a32049ca331472017c17b802103a20dec02b8093018602c4746402b804228e402f81d119e20714769816f09da3a341c68da4804300446ef801f00be086c0718625004207a404b402180be007c10d8625004207dc51c80e3146632040e88097014a022421e80648043007c02f802101c600ac0f2801e812f07e410d867280430084090847c80db0cfc1fd816280432a540718a3303ee281404b800f00420b3a02fca3914660744008805f00da03046da8e8c80db28e451981d1002201b40078d0306e236d407e406d803e079403680e30056007a02fc06d01c628e4519801f03a205b4228833f03ca00ae0f3802a803f320400880df146628e40658db5147228cc02f81d101ce340407283711dea008400f8b6a81cf28e422589d881cb320451c8a33019600440e88d0106ea2a0c55b812506e22b2c15d84f102720fac0d040e380e6023a06fcc810022037c047804f052a0a4c6da80cb83a22dd4065821081bf074400887d301be038c52d843d08961f744f8812506e2053412040e398de03a414a40df94f61f4c640847708f20fec2258c39038a20c41598f4681bb14d4223847681b3004411e4033875600ca06bc2cd144a2d82068c0770c95032e1b88ecc8193004c209408f954e09da046cc8d14f1022e5e881010925017e1a081d91d9a063a02cc4251771005e579808f14150046136801104ba08745d380111c22004453d8a4b00ea311402f852f0276005c10184730192016404681dd15661084068808a811b004402f813b002e032404680d7188a11cc53d8234811b017c0088a7b0406292c03a80cb066a02341b081e90411035e02f8011188a11cc53d8a4b00ea16440088a7b149631142978c25083e090c045c89b01162ad2064c2cb00be04ec0e280c912210346008852f17623b1a046c05f002231142398a7b149601d42c8841f0296355202cc0111496017c0f48aed0411005e0088a4b14f601d4622805f0a5e11a4453801701ae04ec03a81e903ba2acc5b78bb900b2224c0e48329009a) (ReplayFast.packedGroup 6 0xabc4db829d053e26f457a8850801b000c02440098006045c006800907fa3a9c05984a3157a004400488fd0006322c3c4874903ca237a006c1370d99002609b8003002201243c382a7191608f44408009001a1e52004c4a302ca13bc27881a3001100362b286530b821c8a004c01b1546289411b828d15f63b1419288a4800f06fc3c94003801a002410d80eb000e003c43480030012087410d8015002600bc33f401583ca0022001c0070006312c4e6800d001208740f28c52801f00240f380070006312c4e6800d001208741b281e5187e006c18d80c8801b002410d813b0596001c001807912462494071829d1259002600380030e1e00440478009002a01345208db5003e083a004c00703a200445b580090bb2023c0718aed0066036c172804b1b6a02841f88a7b002604bc07c8b7510021782004c00700061c3a003c1d10012086c00780071dd22a7c1058a7b0a7e36b2003c00f0012001c05781d10052003404c80a9041614d429f8475017d00360048007001e008c01481630bea002410f821b000e003c01080bb00060044079898f06be01dc3ee8ab7159634a40068bcc804702ec10d8011011e036c00a804d048217d43ee835e801f001c00480bb04360044007808f01b601347508a410482007e1c681a6801f002410d801f000e0744315853504aa094c1028251001e02e47828023119e2e4c08f88fa8047001c00481d10436007c3158535041a003c0018b890572263a00fc0070012003c05c8a311d422a7c7098a7b001a2d72007c21b01720744008853f07f62e7c3158a311d42010c24f4009801e0024001853f000e309400f81fd1856109401883fb03a22e7c233821d038a3d1c01181271e8229340ae4023804617341b78f3d051e2442011c5d3023217341b78f40803f0fec29f81d1173e18ac048801f146207b200fc35b12a9003e004853f000e000c0e8800f003e008c5b58027010a3bec1ad8d028047001c004800f0a7e074410e8479004610ec01d805300561fc427a83171cb209ec5b780c68077000c004800f043a11e40e8853f0c56008c21d8403184a00ec1608d4d09ea2c9c5b282cb054100ee00180070012003c00f821d08f2074429f81fd0c56309401d81671e3900ee011850b1d45008e004853f0006001c0fe800f043a11e400f8c2508ca13a4167401f83ca00a429f81d100b205046948162801f27640048003000e07f422f800f184a31242758eac801f00240018007184a14fc4ec81fd12b6142c0fe81c514520192004c009001e11cc00f821d044e069200fc009001e11cc6128007003e008426681e50012003c04d402183a207f426f81ec803f002400781e70135003e0048c25001e001c00f81fd038a00842118064804300240078b87003f00244ec800f94f611da004c009003e003c212846d003600c409d828f03ce245a00fc009184a00440018007003e07446248021063601a43248541004500860088003000e309400f81d1004208044ec4021827610141ad8c251892004431585111a4a0b5c4b18a3b195a24d443b8a171c9e00bc34b401f810a009c00d80ad18920d6c1398d77018e15041bc82f901ea0f5a004cc25000e002471e801f003604ec010803b0596246201dc15f084607441008df11749008609d81d103da00c40fe828f08c1007e0048c25000e000c00f802104f600ec18d8c488077174c16589348043001c00f800900062dbc612801118922dfc068802114763d844b040219cde3d0200fc9d900130024007c475043a0112004cc25000e000c0e88425006211b400d81ed0ba60a3c0fe82a110720c242314007800e3094004821d001e007c010847508ee00c400d867f0276079c44d40238c56008a015c40704aa008e5ff8efa804300240f38007184a000c0e8801100422c9c6ef87f10b5a3a3437082a107e20b2a010c00f003e002410e8007184a00840fb86cd002236d43128031002611e401182cb105d008e67f8a51157d0086010800f03a214fc00f8009043a001c612801103de3a340b68a2b088a10fc0da85110046119c27a8d4d0056004c18d80410276226c049803b1222060441c404184ea287a015c67f0e721e34017886710be120c4244023801e007c004821d013a11e2010c00f03a214fc00f8009043a001c61280030022008c4358c6905b6012c0278db500d63a340b68445087e13d442388dd08f238c4018828f0541007e0078009000e309400181d10022007c29f807b0c5600ac0108041000e309400781d10012007c001801100423a340b78cf11891010606980110d0208c4124402b804e2ffc085402183ee008200fc00f0012001c00f81f700223094010cdb515fe019200fc00903ce000c0038c25001e002410e8021003e15041c081ab06fe03ec058402183a200c4214867f0a0a100444d8219165a05ca00fc003000e3094624800f03a2002400f821917a20084285802b196e0cec07f8da480572f446128c4904f6374416b8da70982034c50488e70d350086315851106be2a14206827b05ae022a00fc1ff188d003e0f28009800e0744004853f1a0205b400f862b03da009c5ff8089001e0fec12f401f82da14fc0e88ed7003e01644ec401f9c863bba004c00703a200241098535003e233c4ec401f984a276423a84770062006c33f813b01a900260038c250022276453d8475119e))) (q (q (ReplayFast.packedGroup 5 0x155429880b510b2273c49e8e7713920a8c4e940058006004411e89be8003004c002800100e6002a002c013044200840048c2518da000c008823d1e6a22dc32b86bb0d7a0314132891a8003000c008823d00022acc01b803915e200140268171116e019a000c0130002002e5538035003207b428485548003004c57b801300de004400080511a350006037804b0bb2000c008823d07de002c5618b67003e1e9c00a8a570001007e0018011047a22dc1ef40158006004411e87a705921c1a005c013053601bc1f78071009e012c02689d90006004411e825701da0e34066800b03aa0a4c0f68a4100b63bbc0ac802b026e0a240e5802d116e005400f871b0e3202ac38e401f803606fc36d40158026292c1ef80b5139d003e01380290bda003a004c0110dfe000c00a823d1d3a0024111801f004500b61c282c480570e4c3604029876a1b02013c33d0d8100961b98238804700bc428401b933a23cc1c389a08013002433f401580122202009c0090d99003e1c886c0801b06fc27286308013000c00a803102be058400685450012003c4ba8425002600f400d89e10046139c2768a3d1c4a0094111813b12ce06740878e5302fe035a012c4b3047e062a011c16102be30840f480a915da178a009c015001a0024007854508ee008c018816102be25d401281c5006200440df80130b6a18e45608a210e91008e018816102be25d40128431038a004423d8d910a8e18d431686390b66288c2ea8013000e06ec0de8745192e32f45fc82f3096a04240bc4013884a057c0b0815b030600b40ce81e91651003e00a800d00122c2c018816102be347c59440098046002400a8031001a1514009800f08ed004e1fe8011171a04f2007c015001a004c013803102be05842128025001e28f4387400f802a0034018816102be004c01284250012008c0e280270022178c1d5803515261a9400740259272110c0e04023802a003401e8027035e03dc4b34009804e002400a800d004e00c40b089a70022057c01185470c5e171c2f880250a8e18e42ea879d013e091a012c545001a00c40b089a7038a057c1fe8011005201b401286c1175a098c213893902b206745c9800700fe08aa014c3fd007e11dc0e386c08013005400680310a8a00f400488cf13c20564387402784de0052011cd5700da1e8a00ac081002a1d02009c095002500860018074803f2acc5768c2503e900560f78081002a00443c14015802a08cc0f780490a42151c546864d0c721754123819705e608cc23d8bf90212018c0bc8631096900561198545086209840dc8015151a128c2f7401584c207bc0408a788027053c745400f9372) (ReplayFast.packedGroup 4 0x1a2411e80011b5100761fa85828033033c0168018803708c43da400980020022002c0010009005e00580d9002e1a12002c003000a002c06c866f002f08c40044005806608cc0f784af095a05a4005800500620364000801712ea25b200bc6af001300bc4304005894612b425780050efe002c00c8169046610c40e78f2b03e616fc1d385c91d0a06143be89e1195a1242002c0050a2a0fd40e785230c5216fc6ce4005800a08cc291832d0a0205a46ce81f30b860e9c306822d050e0de4004400580520012007c00301b1001e002800700262c7c00880030016002406c813b142a0fa40ed88b7004a277a003c01500262f240108a49006e110c00e8023000e003c00180d9006a267a007c007000a004c5e4802100ee00dc17b8cab1492110c00e843d004e000c00480d9002e003c1be8341134a2fbc59a88b70035001e0098021149200dc221801d0046007c04f800704d200e42fa800301b227f201cc00500262f242258b1f059d00de002801300422924013800900060ab201ac79d04d21eb2009c047002500ce08e8012806304dc009402d95de004a015ca6b002500a62a78012804f14c4009402388d2004a010c46b0025007e04680128033008400240158026029c002400b802608840024009802609ac002c013000a000c0088af70002)) (q (ReplayFast.packedGroup 3 0x2c33240018022002c00180150002006c002803a8003004400188b7000200440058681000b003c0044001806200040018021002e00440018269116e0fd400285230aca194432986050c0e05ac6528418802b00440018035004a00c401c8019002a001400e40258022000c0128021004d00ee35a80210d0d005600a86fa807300543694037802a3dc201ac0150f3900ce00a868e805f0054348402d802a1a52014c0150d05009e00a879a804b00543f64021800a05a41198cbd0f7a194c27f8f08803f000c45b4019802a1c12009c0010006007c008800b00321a2411e81c50492004c643401f838a002c00c80030022) (ReplayFast.packedGroup 2 0x4400f8001000e002c00281bf0022000c33c8681056a19ba003c00109ba002c0028013000e008c33b8001037e002428b85cf001a2edc01b4009801600140088001000600b401481bf185e149c2c283b31a8a00cc0c2802f09463a2a000c00300220004015801b0016001433e40018022000c00087b3000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22944 : (runProg 6 (evenMask 217) (s22944,get4 s22944 0) p22944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h44 h52 h64 h84 h90 h94 h100 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u3 := (R (R (R (R Z4053 u14 14) u22 22) u78 78) u86 86)
  have u67 := (R (R (R (R Z4054 u14 14) u22 22) u78 78) u86 86)
  have u5 := (R (R (R (R Z4055 u14 14) u22 22) u78 78) u86 86)
  have u69 := (R (R (R (R Z4056 u14 14) u22 22) u78 78) u86 86)
  have u29 := (R (R (R (R (R Z4923 u14 14) u22 22) u78 78) u86 86) u93 93)
  have u32 := (R (R (R (R (R Z4924 u14 14) u22 22) u78 78) u86 86) u96 96)
  have u36 := (R (R (R (R (R Z4925 u14 14) u22 22) u78 78) u86 86) u100 100)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s22944 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5837,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1377,(R (R Z7814 u44 44) u108 108),Z1377,Z1377⟩,(R u121 Z2542 121),Z3763⟩,⟨⟨(R u1 Z398 1),Z6896,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1762 u100 100),Z2729,(R (R Z4783 u22 22) u86 86)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z7398,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u71 Z2019 71),(R u57 Z2947 57),(R (R Z5018 u14 14) u78 78)⟩,⟨⟨(R u20 Z982 20),(R (R Z7650 u28 28) u52 52),(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z2240 u108 108),Z3337,(R (R Z5301 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6589,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u90 Z1436 90),Z2590,Z3826⟩,⟨⟨(R u90 Z469 90),(R (R Z7078 u44 44) u108 108),(R u90 Z469 90),(R u90 Z469 90)⟩,(R u36 Z1825 36),(R u62 Z2789 62),Z4876⟩,⟨⟨(R u71 Z745 71),(R (R Z7457 u44 44) u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2076,(R u57 Z3022 57),(R (R Z5041 u14 14) u78 78)⟩,⟨⟨(R u7 Z1149 7),Z7702,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 Z2360 62),Z3427,Z5479⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R Z6804 u52 52),(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,(R (R Z1603 u93 93) u96 96),Z2644,Z3874⟩,⟨⟨Z535,(R (R Z7167 u44 44) u108 108),Z535,Z535⟩,(R Z1920 u69 69),Z2858,(R (R (R (R Z4929 u14 14) u22 22) u78 78) u86 86)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z7520 u52 52),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R u121 Z2125 121),(R u121 Z3060 121),(R (R Z5216 u22 22) u86 86)⟩,⟨⟨(R u32 Z1202 32),(R Z7738 u28 28),(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2434,Z3575,Z5723⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z6852 u44 44) u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1706,Z2663,(R (R Z4743 u14 14) u78 78)⟩,⟨⟨Z580,(R (R Z7268 u44 44) u108 108),Z580,Z580⟩,(R (R Z1974 u110 110) u118 118),(R (R Z2899 u52 52) u64 64),(R (R Z5002 u14 14) u78 78)⟩,⟨⟨(R u90 Z910 90),(R (R Z7584 u44 44) u108 108),(R u90 Z910 90),(R u90 Z910 90)⟩,(R (R Z2186 u108 108) u122 122),Z3231,(R (R Z5271 u22 22) u86 86)⟩,⟨⟨(R u94 (R u90 Z1319 90) 94),Z7779,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,(R (R Z2475 u44 44) u64 64),Z3675,Z5772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5852,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1384,(R (R (R Z7828 u44 44) u52 52) u108 108),Z1384,Z1384⟩,(R u121 Z2550 121),Z3780⟩,⟨⟨(R u65 Z421 65),(R (R Z6955 u44 44) u108 108),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u36 Z1773 36),Z2757,Z4812⟩,⟨⟨(R u7 Z714 7),Z7412,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2030,(R u121 Z2957 121),(R (R Z5023 u14 14) u78 78)⟩,⟨⟨Z1062,(R (R (R Z7683 u44 44) u52 52) u108 108),Z1062,Z1062⟩,(R Z2316 u61 61),Z3375,(R (R Z5306 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6744 u44 44) u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R Z2608 u118 118) u122 122),Z3835⟩,⟨⟨(R u90 Z482 90),(R (R Z7124 u44 44) u108 108),(R u90 Z482 90),(R u90 Z482 90)⟩,Z1871,Z2828,Z4888⟩,⟨⟨(R u71 Z751 71),Z7473,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2081 u100 100),(R u57 Z3032 57),(R (R Z5048 u14 14) u78 78)⟩,⟨⟨(R u71 Z1165 71),(R (R Z7719 u44 44) u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2402,Z3449,Z5494⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6820,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2648,Z3878⟩,⟨⟨(R Z543 u67 67),Z7185,(R Z543 u67 67),(R Z543 u67 67)⟩,Z1925,Z2864,(R (R (R (R Z4933 u14 14) u22 22) u78 78) u86 86)⟩,⟨⟨(R u65 Z843 65),(R (R Z7529 u28 28) u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2136,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5221 u22 22) u86 86)⟩,⟨⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z7744 u28 28) u44 44) u108 108),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2441,Z3591,Z5739⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z6859 u44 44) u108 108),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u36 Z1726 36),Z2694,(R (R Z4748 u14 14) u78 78)⟩,⟨⟨Z593,(R (R (R Z7288 u44 44) u52 52) u108 108),Z593,Z593⟩,(R u7 Z1984 7),Z2911,(R (R Z5006 u14 14) u78 78)⟩,⟨⟨(R u20 Z926 20),(R (R Z7595 u28 28) u52 52),(R u20 Z926 20),(R u20 Z926 20)⟩,Z2207,(R (R Z3235 u61 61) u64 64),(R (R Z5275 u22 22) u86 86)⟩,⟨⟨(R u90 Z1328 90),Z7788,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3712,Z5784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1389,(R (R Z7843 u44 44) u108 108),Z1389,Z1389⟩,Z2566,Z3787⟩,⟨⟨(R u65 Z428 65),(R (R Z7012 u44 44) u108 108),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1808,(R (R Z2767 u118 118) u125 125),Z4864⟩,⟨⟨(R u7 Z722 7),(R (R Z7440 u44 44) u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2044,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5033 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1074 u69 69) u86 86) u93 93),(R Z7690 u28 28),(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,(R (R Z2342 u110 110) u125 125),Z3385,(R (R Z5310 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z6780,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R u32 (R u29 Z1557 29) 32),Z2613,Z3860⟩,⟨⟨Z503,(R (R Z7141 u44 44) u108 108),Z503,Z503⟩,Z1899,Z2837,Z4899⟩,⟨⟨(R u32 Z777 32),Z7482,(R u32 Z777 32),(R u32 Z777 32)⟩,(R u57 Z2089 57),(R u121 Z3046 121),(R (R Z5052 u14 14) u78 78)⟩,⟨⟨(R u71 Z1172 71),(R (R (R Z7728 u44 44) u52 52) u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2413,Z3495,Z5501⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6839 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u65 Z1692 65),Z2655,Z3882⟩,⟨⟨Z547,Z7227,Z547,Z547⟩,Z1942,Z2869,(R (R Z4955 u14 14) u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z7537 u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2157 u44 44),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z5261 u22 22) u86 86)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R (R Z7752 u28 28) u52 52),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2448,Z3616,Z5745⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z6874 u44 44) u108 108),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1746,(R Z2714 u84 84),(R (R Z4773 u22 22) u86 86)⟩,⟨⟨(R Z597 u108 108),(R (R Z7303 u44 44) u108 108),(R Z597 u108 108),(R Z597 u108 108)⟩,(R u7 Z1996 7),(R (R Z2926 u118 118) u128 128),(R (R Z5010 u14 14) u78 78)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z7608 u44 44) u108 108),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2230,(R (R Z3258 u125 125) u128 128),(R (R Z5283 u22 22) u86 86)⟩,⟨⟨Z1358,(R (R Z7799 u44 44) u108 108),Z1358,Z1358⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3735,Z5794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z6341 u52 52),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1393,(R (R (R Z7851 u44 44) u52 52) u108 108),Z1393,Z1393⟩,(R Z2584 u52 52),Z3805⟩,⟨⟨Z440,(R (R (R Z7032 u44 44) u52 52) u108 108),Z440,Z440⟩,(R (R Z1816 u67 67) u100 100),(R u62 Z2777 62),Z4869⟩,⟨⟨(R u71 Z736 71),(R (R Z7451 u28 28) u52 52),(R u71 Z736 71),(R u71 Z736 71)⟩,Z2064,Z3018,(R (R Z5037 u14 14) u78 78)⟩,⟨⟨(R u7 Z1141 7),(R Z7696 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2347 u125 125),Z3415,Z5468⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),(R (R Z6789 u44 44) u108 108),(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,Z1598,(R Z2637 u52 52),Z3864⟩,⟨⟨Z522,(R (R Z7148 u44 44) u108 108),Z522,Z522⟩,Z1909,Z2853,(R (R (R (R Z4922 u14 14) u22 22) u78 78) u86 86)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z7497 u44 44) u108 108),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R u121 Z2117 121),(R u121 Z3056 121),(R (R Z5056 u14 14) u78 78)⟩,⟨⟨Z1182,(R Z7734 u28 28),Z1182,Z1182⟩,Z2430,Z3522,Z5709⟩⟩,⟨⟨⟨Z334,(R (R (R Z6844 u28 28) u44 44) u108 108),Z334,Z334⟩,(R u65 Z1700 65),Z2659,(R (R Z4736 u14 14) u78 78)⟩,⟨⟨Z573,(R (R Z7261 u44 44) u108 108),Z573,Z573⟩,Z1954,Z2876,(R (R Z4960 u14 14) u78 78)⟩,⟨⟨Z859,(R (R (R Z7562 u44 44) u52 52) u108 108),Z859,Z859⟩,(R Z2162 u44 44),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R Z5265 u22 22) u86 86)⟩,⟨⟨(R u121 Z1277 121),(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2452,Z3651,Z5754⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z6880 u44 44) u108 108),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1758,(R (R Z2718 u84 84) u100 100),(R (R Z4779 u22 22) u86 86)⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z7358 u28 28) u44 44) u108 108),(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,(R u71 Z2012 71),(R u57 Z2939 57),(R (R Z5014 u14 14) u78 78)⟩,⟨⟨(R Z969 u67 67),(R Z7632 u52 52),(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z2236 u108 108),(R Z3263 u125 125),(R (R Z5294 u22 22) u86 86)⟩,⟨⟨Z1373,(R (R Z7808 u44 44) u108 108),Z1373,Z1373⟩,(R u57 Z2518 57),Z3757,Z5812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1378,(R Z7815 u52 52),Z1378,Z1378⟩,(R u121 Z2544 121),Z3775⟩,⟨⟨(R u1 Z405 1),Z6909,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1763,Z2735,Z4803⟩,⟨⟨(R u7 Z707 7),Z7400,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2021 71),(R (R u57 Z2948 57) u61 61),(R (R Z5019 u14 14) u78 78)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z7656 u44 44) u108 108),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,Z2241,Z3339,(R (R Z5302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6597,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1445 u84 84) u96 96),Z2596,Z3829⟩,⟨⟨Z470,Z7086,Z470,Z470⟩,(R u36 Z1831 36),Z2825,Z4881⟩,⟨⟨(R u71 Z746 71),(R (R Z7464 u44 44) u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2077 u100 100),(R u57 Z3029 57),(R (R Z5044 u14 14) u78 78)⟩,⟨⟨(R u71 Z1158 71),(R Z7703 u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2362 62),Z3430,Z5480⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R Z6808 u28 28),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R Z1605 u93 93),Z2645,Z3875⟩,⟨⟨Z538,(R (R (R Z7168 u44 44) u52 52) u108 108),Z538,Z538⟩,(R Z1921 u69 69),Z2859,(R (R (R (R Z4930 u14 14) u22 22) u78 78) u86 86)⟩,⟨⟨Z811,(R Z7522 u28 28),Z811,Z811⟩,(R u121 Z2126 121),Z3069,(R (R Z5217 u22 22) u86 86)⟩,⟨⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z7739 u28 28) u52 52),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,Z2435,Z3577,Z5725⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6853,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1712,Z2664,(R (R Z4745 u14 14) u78 78)⟩,⟨⟨Z583,(R Z7270 u52 52),Z583,Z583⟩,(R (R Z1975 u110 110) u118 118),(R (R Z2900 u52 52) u64 64),(R (R Z5003 u14 14) u78 78)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z7586 u52 52),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R (R Z2187 u110 110) u122 122),(R (R Z3232 u61 61) u64 64),(R (R Z5272 u22 22) u86 86)⟩,⟨⟨(R u94 (R u90 Z1320 90) 94),(R Z7780 u52 52),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R (R Z2477 u44 44) u64 64),Z3707,Z5776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5855,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1386,(R (R Z7837 u44 44) u108 108),Z1386,Z1386⟩,(R u121 Z2551 121),Z3782⟩,⟨⟨(R u65 Z422 65),(R Z6992 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1791 u3 3),Z2758,Z4857⟩,⟨⟨(R u7 Z716 7),(R (R Z7419 u44 44) u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u36 Z2036 36),(R u121 Z2961 121),(R (R Z5026 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R Z7684 u44 44) u108 108),(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,Z2332,Z3376,(R (R Z5307 u22 22) u86 86)⟩⟩,⟨⟨⟨Z87,(R (R Z6760 u44 44) u108 108),Z87,Z87⟩,(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z2610 u122 122),Z3854⟩,⟨⟨(R u90 Z486 90),(R Z7132 u28 28),(R u90 Z486 90),(R u90 Z486 90)⟩,Z1879,Z2829,Z4894⟩,⟨⟨Z754,(R (R Z7475 u44 44) u108 108),Z754,Z754⟩,(R Z2082 u100 100),(R u57 Z3033 57),(R (R Z5049 u14 14) u78 78)⟩,⟨⟨(R u71 Z1167 71),(R (R Z7723 u44 44) u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2403,Z3469,Z5497⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6829 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2649,Z3879⟩,⟨⟨(R Z544 u67 67),Z7193,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1928,Z2865,(R (R (R (R Z4934 u14 14) u22 22) u78 78) u86 86)⟩,⟨⟨(R u65 Z845 65),(R Z7530 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2141,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5258 u22 22) u86 86)⟩,⟨⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z7746 u28 28) u52 52),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,Z2443,Z3613,Z5740⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z6861 u52 52),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1729,Z2697,(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R Z594 u108 108),Z7298,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u7 Z1986 7),Z2914,(R (R Z5007 u14 14) u78 78)⟩,⟨⟨Z954,Z7597,Z954,Z954⟩,(R Z2210 u44 44),Z3254,(R (R Z5276 u22 22) u86 86)⟩,⟨⟨(R u94 (R u90 Z1331 90) 94),(R (R Z7791 u44 44) u108 108),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3713,Z5786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1390,(R (R (R Z7844 u44 44) u52 52) u108 108),Z1390,Z1390⟩,Z2579,Z3789⟩,⟨⟨(R u65 Z430 65),(R (R Z7018 u44 44) u108 108),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1813 u67 67) u100 100),(R (R Z2769 u118 118) u125 125),Z4866⟩,⟨⟨(R u7 Z723 7),(R Z7445 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u36 Z2047 36),(R u62 (R u57 Z2966 57) 62),(R (R Z5034 u14 14) u78 78)⟩,⟨⟨(R u7 Z1132 7),(R Z7692 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2344 u110 110) u125 125),Z3386,(R (R Z5311 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z6782,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u32 Z1560 32),Z2632,Z3861⟩,⟨⟨(R Z514 u3 3),Z7145,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1902,Z2840,Z4901⟩,⟨⟨(R Z780 u14 14),(R (R Z7483 u44 44) u108 108),(R Z780 u14 14),(R Z780 u14 14)⟩,(R u57 Z2095 57),(R u121 Z3047 121),(R (R Z5053 u14 14) u78 78)⟩,⟨⟨(R u71 Z1174 71),(R (R Z7729 u44 44) u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2423,Z3512,Z5502⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6840 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1694 65),Z2656,Z3883⟩,⟨⟨Z548,(R (R Z7244 u44 44) u108 108),Z548,Z548⟩,Z1943,Z2872,(R (R Z4956 u14 14) u78 78)⟩,⟨⟨(R u65 Z853 65),(R (R Z7548 u44 44) u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2159 u44 44),(R (R Z3119 u122 122) u128 128),(R (R Z5262 u22 22) u86 86)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2449,Z3617,Z5747⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z6876 u52 52),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1755,(R (R Z2715 u84 84) u100 100),(R (R Z4775 u22 22) u86 86)⟩,⟨⟨(R Z598 u108 108),Z7344,(R Z598 u108 108),(R Z598 u108 108)⟩,(R u7 Z1997 7),(R Z2927 u118 118),(R (R Z5011 u14 14) u78 78)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z7614 u44 44) u108 108),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2232,(R (R Z3259 u125 125) u128 128),(R (R Z5288 u22 22) u86 86)⟩,⟨⟨(R Z1363 u28 28),(R Z7801 u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2507,Z3738,Z5800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6345,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u90 Z1423 90),Z2585,Z3806⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z7049 u44 44) u108 108),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,(R Z1817 u67 67),(R u62 Z2780 62),Z4872⟩,⟨⟨(R u71 Z739 71),Z7453,(R u71 Z739 71),(R u71 Z739 71)⟩,Z2070,(R u57 Z3019 57),(R (R Z5038 u14 14) u78 78)⟩,⟨⟨(R u7 Z1145 7),Z7697,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2351 62),Z3422,Z5470⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u14 14) u22 22),(R Z6791 u52 52),(R (R (R Z268 u5 5) u14 14) u22 22),(R (R (R Z268 u5 5) u14 14) u22 22)⟩,(R (R Z1600 u93 93) u96 96),Z2640,Z3866⟩,⟨⟨Z525,(R Z7150 u52 52),Z525,Z525⟩,Z1911,Z2854,(R (R (R (R Z4926 u14 14) u22 22) u78 78) u86 86)⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z7499 u52 52),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,(R u121 Z2119 121),(R u121 Z3057 121),(R (R Z5211 u22 22) u86 86)⟩,⟨⟨(R u32 (R u20 Z1187 20) 32),(R Z7735 u28 28),(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩,Z2431,Z3525,Z5710⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z6846 u28 28) u52 52),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u65 Z1701 65),Z2660,(R (R Z4740 u14 14) u78 78)⟩,⟨⟨Z574,Z7262,Z574,Z574⟩,Z1963,Z2877,(R (R Z4963 u14 14) u78 78)⟩,⟨⟨Z864,(R (R Z7563 u44 44) u108 108),Z864,Z864⟩,Z2171,(R u62 Z3191 62),(R (R Z5266 u22 22) u86 86)⟩,⟨⟨(R u94 (R u90 Z1315 90) 94),(R (R Z7772 u44 44) u108 108),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,Z2453,Z3653,Z5759⟩⟩,⟨⟨⟨Z386,(R Z6883 u52 52),Z386,Z386⟩,(R Z1759 u100 100),Z2719,(R (R Z4780 u22 22) u86 86)⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z7360 u28 28) u52 52),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R u71 Z2013 71),(R u57 Z2940 57),(R (R Z5015 u14 14) u78 78)⟩,⟨⟨(R u20 Z971 20),Z7634,(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z2237 u108 108),Z3328,(R (R Z5296 u22 22) u86 86)⟩,⟨⟨Z1374,(R Z7810 u52 52),Z1374,Z1374⟩,(R u121 Z2535 121),Z3759,Z5816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5845,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1379,(R (R Z7823 u44 44) u108 108),Z1379,Z1379⟩,(R u121 Z2547 121),Z3776⟩,⟨⟨(R u65 Z415 65),Z6911,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1764 u100 100),(R Z2740 u61 61),Z4807⟩,⟨⟨(R u7 Z710 7),(R (R Z7407 u44 44) u108 108),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2022 71),(R u121 Z2955 121),(R (R Z5020 u14 14) u78 78)⟩,⟨⟨Z1023,Z7659,Z1023,Z1023⟩,Z2295,Z3341,(R (R Z5304 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6716,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 Z1461 29),Z2602,Z3830⟩,⟨⟨(R u90 Z476 90),(R (R Z7091 u44 44) u108 108),(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2826,Z4882⟩,⟨⟨(R u71 Z748 71),(R (R Z7470 u44 44) u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z2078 u100 100),(R u57 Z3030 57),(R (R Z5045 u14 14) u78 78)⟩,⟨⟨(R u71 Z1161 71),(R (R Z7708 u44 44) u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2365 62),Z3445,Z5492⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),(R (R Z6814 u44 44) u108 108),(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,(R u32 Z1614 32),Z2646,Z3876⟩,⟨⟨(R Z540 u67 67),Z7173,(R Z540 u67 67),(R Z540 u67 67)⟩,(R Z1922 u69 69),Z2860,(R (R (R (R Z4931 u14 14) u22 22) u78 78) u86 86)⟩,⟨⟨(R u1 Z823 1),(R Z7524 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2128 121),Z3071,(R (R Z5219 u22 22) u86 86)⟩,⟨⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z7741 u28 28),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,Z2437,Z3579,Z5730⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z6854 u52 52),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u36 Z1723 36),Z2665,(R (R Z4746 u14 14) u78 78)⟩,⟨⟨Z586,Z7278,Z586,Z586⟩,(R (R Z1976 u110 110) u118 118),(R (R Z2904 u52 52) u64 64),(R (R Z5004 u14 14) u78 78)⟩,⟨⟨Z917,(R Z7588 u28 28),Z917,Z917⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z3233 u61 61) u64 64),(R (R Z5273 u22 22) u86 86)⟩,⟨⟨(R u94 (R u90 Z1325 90) 94),(R (R Z7783 u44 44) u108 108),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,(R (R Z2480 u44 44) u64 64),Z3708,Z5777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5857,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1387,(R (R (R Z7838 u44 44) u52 52) u108 108),Z1387,Z1387⟩,Z2556,Z3784⟩,⟨⟨(R u65 Z424 65),(R (R Z6999 u28 28) u52 52),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1802,Z2761,Z4862⟩,⟨⟨(R u7 Z719 7),(R Z7421 u52 52),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u36 Z2041 36),(R u121 Z2962 121),(R (R Z5027 u14 14) u78 78)⟩,⟨⟨(R (R Z1072 u69 69) u86 86),(R Z7688 u28 28),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,Z2334,Z3378,(R (R Z5308 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z6775 u44 44) u108 108),Z141,Z141⟩,Z1553,(R (R Z2611 u118 118) u122 122),Z3858⟩,⟨⟨(R Z488 u78 78),(R (R (R Z7133 u28 28) u44 44) u108 108),(R Z488 u78 78),(R Z488 u78 78)⟩,(R Z1893 u5 5),Z2830,Z4896⟩,⟨⟨Z758,(R (R Z7479 u44 44) u108 108),Z758,Z758⟩,Z2083,(R u57 Z3034 57),(R (R Z5050 u14 14) u78 78)⟩,⟨⟨(R u71 Z1169 71),(R Z7725 u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2404,Z3470,Z5498⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z6835 u44 44) u108 108),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u1 Z1663 1),Z2651,Z3880⟩,⟨⟨(R Z545 u67 67),(R (R Z7198 u44 44) u108 108),(R Z545 u67 67),(R Z545 u67 67)⟩,Z1931,Z2866,(R (R (R (R Z4935 u14 14) u22 22) u78 78) u86 86)⟩,⟨⟨(R u65 Z847 65),Z7531,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2145,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z5259 u22 22) u86 86)⟩,⟨⟨Z1235,(R Z7749 u28 28),Z1235,Z1235⟩,Z2444,Z3614,Z5741⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z6865 u44 44) u108 108),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1743,Z2703,(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R Z595 u108 108),Z7300,(R Z595 u108 108),(R Z595 u108 108)⟩,(R u7 Z1987 7),Z2923,(R (R Z5008 u14 14) u78 78)⟩,⟨⟨Z958,(R (R Z7601 u44 44) u108 108),Z958,Z958⟩,Z2226,Z3256,(R (R Z5279 u22 22) u86 86)⟩,⟨⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z7792 u44 44) u52 52) u108 108),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R (R Z2504 u110 110) u128 128),Z3716,Z5787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1391,(R (R Z7845 u44 44) u108 108),Z1391,Z1391⟩,(R Z2581 u52 52),Z3792⟩,⟨⟨(R u65 Z431 65),Z7021,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1814 u67 67) u100 100),(R (R Z2770 u118 118) u125 125),Z4867⟩,⟨⟨(R u7 Z725 7),(R Z7446 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2058,(R u62 (R u57 Z2970 57) 62),(R (R Z5035 u14 14) u78 78)⟩,⟨⟨(R u7 Z1135 7),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2345 u110 110) u125 125),Z3390,(R (R Z5312 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R Z6783 u28 28),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,(R u29 Z1566 29),(R Z2634 u52 52),Z3862⟩,⟨⟨(R Z515 u3 3),Z7146,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1903,Z2848,Z4902⟩,⟨⟨Z791,(R (R (R Z7484 u44 44) u52 52) u108 108),Z791,Z791⟩,(R u121 Z2112 121),(R u121 Z3048 121),(R (R Z5054 u14 14) u78 78)⟩,⟨⟨(R u71 Z1175 71),(R Z7732 u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2428,Z3515,Z5507⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6841 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1695 65),Z2657,Z3886⟩,⟨⟨Z551,(R Z7248 u28 28),Z551,Z551⟩,Z1945,Z2873,(R (R Z4958 u14 14) u78 78)⟩,⟨⟨(R u65 Z854 65),(R (R Z7557 u44 44) u108 108),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2160 u44 44),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z5263 u22 22) u86 86)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R (R Z7761 u28 28) u52 52),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2450,Z3619,Z5750⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R Z6878 u44 44) u108 108),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1756,(R (R Z2716 u84 84) u100 100),(R (R Z4777 u22 22) u86 86)⟩,⟨⟨Z599,(R (R Z7349 u44 44) u108 108),Z599,Z599⟩,(R u71 Z2007 71),(R (R Z2928 u118 118) u128 128),(R (R Z5012 u14 14) u78 78)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z7623 u44 44) u108 108),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2233,(R (R Z3260 u125 125) u128 128),(R (R Z5289 u22 22) u86 86)⟩,⟨⟨(R Z1364 u28 28),Z7802,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z2509 57),Z3754,Z5809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6497,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u90 Z1424 90),(R Z2586 u52 52),Z3823⟩,⟨⟨(R Z462 u14 14),Z7075,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u36 Z1819 36),(R u62 Z2783 62),Z4874⟩,⟨⟨(R u71 Z740 71),Z7454,(R u71 Z740 71),(R u71 Z740 71)⟩,Z2071,(R u57 Z3020 57),(R (R Z5039 u14 14) u78 78)⟩,⟨⟨(R u7 Z1146 7),Z7699,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2354 62),Z3424,Z5472⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z6796 u28 28),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R (R Z1601 u93 93) u96 96),Z2642,Z3868⟩,⟨⟨Z529,Z7157,Z529,Z529⟩,Z1914,Z2855,(R (R (R (R Z4927 u14 14) u22 22) u78 78) u86 86)⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z7512 u28 28),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,(R u121 Z2121 121),(R u121 Z3058 121),(R (R Z5212 u22 22) u86 86)⟩,⟨⟨(R u32 (R u20 Z1199 20) 32),(R Z7736 u28 28),(R u32 (R u20 Z1199 20) 32),(R u32 (R u20 Z1199 20) 32)⟩,Z2432,Z3572,Z5715⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6847 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1703 65),Z2661,(R (R Z4741 u14 14) u78 78)⟩,⟨⟨Z575,Z7266,Z575,Z575⟩,(R (R Z1971 u110 110) u118 118),Z2878,(R (R Z4964 u14 14) u78 78)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z7566 u52 52),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5267 u22 22) u86 86)⟩,⟨⟨(R u90 Z1316 90),(R Z7774 u52 52),(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2454,Z3656,Z5761⟩⟩,⟨⟨⟨(R u1 Z389 1),Z6893,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1760 u100 100),Z2720,(R (R Z4781 u22 22) u86 86)⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z7367,(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,(R u71 Z2016 71),(R u57 Z2945 57),(R (R Z5016 u14 14) u78 78)⟩,⟨⟨(R u20 Z973 20),(R (R Z7639 u44 44) u108 108),(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z2238 u108 108),Z3333,(R (R Z5299 u22 22) u86 86)⟩,⟨⟨Z1375,(R (R Z7812 u44 44) u108 108),Z1375,Z1375⟩,(R u121 Z2538 121),Z3760,Z5821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5850,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1381,(R Z7825 u52 52),Z1381,Z1381⟩,(R u121 Z2548 121),Z3778⟩,⟨⟨(R u65 Z418 65),Z6912,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1765,(R Z2744 u61 61),Z4810⟩,⟨⟨(R u7 Z713 7),(R Z7409 u52 52),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2023 71),(R u121 Z2956 121),(R (R Z5022 u14 14) u78 78)⟩,⟨⟨(R (R Z1046 u5 5) u22 22),(R (R Z7682 u44 44) u108 108),(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,Z2310,Z3372,(R (R Z5305 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6727 u44 44) u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R Z2607 u118 118) u122 122),Z3833⟩,⟨⟨(R u90 Z480 90),(R (R Z7103 u44 44) u108 108),(R u90 Z480 90),(R u90 Z480 90)⟩,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2827,Z4887⟩,⟨⟨(R u71 Z749 71),Z7471,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z2079 u100 100),(R u57 Z3031 57),(R (R Z5046 u14 14) u78 78)⟩,⟨⟨(R u71 Z1163 71),(R (R Z7714 u44 44) u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2401,Z3446,Z5493⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R Z6816 u52 52),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2647,Z3877⟩,⟨⟨(R Z541 u67 67),Z7179,(R Z541 u67 67),(R Z541 u67 67)⟩,(R Z1923 u69 69),Z2862,(R (R (R (R Z4932 u14 14) u22 22) u78 78) u86 86)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2131,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z5220 u22 22) u86 86)⟩,⟨⟨(R (R Z1231 u84 84) u86 86),(R Z7743 u28 28),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,Z2439,Z3589,Z5736⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6855,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u36 Z1724 36),Z2693,(R (R Z4747 u14 14) u78 78)⟩,⟨⟨Z589,(R (R Z7283 u44 44) u108 108),Z589,Z589⟩,Z1977,Z2910,(R (R Z5005 u14 14) u78 78)⟩,⟨⟨(R u20 Z919 20),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u20 Z919 20),(R u20 Z919 20)⟩,Z2189,(R (R Z3234 u61 61) u64 64),(R (R Z5274 u22 22) u86 86)⟩,⟨⟨(R u94 (R u90 Z1326 90) 94),(R (R Z7787 u44 44) u108 108),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,Z2489,Z3710,Z5781⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5858,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1388,(R (R Z7839 u44 44) u108 108),Z1388,Z1388⟩,Z2560,Z3786⟩,⟨⟨(R u65 Z427 65),(R (R Z7005 u44 44) u108 108),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1805,(R (R Z2766 u118 118) u125 125),Z4863⟩,⟨⟨(R u7 Z720 7),(R (R Z7430 u44 44) u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u36 Z2042 36),(R u121 Z2963 121),(R (R Z5029 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R Z7689 u28 28),(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,Z2336,Z3382,(R (R Z5309 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z6779,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,(R u32 (R u29 Z1554 29) 32),(R (R Z2612 u118 118) u122 122),Z3859⟩,⟨⟨Z493,(R (R Z7135 u28 28) u52 52),Z493,Z493⟩,Z1898,Z2836,Z4898⟩,⟨⟨(R u32 Z775 32),Z7480,(R u32 Z775 32),(R u32 Z775 32)⟩,(R u57 Z2086 57),(R u121 Z3045 121),(R (R Z5051 u14 14) u78 78)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7727 u44 44) u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2407,Z3471,Z5500⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6837 u52 52),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1689 65),Z2652,Z3881⟩,⟨⟨Z546,(R (R Z7211 u44 44) u108 108),Z546,Z546⟩,Z1937,Z2868,(R (R (R (R Z4936 u14 14) u22 22) u78 78) u86 86)⟩,⟨⟨(R u65 Z849 65),(R (R Z7535 u44 44) u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2154,Z3106,(R (R Z5260 u22 22) u86 86)⟩,⟨⟨(R u57 (R u29 Z1248 29) 57),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,Z2446,Z3615,Z5744⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z6867 u52 52),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1744,(R Z2713 u100 100),(R (R Z4769 u22 22) u86 86)⟩,⟨⟨(R Z596 u108 108),Z7302,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u7 Z1995 7),(R (R Z2925 u118 118) u128 128),(R (R Z5009 u14 14) u78 78)⟩,⟨⟨Z961,(R Z7603 u52 52),Z961,Z961⟩,Z2228,Z3257,(R (R Z5282 u22 22) u86 86)⟩,⟨⟨Z1341,(R (R Z7793 u44 44) u108 108),Z1341,Z1341⟩,(R (R Z2505 u108 108) u128 128),Z3733,Z5788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1392,(R (R (R Z7849 u44 44) u52 52) u108 108),Z1392,Z1392⟩,(R Z2582 u52 52),Z3803⟩,⟨⟨Z436,(R (R Z7027 u44 44) u108 108),Z436,Z436⟩,(R (R Z1815 u67 67) u100 100),(R u62 Z2774 62),Z4868⟩,⟨⟨(R u71 Z733 71),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2059,(R u62 (R u57 Z2971 57) 62),(R (R Z5036 u14 14) u78 78)⟩,⟨⟨(R u7 Z1139 7),(R (R Z7695 u28 28) u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2346 u110 110) u125 125),Z3413,Z5459⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z6788,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,Z1597,(R Z2635 u52 52),Z3863⟩,⟨⟨(R Z518 u3 3),Z7147,(R Z518 u3 3),(R Z518 u3 3)⟩,Z1905,Z2852,Z4903⟩,⟨⟨Z802,(R Z7491 u28 28),Z802,Z802⟩,(R u121 Z2115 121),(R u121 Z3055 121),(R (R Z5055 u14 14) u78 78)⟩,⟨⟨Z1177,(R Z7733 u28 28),Z1177,Z1177⟩,Z2429,Z3519,Z5508⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6843 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u65 Z1698 65),Z2658,(R (R (R (R Z4734 u14 14) u22 22) u78 78) u86 86)⟩,⟨⟨Z557,(R (R (R Z7253 u28 28) u44 44) u108 108),Z557,Z557⟩,Z1951,Z2874,(R (R Z4959 u14 14) u78 78)⟩,⟨⟨(R u65 Z856 65),(R (R Z7561 u44 44) u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2161,(R (R Z3121 u108 108) u122 122),(R (R Z5264 u22 22) u86 86)⟩,⟨⟨(R u121 Z1276 121),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2451,Z3620,Z5753⟩⟩,⟨⟨⟨(R u71 Z369 71),(R (R (R Z6879 u44 44) u52 52) u108 108),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1757,(R (R Z2717 u84 84) u100 100),(R (R Z4778 u22 22) u86 86)⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z7353 u28 28),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u71 Z2010 71),(R (R Z2930 u118 118) u128 128),(R (R Z5013 u14 14) u78 78)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R (R Z7628 u44 44) u52 52) u108 108),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2234,(R (R Z3261 u125 125) u128 128),(R (R Z5290 u22 22) u86 86)⟩,⟨⟨Z1372,(R (R Z7804 u44 44) u108 108),Z1372,Z1372⟩,(R u57 Z2512 57),Z3756,Z5810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6513,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1430,Z2589,Z3825⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z7077,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,(R u36 Z1822 36),(R u62 Z2786 62),Z4875⟩,⟨⟨(R u71 Z742 71),Z7456,(R u71 Z742 71),(R u71 Z742 71)⟩,Z2072,(R u57 Z3021 57),(R (R Z5040 u14 14) u78 78)⟩,⟨⟨(R u7 Z1148 7),(R (R Z7701 u44 44) u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2356 62),Z3425,Z5476⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R (R Z6802 u44 44) u108 108),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R (R Z1602 u93 93) u96 96),Z2643,Z3873⟩,⟨⟨Z531,Z7158,Z531,Z531⟩,(R Z1919 u69 69),Z2856,(R (R (R (R Z4928 u14 14) u22 22) u78 78) u86 86)⟩,⟨⟨(R Z809 u96 96),(R (R Z7518 u44 44) u108 108),(R Z809 u96 96),(R Z809 u96 96)⟩,(R u121 Z2123 121),(R u121 Z3059 121),(R (R Z5214 u22 22) u86 86)⟩,⟨⟨(R u32 (R u20 Z1200 20) 32),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u32 (R u20 Z1200 20) 32),(R u32 (R u20 Z1200 20) 32)⟩,Z2433,Z3574,Z5717⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6850,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1704 65),Z2662,(R (R Z4742 u14 14) u78 78)⟩,⟨⟨Z578,Z7267,Z578,Z578⟩,(R Z1973 u118 118),Z2888,(R (R Z4965 u14 14) u78 78)⟩,⟨⟨(R u90 Z899 90),(R Z7578 u28 28),(R u90 Z899 90),(R u90 Z899 90)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3211,(R (R Z5268 u22 22) u86 86)⟩,⟨⟨(R u90 Z1317 90),(R (R Z7778 u44 44) u108 108),(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2463,Z3670,Z5766⟩⟩,⟨⟨⟨(R u1 Z392 1),Z6895,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1761 u100 100),Z2726,(R (R Z4782 u22 22) u86 86)⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z7393 u44 44) u52 52) u108 108),(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,(R u71 Z2018 71),(R u57 Z2946 57),(R (R Z5017 u14 14) u78 78)⟩,⟨⟨(R u20 Z976 20),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z2239 u108 108),Z3335,(R (R Z5300 u22 22) u86 86)⟩,⟨⟨Z1376,(R (R (R Z7813 u44 44) u52 52) u108 108),Z1376,Z1376⟩,(R u121 Z2541 121),Z3762,Z5830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22944 ok22944)
