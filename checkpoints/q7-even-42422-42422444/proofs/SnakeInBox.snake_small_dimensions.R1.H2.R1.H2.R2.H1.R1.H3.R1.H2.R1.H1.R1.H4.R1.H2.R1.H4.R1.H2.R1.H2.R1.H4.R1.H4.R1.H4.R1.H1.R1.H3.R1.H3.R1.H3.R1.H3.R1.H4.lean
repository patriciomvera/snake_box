import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s39420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 8781541974282720559126) (lf 57349)) (node (lf 7046750245) (lf 8456306716) (lf 8191327255104513048646) (lf 7046750245)) (node (lf 16174932173) (lf 126452293746746) (lf 16174932173) (lf 16174932173)) (node (lf 62129856897071) (lf 7231952413996934955016) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 221195) (lf 119856096297012) (lf 891803990382395424) (lf 221195)) (node (lf 7583703085) (lf 1117004865827602476) (lf 7583703085) (lf 7583703085)) (node (lf 135804653068487) (lf 963886876946251860) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121032761) (lf 7305604284502109274124) (lf 8121032761) (lf 8121032761))) (node (node (lf 10403111059) (lf 1035940071326973963) (lf 8560199067492894195748) (lf 10403111059)) (node (lf 11732412989545260630046) (lf 1026937269984591924) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025162911) (lf 1080987064327864416) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375389) (lf 8191327223218675843084) (lf 3375389) (lf 3375389))) (node (node (lf 2214846491) (lf 1053968765970890854) (lf 8191327239711350259754) (lf 2214846491)) (node (lf 57729259987013) (lf 8486457137089800208438) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 6051225685288554807304) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244363) (lf 7969822183543728963604) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597573) (lf 100059182235659) (lf 8191093043734633545754) (lf 1597573)) (node (lf 7046897673) (lf 1008926169741606940) (lf 7046897673) (lf 7046897673)) (node (lf 5704933395) (lf 1026938369496236104) (lf 5704933395) (lf 5704933395)) (node (lf 1080995317913796814) (lf 8191237149027105013768) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 79174300680324) (lf 918834388870463542) (lf 999907975236206624) (lf 79174300680324)) (node (lf 1387137825643986964) (lf 1080987063388209196) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882121) (lf 1080980467258097748) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884494345342271550) (lf 6789140486433576091660) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10256777031044682629126) (lf 116557561708628) (lf 7969786164642314584102) (lf 10256777031044682629126)) (node (lf 13356277955) (lf 1117012562409111604) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 5460866824533992112136) (lf 7181475939) (lf 7181475939)) (node (lf 3522857) (lf 6789095454835348815892) (lf 3522857) (lf 3522857))) (node (node (lf 53328528777233) (lf 131950724497520) (lf 8191246178216592326704) (lf 53328528777233)) (node (lf 50032947060803) (lf 981884782781349942) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076870067985174806694) (lf 828737101985218568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408215) (lf 8781695095570539806740) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483134469) (lf 8455946251) (lf 8560081968405024210970) (lf 2483134469)) (node (lf 26941055131661) (lf 1117021358502264860) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522515988) (lf 1117018059967332424) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 974899) (lf 8781695088973470040072) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 117653516009483) (lf 7305676355290286866468) (lf 1302667)) (node (lf 105015777091735) (lf 954863182198259764) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272277) (lf 9150639020528540401750) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 8781397853597086302220) (lf 3178761) (lf 3178761))) (node (node (lf 14563860617) (lf 1008926169741606923) (lf 7969876236634862157862) (lf 14563860617)) (node (lf 97926090784102505085681668) (lf 126452293746740) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 5534689829625983565832) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 1071938082556870676) (lf 3473717) (lf 3473717))) (node (node (lf 12013854883) (lf 8456077340) (lf 7453376419664914595896) (lf 12013854883)) (node (lf 8634058124478226456714) (lf 116553870278714) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7584161865) (lf 7453223270889304653832) (lf 7584161865) (lf 7584161865)) (node (lf 3342687) (lf 6493992586751244533782) (lf 3342687) (lf 3342687)))) (node (node (node (lf 73735) (lf 126452897726508) (lf 8781541976481743814682) (lf 73735)) (node (lf 7449468967) (lf 1026920777309929516) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 8412724216084984234060) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 8781316788803793485836) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 116553870278663) (lf 8191183121224739258404) (lf 3288604689)) (node (lf 1515577) (lf 116553870278708) (lf 1515577) (lf 1515577)) (node (lf 122060489179290) (lf 1053962168028708954) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326223) (lf 7969822179145682452492) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 1080987063388209163) (lf 6789194546121779052586) (lf 85231410240267290920763402)) (node (lf 47834058006599) (lf 954863182198407222) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 5682272789415183171592) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 8560036929110215540756) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 1116992771199516700) (lf 8191237178713918963774) (lf 1368103)) (node (lf 6375989323) (lf 1026938369496236090) (lf 6375989323) (lf 6375989323)) (node (lf 1630363545428901930) (lf 6494019600652427411464) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457387) (lf 7231916392896497319958) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548869) (lf 3187075) (lf 765696601867157530) (lf 548869)) (node (lf 3825524745) (lf 981901273039798300) (lf 8781695123058330501190) (lf 3825524745)) (node (lf 16174915729) (lf 136347898544186) (lf 16174915729) (lf 16174915729)) (node (lf 69826438324303) (lf 8191183105831576469512) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 125353654517812) (lf 882802288551657504) (lf 1269899)) (node (lf 131953275027600) (lf 1080980466318344236) (lf 131953275027600) (lf 131953275027600)) (node (lf 9076798002144061571270) (lf 8486511196778003169364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 8781343810401557757964) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161240211) (lf 963886874261880843) (lf 8560289139485441769508) (lf 14161240211)) (node (lf 105015575691422) (lf 981902372551442484) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926708973726) (lf 1035953267077333092) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3522845) (lf 5682272796012252938260) (lf 3522845) (lf 3522845))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 7305739412282139934768) (lf 2080595991)) (node (lf 57729259986953) (lf 8043744286519220420662) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526599) (lf 6789095448238279049224) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391821) (lf 7305793440084505690132) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204363) (lf 112159514787868) (lf 6789149501329412243482) (lf 1204363)) (node (lf 1400875) (lf 1026943867054456860) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 1117010363385823304) (lf 14698586323) (lf 14698586323)) (node (lf 1080995317645164718) (lf 7969885227341442498568) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253969) (lf 981884783653765174) (lf 6272640672762163413028) (lf 253969)) (node (lf 34638441930775) (lf 1117018059967332396) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769417) (lf 9150566962934502342742) (lf 66526963769417) (lf 66526963769417)) (node (lf 991345) (lf 7453223273088327909388) (lf 991345) (lf 991345))) (node (node (lf 14429642899) (lf 1008923970718318603) (lf 7010591501604692099110) (lf 14429642899)) (node (lf 13624729795) (lf 1053965465221333044) (lf 13624729795) (lf 13624729795)) (node (lf 6913024035) (lf 6051162634893771505672) (lf 6913024035) (lf 6913024035)) (node (lf 3309867) (lf 7969687075554907602964) (lf 3309867) (lf 3309867))) (node (node (lf 10625756950164884652048) (lf 3490021404) (lf 8560262124484747264048) (lf 10625756950164884652048)) (node (lf 99740291179273090748661770) (lf 9150593966940080570422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273498697) (lf 909801896485847048) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178841) (lf 7010456384819777716246) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9463472261) (lf 9328607276) (lf 7305739400187512029210) (lf 9463472261)) (node (lf 1351106279510458380) (lf 136347898544156) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311307530389) (lf 126452293746760) (lf 119311307530389) (lf 119311307530389)) (node (lf 1666396739890462770) (lf 6051198665889813790732) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433735) (lf 125353654517818) (lf 6789194542823244169252) (lf 1433735)) (node (lf 105015642841255) (lf 1026920777309929524) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 1117010363788755030) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 7453250294686092181516) (lf 3326217) (lf 3326217))) (node (node (lf 14564139157) (lf 1080983766665396314) (lf 7453376409769309945894) (lf 14564139157)) (node (lf 125908377247941) (lf 1117024657037197364) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134550210374361710628) (lf 6124985639985762959368) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408183) (lf 6789140490831622602772) (lf 3408183) (lf 3408183))) (node (node (lf 8338730055520019054755) (lf 128649974415388) (lf 8781541992974418231352) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 131948912115770) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 8781388844198808289288) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391845) (lf 7969732112650693017622) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 128652189450284) (lf 8781623041275036631066) (lf 1122439)) (node (lf 12819243183) (lf 100064014286892) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 1026932873683042380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 6272568601973985820684) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456905) (lf 125353386082376) (lf 7969849213937586257956) (lf 11879456905)) (node (lf 8120639541) (lf 126450682888244) (lf 8120639541) (lf 8120639541)) (node (lf 53332690034775) (lf 8486529217773582450784) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 7231979437793722482700) (lf 3162391) (lf 3162391))) (node (node (lf 86871821664394) (lf 1117015862219309152) (lf 7010591503803715354666) (lf 86871821664394)) (node (lf 98530627489893313900199942) (lf 1026920777310076982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808365639) (lf 6272568599774962565128) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211591) (lf 7231889370199221420052) (lf 3211591) (lf 3211591))) (node (node (lf 88859811120685952352403462) (lf 117653516009500) (lf 8560262132181328658494) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 1117012562409111610) (lf 7449862223) (lf 7449862223)) (node (lf 131407411962027) (lf 7969759126551875895304) (lf 131407411962027) (lf 131407411962027)) (node (lf 3285391) (lf 8560081966206000955414) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 891797393312579610) (lf 548875)) (node (lf 3288637449) (lf 116556688949276) (lf 8560289168072744091736) (lf 3288637449)) (node (lf 131955221430416) (lf 1008922871206674504) (lf 131955221430416) (lf 131955221430416)) (node (lf 110621361574202983892762670) (lf 7305766411889671651336) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 24740957921293) (lf 131950724382772) (lf 891813885987192864) (lf 24740957921293)) (node (lf 3959873587) (lf 1026938369496236076) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 1008922873220038740) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905708339384) (lf 828739301008474124) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 29139004465157) (lf 1008922874092453972) (lf 7010528451209908797478) (lf 29139004465157)) (node (lf 1515697) (lf 1053959967663112244) (lf 1515697) (lf 1515697)) (node (lf 1843297) (lf 9150639029324633423974) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 7231799298206673846292) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 1117021358502264843) (lf 8781478938181588418608) (lf 6375596055)) (node (lf 57730333745161) (lf 8855401025763917086774) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805726941351) (lf 7453178234893030866952) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539277) (lf 7969885233938512265236) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1597587) (lf 123151744991243) (lf 8560036932408750424090) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 123153758814236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134467) (lf 119855223881800) (lf 14430134467) (lf 14430134467)) (node (lf 7584210993) (lf 7969903241739952013320) (lf 7584210993) (lf 7584210993))) (node (node (lf 647199) (lf 1116992772206690358) (lf 7231871364596804927524) (lf 647199)) (node (lf 65424633159703) (lf 126452293746732) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900407449987481672) (lf 9150593984532266614870) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3187075) (lf 6494001588452941152268) (lf 3187075) (lf 3187075))) (node (node (lf 100615985488019) (lf 1053959969877868630) (lf 7969822193439333613606) (lf 100615985488019)) (node (lf 15235375299) (lf 1035953265466703924) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 6789032397843495747592) (lf 15772459235) (lf 15772459235)) (node (lf 3440941) (lf 747678904554356756) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 116553870049308) (lf 8560145035292481929272) (lf 2617548835)) (node (lf 129206509478091) (lf 1026920779055136822) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500755017) (lf 1071931485487104008) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391835) (lf 747680004065984534) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 116557292929068) (lf 8560117997202043240474) (lf 10000375941)) (node (lf 3288719403) (lf 123151745187884) (lf 3288719403) (lf 3288719403)) (node (lf 118761551708308) (lf 131949851967560) (lf 118761551708308) (lf 118761551708308)) (node (lf 1859795) (lf 6789068428839538032652) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 131950724382778) (lf 7453277329477995986980) (lf 1695919)) (node (lf 135802505322663) (lf 1116992771199516724) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224209946) (lf 9150593986731289870426) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260685) (lf 6789194529629104635916) (lf 3260685) (lf 3260685))) (node (node (lf 118759605059732) (lf 119856096591962) (lf 8781541983078813581350) (lf 118759605059732)) (node (lf 1026937276964839618) (lf 918834384642457654) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108474425509) (lf 7010429355525432049672) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440955) (lf 8781388850795878055956) (lf 3440955) (lf 3440955))) (node (node (lf 6778429477) (lf 918834384642424860) (lf 8191327247407931654200) (lf 6778429477)) (node (lf 182524098150412) (lf 1117004865827602490) (lf 182524098150412) (lf 182524098150412)) (node (lf 131957033582820) (lf 7010510420318724866056) (lf 131957033582820) (lf 131957033582820)) (node (lf 3539301) (lf 7231871356900223533078) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122313) (lf 136348770959404) (lf 828752495148040224) (lf 1122313)) (node (lf 16040452267) (lf 116553870278700) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881991) (lf 1053954471447314508) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 8559964867118130970636) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 136348502523976) (lf 8560172045895129923620) (lf 1543675923)) (node (lf 2039993) (lf 8456306740) (lf 2039993) (lf 2039993)) (node (lf 105784551419033653416149022) (lf 1026943868799320160) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293463) (lf 8560172032700990390284) (lf 3293463) (lf 3293463))) (node (node (lf 981871590588432522) (lf 1035953267681312868) (lf 8781478934883053535274) (lf 981871590588432522)) (node (lf 127008023044291) (lf 100064014434358) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 7231799291609604079624) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342663) (lf 7305703368091958116372) (lf 3342663) (lf 3342663))) (node (node (lf 819750800901554310) (lf 136347495383068) (lf 8560199085085080240196) (lf 819750800901554310)) (node (lf 1958095) (lf 1053965465221333050) (lf 1958095) (lf 1958095)) (node (lf 130857656139946) (lf 7010555456314998652936) (lf 130857656139946) (lf 130857656139946)) (node (lf 3359091) (lf 8560117995003019984918) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 117656804573195) (lf 6493992588950267789338) (lf 1106053)) (node (lf 7046733833) (lf 1035945568885194780) (lf 7046733833) (lf 7046733833)) (node (lf 1728595) (lf 1117009263874179144) (lf 1728595) (lf 1728595)) (node (lf 132507192058063) (lf 8560145008904202862600) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 80999653353768227677749252) (lf 9060728884) (lf 1071957873766367264) (lf 80999653353768227677749252)) (node (lf 31339638464533) (lf 1117012562409111596) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603593) (lf 1035944470984310868) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523735135) (lf 972854491231813644) (lf 8523735135) (lf 8523735135))) (node (node (lf 14295408773) (lf 1117009264881107028) (lf 6789194543922755797030) (lf 14295408773)) (node (lf 5033730115) (lf 1008926169741606964) (lf 5033730115) (lf 5033730115)) (node (lf 15101321433) (lf 9150666053121420951658) (lf 15101321433) (lf 15101321433)) (node (lf 3260711) (lf 693635708623208468) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 1117024657037197323) (lf 7969876242132420296752) (lf 14966579355)) (node (lf 12101532535098123534344) (lf 8412697182392592056374) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9076870068535266394278) (lf 738665108095631368) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473749) (lf 8560199058696801173524) (lf 3473749) (lf 3473749)))) (node (node (node (lf 872488965) (lf 128649974218759) (lf 7010528444612839030810) (lf 872488965)) (node (lf 1053937981793255562) (lf 1080990361923141660) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8043744303020015894674) (lf 1117015860944044104) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175145137) (lf 8191327221019652587528) (lf 16175145137) (lf 16175145137))) (node (node (lf 1187975) (lf 4832313355) (lf 8560036937906308562980) (lf 1187975)) (node (lf 93696104730988573316399126) (lf 131949851967532) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930391) (lf 1026938371241181270) (lf 136904298930391) (lf 136904298930391)) (node (lf 3252619) (lf 7453232280287582666764) (lf 3252619) (lf 3252619))) (node (node (lf 10134659209) (lf 117656804900950) (lf 8191210143922015158310) (lf 10134659209)) (node (lf 46734412161093) (lf 125352782102580) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 7969624018563054534664) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 882786895388737556) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 125351036813340) (lf 7969876246530466807864) (lf 11476967587)) (node (lf 129207314800843) (lf 9150639002936354357302) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500738633) (lf 6789140484234552836104) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539291) (lf 999881586956828694) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221666949) (lf 119856096297004) (lf 8560145018799807512602) (lf 13221666949)) (node (lf 3154468903) (lf 8456142892) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 9150548943038434689100) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 7453151215494289850380) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 8456192011) (lf 7010591500505180471332) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 131948912001076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 1026940570264436826) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 8191147079233580695564) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1035951068658057312) (lf 8191327237512327004198) (lf 1269787)) (node (lf 8412670172895966150788) (lf 1053942375476838454) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127558718603428) (lf 7969660047360073564168) (lf 127558718603428) (lf 127558718603428)) (node (lf 3162431) (lf 7231871355800711905300) (lf 3162431) (lf 3162431))) (node (node (lf 125355399856260) (lf 1026920777309929500) (lf 8781650079365475319864) (lf 125355399856260)) (node (lf 13758931085) (lf 1080980466318344250) (lf 13758931085) (lf 13758931085)) (node (lf 1925227) (lf 7969741112153366380552) (lf 1925227) (lf 1925227)) (node (lf 3457383) (lf 8781397859094644441110) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9731907717) (lf 4832264203) (lf 1044925280483049504) (lf 9731907717)) (node (lf 8781505959783715651750) (lf 126450682888236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 8265105231896812109908) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 6493947545257412608012) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 954875280248963148) (lf 8191246171619522560036) (lf 10134659219)) (node (lf 1414162721943142426) (lf 112158642372660) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195735) (lf 8855491120846208843872) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244315) (lf 8781541968785162420236) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 1117018059967332363) (lf 7453376411968333201450) (lf 18143888187405)) (node (lf 1035945575395639430) (lf 7896161326730020814902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608643271) (lf 8191029983444245594120) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457353) (lf 7010591491709087449108) (lf 3457353) (lf 3457353))) (node (node (lf 8486322024707295297670) (lf 123151745351708) (lf 8781695121958818873412) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 1035953265466703930) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 7969786148149640167432) (lf 1957999) (lf 1957999)) (node (lf 3539315) (lf 8781505945485701529622) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 8560262110191096102934) (lf 90117)) (node (lf 3825606695) (lf 1117004865827602460) (lf 8560262136579375169606) (lf 3825606695)) (node (lf 16175079631) (lf 1117021358502264890) (lf 16175079631) (lf 16175079631)) (node (lf 69826438324327) (lf 7305739390291907379208) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 352267) (lf 123154362794036) (lf 972868784883023904) (lf 352267)) (node (lf 11216124826914795126800) (lf 112158642372652) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976533143) (lf 9150566961834990714964) (lf 122609976533143) (lf 122609976533143)) (node (lf 8120901689) (lf 7969687071156861091852) (lf 8120901689) (lf 8120901689))) (node (node (lf 12013723795) (lf 1117004865827602443) (lf 8191327236412815376420) (lf 12013723795)) (node (lf 96114251522628260181950494) (lf 1035944469373550644) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245099679) (lf 1117015861346893920) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440925) (lf 8560262104693537964044) (lf 3440925) (lf 3440925))) (node (node (lf 2214846487) (lf 1080990361923141643) (lf 8560262121186212380714) (lf 2214846487)) (node (lf 40136939708425) (lf 8855392018564662329398) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288199) (lf 6125012661583527231496) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260747) (lf 8191183112428646236180) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204359) (lf 100064886702108) (lf 8560027925209495666714) (lf 1204359)) (node (lf 10920940896786848202788) (lf 1053962166686400540) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 6107619411) (lf 1035945568885194824) (lf 6107619411) (lf 6107619411)) (node (lf 1080995317913796782) (lf 8560172030501967134728) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 918813498284261508) (lf 954863185889493046) (lf 1044943972181000224) (lf 918813498284261508)) (node (lf 1387139475112755220) (lf 1117015860944044076) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 53332287332425) (lf 1117009264277127252) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040505) (lf 7010501415318493364236) (lf 1040505) (lf 1040505))) (node (node (lf 10256777044239291965446) (lf 981902375571374166) (lf 8191147093527231856678) (lf 10256777044239291965446)) (node (lf 13624713411) (lf 119855223881780) (lf 13624713411) (lf 13624713411)) (node (lf 6778806307) (lf 5534653800828964536328) (lf 6778806307) (lf 6778806307)) (node (lf 3162411) (lf 7010456383720266088468) (lf 3162411) (lf 3162411))) (node (node (lf 1297054836638056464) (lf 136348502573176) (lf 8560181059691454447664) (lf 1297054836638056464)) (node (lf 58829040083011) (lf 8412724203990356328502) (lf 58829040083011) (lf 58829040083011)) (node (lf 1908841) (lf 855758700152094728) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 693636808134836246) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 9329164316) (lf 8781442897289941483546) (lf 4630618117)) (node (lf 24741897609229) (lf 128651317035036) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531270608053633044) (lf 125352782102600) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 811091) (lf 5534689831825006821388) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 117657073008698) (lf 7453250307880231714852) (lf 1433739)) (node (lf 101717107859607) (lf 963870381587218484) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 1053959969005453398) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 6789167508031340363788) (lf 3211529) (lf 3211529))) (node (node (lf 14564139159) (lf 1008926172627337306) (lf 8191237165519779430438) (lf 14564139159)) (node (lf 117111747289283) (lf 1080992560946430004) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 5682263782215928414216) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 6125057704176870785044) (lf 3506485) (lf 3506485))) (node (node (lf 15235080355) (lf 4832264220) (lf 7969885253729721565240) (lf 15235080355)) (node (lf 8634058123378647646346) (lf 117653516124218) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121032777) (lf 7969732104954111623176) (lf 8121032777) (lf 8121032777)) (node (lf 3514795) (lf 6789140491931134230550) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 126450682658827) (lf 8781559990880253329434) (lf 188423)) (node (lf 7449600047) (lf 1035927976698888236) (lf 7449600047) (lf 7449600047)) (node (lf 65427317907527) (lf 9150593979034708475980) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523800679) (lf 5682272791614206427148) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 117656804573256) (lf 8560118002699601379364) (lf 9731940489)) (node (lf 3825655861) (lf 117653516124212) (lf 3825655861) (lf 3825655861)) (node (lf 120410617757850) (lf 9150666044325327929434) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178773) (lf 8191183108030599725068) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 1117015860944044039) (lf 7305703380186586021930) (lf 85232590831888008332066826)) (node (lf 56630151028807) (lf 963870381587365942) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029942616135) (lf 675614713043927048) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195205) (lf 8781397857995132813332) (lf 3195205) (lf 3195205))) (node (node (lf 3691372583) (lf 100064014286876) (lf 7969885257028256448574) (lf 3691372583)) (node (lf 7449731147) (lf 1117010363385823290) (lf 7449731147) (lf 7449731147)) (node (lf 1630361895557480490) (lf 6789167505832317108232) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506539) (lf 7305703369191469744150) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 828746997589868570) (lf 155655)) (node (lf 7046897703) (lf 1008922871206674460) (lf 8560262138778398425162) (lf 7046897703)) (node (lf 16175079569) (lf 1117004865827602504) (lf 16175079569) (lf 16175079569)) (node (lf 110620845065368920025317422) (lf 8560117987306438590472) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1400971) (lf 126452897726516) (lf 891809487940616224) (lf 1400971)) (node (lf 1466419) (lf 1117009263874179116) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 8634085149367948017748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775325369) (lf 738667307118886924) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7748434236364146507923) (lf 963886877818667092) (lf 8781695104366632828964) (lf 7748434236364146507923)) (node (lf 1564857) (lf 1008923970718318644) (lf 1564857) (lf 1564857)) (node (lf 1008928926708908190) (lf 9150666049822886068324) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178785) (lf 675621310113693716) (lf 3178785) (lf 3178785))) (node (node (lf 4228112411) (lf 126452897923174) (lf 7453313364872084783152) (lf 4228112411)) (node (lf 57730333745221) (lf 8265105215404137693238) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526567) (lf 7010456377123196321800) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440973) (lf 8191237155624174780436) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335435) (lf 116557561364508) (lf 7305658335394219212826) (lf 1335435)) (node (lf 32438747504683) (lf 1035951066443415580) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916739) (lf 117656200593480) (lf 14295916739) (lf 14295916739)) (node (lf 1076488969238724782) (lf 8191246156226359771144) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385041) (lf 1008906381149601846) (lf 6494001601647080685604) (lf 385041)) (node (lf 31339772698647) (lf 125352782102572) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438565960) (lf 981902374967394390) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 991329) (lf 7969732107153134878732) (lf 991329) (lf 991329))) (node (node (lf 12282224791) (lf 1008923973604081750) (lf 7231952430489609371686) (lf 12282224791)) (node (lf 14161600707) (lf 1080987063388209204) (lf 14161600707) (lf 14161600707)) (node (lf 7181459491) (lf 6124949611188743929864) (lf 7181459491) (lf 7181459491)) (node (lf 3326251) (lf 8191048004439824875540) (lf 3326251) (lf 3326251))) (node (node (lf 1297089471455674384) (lf 100059182366748) (lf 8560289146082511536176) (lf 1297089471455674384)) (node (lf 99740291233317385855918090) (lf 1008906380545622070) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7047274597) (lf 972852292208558088) (lf 7047274597) (lf 7047274597)) (node (lf 3227993) (lf 7305604289999667413014) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10000343173) (lf 4832198663) (lf 7453313352777456877594) (lf 10000343173)) (node (lf 1351104630041640972) (lf 100059182432300) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 117112149942421) (lf 1117021358502264904) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 126450682773515) (lf 7010555471708161441828) (lf 1695879)) (node (lf 105015642841239) (lf 1035927976698888244) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 8412724223781565628506) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 7969759128750899150860) (lf 3178765) (lf 3178765))) (node (node (lf 14564139145) (lf 1117012563684425818) (lf 7969885243834116915238) (lf 14564139145)) (node (lf 117111747289221) (lf 131949851967540) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603336999258325028) (lf 6272559592575707807752) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424567) (lf 7231862348601457147924) (lf 3424567) (lf 3424567))) (node (node (lf 1351717) (lf 136347495333916) (lf 7969903268128231079992) (lf 1351717)) (node (lf 182524098199620) (lf 136347495497786) (lf 182524098199620) (lf 182524098199620)) (node (lf 136905372803301) (lf 6272640657369000624136) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424613) (lf 8560027923010472411158) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 131950724382764) (lf 747687700647411744) (lf 1237127)) (node (lf 16040468655) (lf 123151745237036) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 9150621000632472748108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 6493929530858903093260) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187977) (lf 126452897726536) (lf 7305793448880598712356) (lf 1187977)) (node (lf 1515703) (lf 128649974579252) (lf 1515703) (lf 1515703)) (node (lf 69825498701915) (lf 8634103170363527299168) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 8191210129628363997196) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 123154363039840) (lf 7305739408983605051434) (lf 981871590588432522)) (node (lf 98531217785703672605851654) (lf 1035927976699035702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391780423) (lf 6493929528659879837704) (lf 65428391780423) (lf 65428391780423)) (node (lf 3227975) (lf 7305676346494193844244) (lf 3227975) (lf 3227975))) (node (node (lf 127005338427555) (lf 119852807700508) (lf 8781650082664010203198) (lf 127005338427555)) (node (lf 1695947) (lf 119855223881786) (lf 1695947) (lf 1695947)) (node (lf 131407411765419) (lf 8191120055436793167880) (lf 131407411765419) (lf 131407411765419)) (node (lf 3309935) (lf 7231952421693516349462) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 3408255) (lf 972862187813208090) (lf 286739)) (node (lf 7046832165) (lf 981902372551442460) (lf 8781695136252470034526) (lf 7046832165)) (node (lf 1080987069697327248) (lf 1026937269984591944) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 132507192090855) (lf 7453340364479616499720) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 24740957888517) (lf 136348502523956) (lf 972878680487821344) (lf 24740957888517)) (node (lf 12282388643) (lf 1035945568885194796) (lf 12282388643) (lf 12282388643)) (node (lf 9076798001593970114710) (lf 9150611997831264501844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708208312) (lf 855760899175350284) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 46732801187861) (lf 1026937272333533268) (lf 7453250308979743342630) (lf 46732801187861)) (node (lf 12752191664) (lf 1080981565829988404) (lf 12752191664) (lf 12752191664)) (node (lf 53332690018337) (lf 9150666050922397696102) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293473) (lf 7305586274501646270484) (lf 3293473) (lf 3293473))) (node (node (lf 6375858207) (lf 1117021359777448042) (lf 7969849220534656024624) (lf 6375858207)) (node (lf 12101532535098123534404) (lf 9150548930943806783542) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131407143297191) (lf 7969687068957837836296) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 8191246162823429537812) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597603) (lf 123154631229468) (lf 8781397861293667696666) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 1117018059967332380) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134419) (lf 1026943867054456904) (lf 14430134419) (lf 14430134419)) (node (lf 16175194345) (lf 8191264170624869285896) (lf 16175194345) (lf 16175194345))) (node (node (lf 647215) (lf 1116992772475125814) (lf 7305658340891777351716) (lf 647215)) (node (lf 93696104730989123407855654) (lf 1117021358502264876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509781) (lf 1008923972731666518) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195139) (lf 6789149493632830849036) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 1080981567373705302) (lf 8191183122324250886182) (lf 118209782145171)) (node (lf 8338874188302428700867) (lf 1053967664244621364) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 7231754255613330292744) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 765693303332274196) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 117653515894812) (lf 8781505964177399201848) (lf 2885984291)) (node (lf 120410282221763) (lf 8855473083357955145782) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121032807) (lf 6125057697579801018376) (lf 8121032807) (lf 8121032807)) (node (lf 3440987) (lf 792716001010778134) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 116557561364524) (lf 8781478926086960513050) (lf 11074117765)) (node (lf 3288719399) (lf 126450682724396) (lf 3288719399) (lf 3288719399)) (node (lf 972894631594852500) (lf 136347898544200) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1859763) (lf 7010429357724455305228) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574581133446) (lf 136348502523962) (lf 7969786163542802956324) (lf 7600842271574581133446)) (node (lf 135802505322647) (lf 100064014286900) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558295504352788506) (lf 1008926171754922074) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293453) (lf 7010555458514021908492) (lf 3293453) (lf 3293453))) (node (node (lf 972878684649324680) (lf 1026943869403299936) (lf 7969903258232626429990) (lf 972878684649324680)) (node (lf 954875284410613892) (lf 954863182198292534) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 125909316706469) (lf 7231790284410349322248) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473723) (lf 6272640663966070390804) (lf 3473723) (lf 3473723))) (node (node (lf 55528894341157) (lf 954863182198259740) (lf 8560262128882793775160) (lf 55528894341157)) (node (lf 13758980293) (lf 112158642372666) (lf 13758980293) (lf 13758980293)) (node (lf 136355080093924) (lf 7231871349203642138632) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359079) (lf 7305658333195195957270) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4899020805) (lf 9329164332) (lf 882795691481792544) (lf 4899020805)) (node (lf 12819226791) (lf 117653516124204) (lf 12819226791) (lf 12819226791)) (node (lf 135804653084887) (lf 9150666036628746534988) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130743) (lf 6051225687487578062860) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 136348770959432) (lf 8781532974780047196196) (lf 1812111379)) (node (lf 34638576050203) (lf 954875276826345524) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 8855473106447699329120) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326231) (lf 8781532961585907662860) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236565) (lf 1035953265466703883) (lf 7453340383171314171946) (lf 18143888236565)) (node (lf 127008023109831) (lf 7822338321638029361206) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214755541699262988326) (lf 7305586267904576503816) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375433) (lf 7453277320681902964756) (lf 3375433) (lf 3375433))) (node (node (lf 1035923583015338118) (lf 8456192028) (lf 8560262135479863541828) (lf 1035923583015338118)) (node (lf 13893198023) (lf 1080987063388209210) (lf 13893198023) (lf 13893198023)) (node (lf 130857655943338) (lf 7231916385199915925512) (lf 130857655943338) (lf 130857655943338)) (node (lf 3391859) (lf 8781478923887937257494) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 136348502523915) (lf 6789140494130157486106) (lf 1138821)) (node (lf 3825606665) (lf 1080981565829988380) (lf 3825606665) (lf 3825606665)) (node (lf 5839167571) (lf 116556688949320) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 7305793433487435923464) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81000833945388945089052676) (lf 8456142859) (lf 891817184522125344) (lf 81000833945388945089052676)) (node (lf 1387139475112869924) (lf 119855223881772) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 66526426882133) (lf 9150639019429028773972) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523735103) (lf 6125057699778824273932) (lf 8523735103) (lf 8523735103))) (node (node (lf 116558232961156) (lf 1117009263874179083) (lf 7231916401692590342182) (lf 116558232961156)) (node (lf 5033746499) (lf 1026940568519524404) (lf 5033746499) (lf 5033746499)) (node (lf 15101313240) (lf 1080992561886003306) (lf 15101313240) (lf 15101313240)) (node (lf 3309863) (lf 6051225691885624573972) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 1117024658312331376) (lf 8191237171017337569328) (lf 12819095703)) (node (lf 12101532535098123517960) (lf 8486484158687564480566) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8781695141208057757862) (lf 747672307484590088) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490133) (lf 8191327227616722354196) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 128652189450268) (lf 8191120065332397817882) (lf 1409359877)) (node (lf 128654538793098) (lf 1117019159478976540) (lf 128654538793098) (lf 128654538793098)) (node (lf 1744981) (lf 123153758814280) (lf 1744981) (lf 1744981)) (node (lf 132507124957360) (lf 8560262102494514708488) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1302673) (lf 9328721978) (lf 8781397866791225835556) (lf 1302673)) (node (lf 101717107957927) (lf 136347898544172) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 8855473100950141190230) (lf 15101272279) (lf 15101272279)) (node (lf 3260675) (lf 7969741114352389636108) (lf 3260675) (lf 3260675))) (node (node (lf 12416376981) (lf 117656200593419) (lf 8560145025396877279270) (lf 12416376981)) (node (lf 55530505183301) (lf 1053968763756265524) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 8190984947447971807240) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 891794094777696276) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 128649974349852) (lf 8191237175415384080440) (lf 12013838499)) (node (lf 129207314768067) (lf 9150666024534118629430) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121032805) (lf 7010501413119470108680) (lf 8121032805) (lf 8121032805)) (node (lf 3211615) (lf 1044917583901622294) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221798021) (lf 123154631229484) (lf 7969885237237047148570) (lf 13221798021)) (node (lf 4228243499) (lf 100060390408236) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 963882478899740748) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 7969660049559096819724) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 9329164346) (lf 7231952429390097743908) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 136347495383092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 9150621008329054142554) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 8560081960708442816524) (lf 3244303) (lf 3244303))) (node (node (lf 32437673631771) (lf 1035951066443415563) (lf 8560262118987189125158) (lf 32437673631771)) (node (lf 1026937276964839556) (lf 1080963973643714614) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1044961022799544484) (lf 8191020976244990836744) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3277119) (lf 7305658332095684329492) (lf 3277119) (lf 3277119))) (node (node (lf 125355399856260) (lf 1035927976698888220) (lf 8781695115361749106744) (lf 125355399856260)) (node (lf 112713499443340) (lf 1117009263874179130) (lf 112713499443340) (lf 112713499443340)) (node (lf 61030076604459) (lf 8191102041038283653128) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 7010528442413815775254) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79174032212100) (lf 112159514787892) (lf 792724797103849504) (lf 79174032212100)) (node (lf 1450033) (lf 131948912115756) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 8486466160781729382484) (lf 122609976631495) (lf 122609976631495)) (node (lf 1117028512710705334) (lf 6789095450437302304780) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10403094675) (lf 981896878281670732) (lf 8560181053094384680996) (lf 10403094675)) (node (lf 1564735) (lf 963886874261880884) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 9150639026026098540640) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 8191264172823892541452) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305635348) (lf 1117018061242564708) (lf 8560181056392919564330) (lf 1279039888305635348)) (node (lf 1035945575865442438) (lf 8043735279319965663286) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108608643239) (lf 8559964864919107715080) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490121) (lf 7231952420594004721684) (lf 3490121) (lf 3490121))) (node (node (lf 3288653861) (lf 125351037042716) (lf 8191264204709729747014) (lf 3288653861)) (node (lf 16040714439) (lf 1117018059967332410) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929895) (lf 8560081958509419560968) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 8560172038198548529174) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 738675003700281370) (lf 155653)) (node (lf 3288653833) (lf 112158642372636) (lf 8560289158177139441734) (lf 3288653833)) (node (lf 16175079629) (lf 1117024657037197370) (lf 16175079629) (lf 16175079629)) (node (lf 61030076833871) (lf 7453313342881852227592) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 614411) (lf 123154631229492) (lf 1044926379994693664) (lf 614411)) (node (lf 16174686383) (lf 963886874261880876) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068439) (lf 981901275455766612) (lf 135804653068439) (lf 135804653068439)) (node (lf 66527500640313) (lf 8191048000041778364428) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161207443) (lf 1117004867103031372) (lf 8560262117887677497380) (lf 14161207443)) (node (lf 12819292335) (lf 1117009263874179124) (lf 12819292335) (lf 12819292335)) (node (lf 1008928926708973774) (lf 8855473108646722584676) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3473693) (lf 8781623033578455236620) (lf 3473693) (lf 3473693))) (node (node (lf 4228128799) (lf 1117019160485757030) (lf 8560289142783976652842) (lf 4228128799)) (node (lf 57730333745223) (lf 9150539923744552026166) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805324288167) (lf 6272586614173472079880) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293515) (lf 8560117993903508357140) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335431) (lf 9328607260) (lf 6272640667264605274138) (lf 1335431)) (node (lf 10920940896786177097736) (lf 1117012562409111580) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 6107586579) (lf 1053959967663112264) (lf 6107586579) (lf 6107586579)) (node (lf 8855513644349823500462) (lf 8781532959386884407304) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112159850864778) (lf 963870384875814966) (lf 1071965570347876384) (lf 112159850864778)) (node (lf 1499191) (lf 123153758814252) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 8265123247394833252438) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040497) (lf 7231862344203410636812) (lf 1040497) (lf 1040497))) (node (node (lf 84023517546408279781031942) (lf 981902375839809622) (lf 8560081975002093977638) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 1026943867054456884) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 5682227753418909384712) (lf 7181492323) (lf 7181492323)) (node (lf 3195179) (lf 7231817312605183361044) (lf 3195179) (lf 3195179))) (node (node (lf 10625756950164884652048) (lf 136347898544139) (lf 8781541988576371720240) (lf 10625756950164884652048)) (node (lf 58829979623499) (lf 8486511180285328752694) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243941) (lf 882780298318970888) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473751) (lf 6051225692985136201750) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630683653) (lf 9328558124) (lf 7010591495007622332442) (lf 4630683653)) (node (lf 26941055082509) (lf 1117024657037197340) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522401300) (lf 1080990361923141704) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 811059) (lf 5682263784414951669772) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 123154631229498) (lf 7969759141945038684196) (lf 1695883)) (node (lf 135802102669479) (lf 981884780365135924) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 9150666042126304673878) (lf 16711950553) (lf 16711950553)) (node (lf 3227913) (lf 7010528436916257636364) (lf 3227913) (lf 3227913))) (node (node (lf 12416360585) (lf 1035947767908483083) (lf 8560172046994641551398) (lf 12416360585)) (node (lf 125907840311491) (lf 1117021358502264884) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339076) (lf 666607513789169672) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522869) (lf 6272631656766815633428) (lf 3522869) (lf 3522869))) (node (node (lf 12013887651) (lf 125351036878876) (lf 8191246182614638837816) (lf 12013887651)) (node (lf 8634058124478159274122) (lf 123151745351738) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404901) (lf 8191093033839028895752) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162467) (lf 7231862349700968775702) (lf 3162467) (lf 3162467)))) (node (node (node (lf 319495) (lf 126453166161964) (lf 8191327230915257237530) (lf 319495)) (node (lf 11879702699) (lf 1080963973643681836) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 1008918475173527628) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 675616912067182604) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456909) (lf 119856096297032) (lf 8781478931584518651940) (lf 11879456909)) (node (lf 66524279136309) (lf 123151745351732) (lf 66524279136309) (lf 66524279136309)) (node (lf 999919527894007962) (lf 1080983765792981082) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195157) (lf 8560117989505461846028) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897477251082) (lf 1117015861950873696) (lf 7969786166841337839658) (lf 85232590957989897477251082)) (node (lf 56630687899719) (lf 981884780365283382) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616103) (lf 6051207670890045292552) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227973) (lf 6494019607249497178132) (lf 3227973) (lf 3227973))) (node (node (lf 6912663591) (lf 4832313372) (lf 8191246185913173721150) (lf 6912663591)) (node (lf 6375989319) (lf 117656200593466) (lf 6375989319) (lf 6375989319)) (node (lf 13355938164155175485482) (lf 7305676339897124077576) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539307) (lf 7969786155846221561878) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 855768595756744730) (lf 155659)) (node (lf 7046750217) (lf 1026937269984591900) (lf 8560289160376162697290) (lf 7046750217)) (node (lf 131956429406412) (lf 112158642372680) (lf 131956429406412) (lf 131956429406412)) (node (lf 110621361578709332567638062) (lf 8781478916191355863048) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1663115) (lf 126450682724363) (lf 1044931877552914464) (lf 1663115)) (node (lf 3691421747) (lf 116556688949292) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 8855446078252865290324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136904835801273) (lf 747674506507845644) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220629) (lf 981901276328181844) (lf 6494019617145101828134) (lf 1220629)) (node (lf 1564849) (lf 1026938369496236084) (lf 1564849) (lf 1564849)) (node (lf 1008928926440472734) (lf 1080989263351119972) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211553) (lf 6124994653782087483412) (lf 3211553) (lf 3211553))) (node (node (lf 6375596059) (lf 126452293746699) (lf 7969822198936891752496) (lf 6375596059)) (node (lf 48933166948361) (lf 8412679167994082541622) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 7231817306008113594376) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457357) (lf 8560172037099036901396) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597579) (lf 117657073008668) (lf 7969741122048971030554) (lf 1597579)) (node (lf 58827831877675) (lf 1080987063388209180) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 1008926169741606984) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 8560181037701221892104) (lf 1974385) (lf 1974385))) (node (node (lf 647185) (lf 1008906381418037302) (lf 6789149506826970382372) (lf 647185)) (node (lf 30239992635415) (lf 1080990361923141676) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987498068) (lf 8486511197877514797142) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 925793) (lf 8560027917512914272268) (lf 925793) (lf 925793))) (node (node (lf 14429708439) (lf 1035945571099918422) (lf 7305739406784581795878) (lf 14429708439)) (node (lf 15235342531) (lf 1117015860944044084) (lf 15235342531) (lf 15235342531)) (node (lf 106993846205060452603936802) (lf 6272523563778688778248) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3375405) (lf 8781343814799604269076) (lf 3375405) (lf 3375405))) (node (node (lf 1297089471455658000) (lf 4832198684) (lf 7969849224932702535736) (lf 1297089471455658000)) (node (lf 99740291233317385788735498) (lf 8855464076158700388406) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243913) (lf 999873890375434248) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277145) (lf 7969687076654419230742) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074084997) (lf 4832198667) (lf 7969822186842263846938) (lf 11074084997)) (node (lf 1351106279510409228) (lf 4832264236) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311307415701) (lf 128651317035080) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 126453166161978) (lf 7231916400593078714404) (lf 1433759)) (node (lf 100617327796375) (lf 1053942375476805684) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275530) (lf 8486511200076538052698) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195149) (lf 8191120057635816423436) (lf 3195149) (lf 3195149))) (node (node (lf 101165137297544) (lf 119855828156506) (lf 8191246172719034187814) (lf 101165137297544)) (node (lf 125907840311429) (lf 136347898544180) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727093284) (lf 6493920521460625080328) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359035) (lf 8191093040436098662420) (lf 3359035) (lf 3359035))) (node (node (lf 3557138469) (lf 8456142876) (lf 8191264197013148352568) (lf 3557138469)) (node (lf 182524098199564) (lf 8456306746) (lf 182524098199564) (lf 182524098199564)) (node (lf 1117024664621465828) (lf 6494001586253917896712) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457381) (lf 6494001593950499291158) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 136348502523948) (lf 765702099425329184) (lf 1368199)) (node (lf 11745452199) (lf 136347495383084) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038389123694614) (lf 1035940072937799756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 6789077436038792790028) (lf 7986667575) (lf 7986667575))) (node (node (lf 1450129) (lf 126450682888203) (lf 7969876235535350530084) (lf 1450129)) (node (lf 16711622839) (lf 131948912115764) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701911) (lf 8855464099248444571744) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 7305793435686459179020) (lf 3227927) (lf 3227927))) (node (node (lf 119857371897994) (lf 123153758814219) (lf 7969822195638356869162) (lf 119857371897994)) (node (lf 98531217821735768226848774) (lf 1080963973643829302) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 6789077433839769534472) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 8560054943508725055508) (lf 3260743) (lf 3260743))) (node (node (lf 127005875298467) (lf 123151745237020) (lf 7969885260326791331908) (lf 127005875298467)) (node (lf 1695943) (lf 1026943867054456890) (lf 1695943) (lf 1695943)) (node (lf 129207851638955) (lf 8560054936911655288840) (lf 129207851638955) (lf 129207851638955)) (node (lf 3342703) (lf 7305739397988488773654) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548883) (lf 9328361479) (lf 6125057707475405668378) (lf 548883)) (node (lf 3825508361) (lf 1008923970718318620) (lf 3825508361) (lf 3825508361)) (node (lf 131956429406352) (lf 1053958868151468104) (lf 131956429406352) (lf 131956429406352)) (node (lf 132507192090831) (lf 7969849198544423469064) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 42334217674757) (lf 136347495333899) (lf 999900278654697504) (lf 42334217674757)) (node (lf 12282388627) (lf 1117010363385823276) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1026937271729553492) (lf 1777753) (lf 1777753)) (node (lf 1121531562716496056) (lf 882782497342226444) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10182981046450943836164) (lf 1035944471588290644) (lf 8560054953404329705510) (lf 10182981046450943836164)) (node (lf 1597507) (lf 1117010363385823284) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 1080990362862747750) (lf 6510338081) (lf 6510338081)) (node (lf 3211559) (lf 8191029990041315360788) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 128652189614186) (lf 8560145030894435418160) (lf 10671579287)) (node (lf 12101532526851584983048) (lf 963870384271835190) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 135805189808295) (lf 8559982879317617229832) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391829) (lf 8560181044298291658772) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 126452897726492) (lf 6494019610548032061466) (lf 7158066364012550996100)) (node (lf 129204361715875) (lf 125352782102556) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698569923) (lf 1035951066443415624) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074417) (lf 8560199052099731406856) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 81605370723245044590002182) (lf 100064618856502) (lf 7969741127546529169444) (lf 81605370723245044590002182)) (node (lf 93696104730989123407855638) (lf 128651317035052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043093) (lf 8486529212276024311894) (lf 136903762043093) (lf 136903762043093)) (node (lf 3219847) (lf 7231871351402665394188) (lf 3219847) (lf 3219847))) (node (node (lf 118209782210711) (lf 1117010364392734806) (lf 8560118003799113007142) (lf 118209782210711)) (node (lf 1613893) (lf 1080989262411497524) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 7305541231908302716936) (lf 15369789603) (lf 15369789603)) (node (lf 3506477) (lf 828743699054985236) (lf 3506477) (lf 3506477))) (node (node (lf 2886000675) (lf 119852807585820) (lf 7305793459875714990136) (lf 2886000675)) (node (lf 129206375243971) (lf 9150620988537844842550) (lf 129206375243971) (lf 129206375243971)) (node (lf 7047274569) (lf 6272631650169745866760) (lf 7047274569) (lf 7047274569)) (node (lf 3473755) (lf 855766396733489174) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 117656804573228) (lf 7969849208440028119066) (lf 13221601413)) (node (lf 4228259887) (lf 128649974415404) (lf 4228259887) (lf 4228259887)) (node (lf 117112082825364) (lf 9150539935839179931724) (lf 117112082825364) (lf 117112082825364)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 136347495383051) (lf 8560081973902582349860) (lf 1187857)) (node (lf 7010591510958326464662) (lf 117653516009524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 8855464095949909688410) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 7305703363693911605260) (lf 3326221) (lf 3326221))) (node (node (lf 118759605059720) (lf 1026943867054456843) (lf 8560199068592405823526) (lf 118759605059720)) (node (lf 1026932878448541828) (lf 963870381587251254) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474179749) (lf 7305577260705321746440) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506491) (lf 6494001592850987663380) (lf 3506491) (lf 3506491))) (node (node (lf 11074289796) (lf 963870381587218460) (lf 8781623057767711047736) (lf 11074289796)) (node (lf 13758980237) (lf 963886874261880890) (lf 13758980237) (lf 13758980237)) (node (lf 136355549880550) (lf 7305658325498614562824) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408231) (lf 7969741119849947774998) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4899086345) (lf 100064886702132) (lf 891802890870751264) (lf 4899086345)) (node (lf 16040452263) (lf 123151745351724) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 1080976069211586636) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 6125012663782550487052) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 9060728904) (lf 7453376408669798318116) (lf 1812127763)) (node (lf 1414164371814629418) (lf 1053954470104891444) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424395685918) (lf 9150621011627589025888) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162395) (lf 7453376395475658784780) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236557) (lf 1080989264223535204) (lf 8781505956480817807402) (lf 18143888236557)) (node (lf 963883583311200390) (lf 9150503894947532996662) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214782563847118569510) (lf 7453160220494521352200) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408201) (lf 8560081965106489327636) (lf 3408201) (lf 3408201))) (node (node (lf 1035927981061849222) (lf 116553870278684) (lf 8781623064364780814404) (lf 1035927981061849222)) (node (lf 14966972619) (lf 1117015860944044090) (lf 14966972619) (lf 14966972619)) (node (lf 129207784521898) (lf 7305703361494888349704) (lf 129207784521898) (lf 129207784521898)) (node (lf 3424627) (lf 7305766419586253045782) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204357) (lf 9328492572) (lf 7305649328194964455450) (lf 1204357)) (node (lf 7046897713) (lf 1117010363385823260) (lf 7046897713) (lf 7046897713)) (node (lf 6107603027) (lf 981902372551442504) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994831) (lf 7453367386077380771848) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81000834017446539126980612) (lf 9329164340) (lf 1071964470836232224) (lf 81000834017446539126980612)) (node (lf 1387139475112869908) (lf 1026943867054456876) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 53332287348809) (lf 1053958869493825620) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523604031) (lf 6272631652368769122316) (lf 8523604031) (lf 8523604031))) (node (node (lf 1237015) (lf 1117009265149542484) (lf 7305703377987562766374) (lf 1237015)) (node (lf 5570617411) (lf 1035947767908483124) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 1117021358905032810) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 6125012668180596998164) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 131950456062064) (lf 7453376415266868084784) (lf 14966579351)) (node (lf 1663051) (lf 8855419040162426601526) (lf 1663051) (lf 1663051)) (node (lf 9076843046387410583718) (lf 765686706262507528) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539285) (lf 8560262109091584475156) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630585349) (lf 136347495137291) (lf 7305703371390492999706) (lf 4630585349)) (node (lf 128654337392778) (lf 126452293746716) (lf 128654337392778) (lf 128654337392778)) (node (lf 48933972254741) (lf 1035953265466703944) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 8781623031379431981064) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 112159514787898) (lf 6789167521225479897124) (lf 1433745)) (node (lf 101717107957911) (lf 100060390408244) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885015) (lf 9150621006130030886998) (lf 16711885015) (lf 16711885015)) (node (lf 3285391) (lf 8191102043237306908684) (lf 3285391) (lf 3285391))) (node (node (lf 14563860629) (lf 117657073336406) (lf 8781505954281794551846) (lf 14563860629)) (node (lf 55531042054213) (lf 1080990361923141684) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 8559919828922833928200) (lf 15772442819) (lf 15772442819)) (node (lf 3391797) (lf 972858889278324756) (lf 3391797) (lf 3391797))) (node (node (lf 15235063971) (lf 131948911886364) (lf 8560172056890246201400) (lf 15235063971)) (node (lf 8043708269824413548682) (lf 1080963974583681078) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7047258185) (lf 7231862342004387381256) (lf 7047258185) (lf 7047258185)) (node (lf 3277151) (lf 6125057705276382412822) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7231862348606289805445) (lf 125353386082348) (lf 8191246166121964421146) (lf 7231862348606289805445)) (node (lf 7449468971) (lf 963870381587218476) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 9150566957436944203852) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 112159246352456) (lf 7305739405685070168100) (lf 2214731785)) (node (lf 9076653869361651826838) (lf 8456192052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244874) (lf 1035947769519194202) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260687) (lf 7010591487311040937996) (lf 3260687) (lf 3260687))) (node (node (lf 32437539397651) (lf 1053965465221333003) (lf 8781623047872106397734) (lf 32437539397651)) (node (lf 1630279) (lf 1116992771199549494) (lf 1630279) (lf 1630279)) (node (lf 125909249589412) (lf 8559955857719852957704) (lf 125909249589412) (lf 125909249589412)) (node (lf 3309887) (lf 7453232284685629177876) (lf 3309887) (lf 3309887))) (node (node (lf 125355399856260) (lf 1053942375476805660) (lf 7305793463174249873470) (lf 125355399856260)) (node (lf 1695823) (lf 116556688949306) (lf 1695823) (lf 1695823)) (node (lf 1630363545429098570) (lf 8560036922513145774088) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391851) (lf 7453250300183650320406) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1138699) (lf 116553870114827) (lf 828753594659684384) (lf 1138699)) (node (lf 3288719405) (lf 136347495497772) (lf 3288719405) (lf 3288719405)) (node (lf 122609976631447) (lf 8634040113371674230868) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 7010456379322219577356) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1026932874287022156) (lf 8781541981979301953572) (lf 12013707411)) (node (lf 34638576148511) (lf 981901273039798324) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195679) (lf 1053965466563592288) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293467) (lf 8560199054298754662412) (lf 3293467) (lf 3293467))) (node (node (lf 1279038238836817932) (lf 125352782102539) (lf 8781541985277836836906) (lf 1279038238836817932)) (node (lf 8486466157489704943750) (lf 8265096208204882935862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726957799) (lf 8781325793804024987656) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162443) (lf 7305739396888977145876) (lf 3162443) (lf 3162443))) (node (node (lf 3825524773) (lf 126450682888220) (lf 8560199086184591867974) (lf 3825524773)) (node (lf 16040845519) (lf 125352782102586) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574827) (lf 8781442887394336833544) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375481) (lf 8781532967083465801750) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 747682203089240090) (lf 286725)) (node (lf 7046832167) (lf 963886874261880860) (lf 8781650087062056714310) (lf 7046832167)) (node (lf 15101173905) (lf 131949851967546) (lf 15101173905) (lf 15101173905)) (node (lf 61030076833839) (lf 7969822176946659196936) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155211) (lf 125351036878859) (lf 891806189405683744) (lf 1155211)) (node (lf 16174686353) (lf 1008922871206674476) (lf 16174686353) (lf 16174686353)) (node (lf 135804116066455) (lf 8412724220483030745172) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543862660726840) (lf 8559982881516640485388) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12013756563) (lf 112159515197516) (lf 8781623046772594769956) (lf 12013756563)) (node (lf 12819292319) (lf 116556688949300) (lf 12819292319) (lf 12819292319)) (node (lf 8265145767599913156766) (lf 9150621013826612281444) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3490077) (lf 8781695091172493295628) (lf 3490077) (lf 3490077))) (node (node (lf 6375612447) (lf 1117019159478976523) (lf 7231952435987167510576) (lf 6375612447)) (node (lf 48933166964745) (lf 954863185017077814) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608413863) (lf 6493947543058389352456) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342667) (lf 8781478922788425629716) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597575) (lf 9328721948) (lf 6494001596149522546714) (lf 1597575)) (node (lf 10920940896786848186376) (lf 119855223881756) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 14430150867) (lf 1080981565829988424) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913600174) (lf 7453376393276635529224) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 112159649513604) (lf 963870385144250422) (lf 1044953867785797664) (lf 112159649513604)) (node (lf 34638441930791) (lf 1035953265466703916) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426865737) (lf 8486484176279750525014) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040481) (lf 7305649320498383061004) (lf 1040481) (lf 1040481))) (node (node (lf 12282159251) (lf 1008923973335646294) (lf 8781442903887011250214) (lf 12282159251)) (node (lf 15235326147) (lf 1035951066443415604) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 630578716770140168) (lf 6913024067) (lf 6913024067)) (node (lf 3260715) (lf 7305604288900155785236) (lf 3260715) (lf 3260715))) (node (node (lf 1297089471455674396) (lf 136348771008632) (lf 8191327243009885143088) (lf 1297089471455674396)) (node (lf 99739700883462732043010058) (lf 8855446061760190873654) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 891787497707929608) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490135) (lf 6272586621870053474326) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630814725) (lf 100064886702124) (lf 7231952423892539605018) (lf 4630814725)) (node (lf 1351106279510458404) (lf 131949851967516) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311307530437) (lf 1117019159478976584) (lf 119311307530437) (lf 119311307530437)) (node (lf 679987) (lf 666609712812425228) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 125351036928011) (lf 8560054952304818077732) (lf 1302663)) (node (lf 135802102669463) (lf 1008906378532012084) (lf 135802102669463) (lf 135802102669463)) (node (lf 1117015867454570708) (lf 1080981566769725526) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260681) (lf 7305676342096147333132) (lf 3260681) (lf 3260681))) (node (node (lf 14563844233) (lf 1053962168901124186) (lf 8781532975879558823974) (lf 14563844233)) (node (lf 125908377182403) (lf 128651317035060) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727339044) (lf 6051198663690790535176) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359031) (lf 6493992585651732906004) (lf 3359031) (lf 3359031))) (node (node (lf 15235113123) (lf 126450682724380) (lf 8560181064089500958776) (lf 15235113123)) (node (lf 1679437) (lf 125351037042746) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 8560027915313891016712) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375461) (lf 7305649325995941199894) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 128651921014828) (lf 8560262112390119358490) (lf 581639)) (node (lf 11879702695) (lf 1116992771199516716) (lf 11879702695) (lf 11879702695)) (node (lf 65426780905495) (lf 9150611993433217990732) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800631) (lf 6124994649384040972300) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187981) (lf 123154362794056) (lf 7305766427282834440228) (lf 1187981)) (node (lf 8120639543) (lf 125351037042740) (lf 8120639543) (lf 8120639543)) (node (lf 1826911) (lf 1117012562812010586) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 8781478918390379118604) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 1117015860944044043) (lf 8560081977201117233194) (lf 85232590957989897410068490)) (node (lf 56630687948871) (lf 1008906378532159542) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 6124994647185017716744) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 6789167512429386874900) (lf 3162439) (lf 3162439))) (node (node (lf 30239724199971) (lf 112155286781980) (lf 8560181067388035842110) (lf 30239724199971)) (node (lf 7449731143) (lf 1008926169741606970) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962059) (lf 7453250292487068925960) (lf 131407411962059) (lf 131407411962059)) (node (lf 3260783) (lf 8191147084731138834454) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 882790193923620890) (lf 286731)) (node (lf 3825606693) (lf 1117009263874179100) (lf 8781695125257353756746) (lf 3825606693)) (node (lf 123159128408208) (lf 963886874261880904) (lf 123159128408208) (lf 123159128408208)) (node (lf 110621361578709332299202606) (lf 7231979435594699227144) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1155085) (lf 126453166161972) (lf 855785088431357984) (lf 1155085)) (node (lf 3959857203) (lf 1008923970718318636) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 9150593983432754987092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905708339416) (lf 765688905285763084) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 29139004465171) (lf 1008922873824018516) (lf 6789167522324991524902) (lf 29139004465171)) (node (lf 12819308721) (lf 1035945568885194804) (lf 12819308721) (lf 12819308721)) (node (lf 1004422578034032798) (lf 1117018060370149476) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244321) (lf 6493929535256949604372) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 1080992562758418538) (lf 8560118009296671146032) (lf 4228112407)) (node (lf 57729259970569) (lf 8486466144289054965814) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941383) (lf 7305604282303086018568) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490125) (lf 7453376399873705295892) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335443) (lf 119856096296988) (lf 8191102050933888303130) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 1117015860944044060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698602707) (lf 1117012562409111624) (lf 14698602707) (lf 14698602707)) (node (lf 62129856913457) (lf 8781541966586139164680) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 385031) (lf 1053942377691824182) (lf 7010510435711887654948) (lf 385031)) (node (lf 34638307581975) (lf 1117019159478976556) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987498056) (lf 8855446079352376918102) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162371) (lf 6272640659568023879692) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 1035945568885194763) (lf 7453313359374526644262) (lf 14429905047)) (node (lf 14161633475) (lf 123153758814260) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 6493884492663606050824) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 738671705165398036) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 112155286667292) (lf 8191210153817619808312) (lf 1335331)) (node (lf 120410416455883) (lf 9150611981338590085174) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584161895) (lf 1044909887320227848) (lf 7584161895) (lf 7584161895)) (node (lf 3359067) (lf 8191048005539336503318) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 9328721964) (lf 8191183115727181119514) (lf 13221568645)) (node (lf 1433647) (lf 117653515960364) (lf 1433647) (lf 1433647)) (node (lf 118761551708356) (lf 1117024657037197384) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 128652189450298) (lf 7305703376888051138596) (lf 1695903)) (node (lf 105015642742935) (lf 1080963973643681844) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275482) (lf 8855446081551400173658) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244301) (lf 8560054939110678544396) (lf 3244301) (lf 3244301))) (node (node (lf 118757323341960) (lf 119855223881739) (lf 8560181054193896308774) (lf 118757323341960)) (node (lf 125908377182341) (lf 100060390441014) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425541) (lf 6789068426640514777096) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391803) (lf 8560027921910960783380) (lf 3391803) (lf 3391803))) (node (node (lf 6778363941) (lf 100060390408220) (lf 8560199078488010473528) (lf 6778363941)) (node (lf 1495237412451287052) (lf 954875276826345530) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1117024664621465828) (lf 6789149491433807593480) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506533) (lf 6789149499130388987926) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1630343) (lf 136347495268363) (lf 792723697592205344) (lf 1630343)) (node (lf 12819226795) (lf 8456192044) (lf 12819226795) (lf 12819226795)) (node (lf 119311441748167) (lf 9150639015030982262860) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 8191029985643268849676) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 128652189450312) (lf 8191237164420267802660) (lf 1204243)) (node (lf 16711622839) (lf 136347495497780) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451415) (lf 9150612004428334268512) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 8191237151226128269324) (lf 3277079) (lf 3277079))) (node (node (lf 119857170497674) (lf 123154631475296) (lf 8560118005998136262698) (lf 119857170497674)) (node (lf 98531217821735768159698950) (lf 1116992771199664182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798918) (lf 7010438362724686807048) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293511) (lf 7231916391796985692180) (lf 3293511) (lf 3293511))) (node (node (lf 127005875364007) (lf 131948912001052) (lf 8560181070686570725444) (lf 127005875364007)) (node (lf 1827023) (lf 1035951066443415610) (lf 1827023) (lf 1827023)) (node (lf 130857656139978) (lf 6789194527430081380360) (lf 130857656139978) (lf 130857656139978)) (node (lf 3482023) (lf 8191183113528157863958) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060057099) (lf 6272631660065350516762) (lf 77978150488493595035746308)) (node (lf 7046897701) (lf 1026938369496236060) (lf 7046897701) (lf 7046897701)) (node (lf 131956429389968) (lf 1080980466318344264) (lf 131956429389968) (lf 131956429389968)) (node (lf 132507192090799) (lf 8191210127429340741640) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 42334217805837) (lf 136348770959412) (lf 1044936275599491104) (lf 42334217805837)) (node (lf 100067571941522) (lf 117656200593452) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287348821) (lf 9150621005030519259220) (lf 53332287348821) (lf 53332287348821)) (node (lf 136904768684216) (lf 891789696731185164) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 14295408787) (lf 1035944469373550603) (lf 8781415882289246978086) (lf 14295408787)) (node (lf 4765294659) (lf 117656200593460) (lf 4765294659) (lf 4765294659)) (node (lf 6510288929) (lf 1117019159881777254) (lf 6510288929) (lf 6510288929)) (node (lf 3227943) (lf 8559964871516177481748) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 1117024658043895920) (lf 7305793455477668479024) (lf 12819095707)) (node (lf 99135754527523827993837576) (lf 8265123229802647207990) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266394310) (lf 8781343808202534502408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424597) (lf 8191264177221939052564) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 126450682527755) (lf 6789167515727921758234) (lf 1089541)) (node (lf 95668988559498) (lf 1053968763756265500) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569875) (lf 1080987063388209224) (lf 14698569875) (lf 14698569875)) (node (lf 16175194289) (lf 8781559980984648679432) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187979) (lf 100064887291958) (lf 8191102056431446442020) (lf 1187979)) (node (lf 93696104703966975552176150) (lf 1117024657037197356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384981) (lf 9150611998930776129622) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 7305658327697637818380) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551422750854) (lf 1117010364661170262) (lf 8781478932684030279718) (lf 7896026205551422750854)) (node (lf 55530236715075) (lf 1117018059967332404) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772475619) (lf 7453115184498247565320) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 855765297221861396) (lf 3522861) (lf 3522861))) (node (node (lf 11208532131) (lf 123151745122332) (lf 7453367412465659838520) (lf 11208532131)) (node (lf 129207314784459) (lf 1035927978309894198) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584161893) (lf 6493992579054663139336) (lf 7584161893) (lf 7584161893)) (node (lf 3490139) (lf 891795194289324054) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074183301) (lf 119852807585799) (lf 8191210137324945391642) (lf 11074183301)) (node (lf 7449485359) (lf 136347495333932) (lf 7449485359) (lf 7449485359)) (node (lf 118761551593620) (lf 954875279644983372) (lf 118761551593620) (lf 118761551593620)) (node (lf 135255098540210) (lf 7305577262904345001996) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1140957193) (lf 136348770959418) (lf 8781442902787499622436) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 123151745237044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 9150612001129799385178) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 7969786150348663422988) (lf 3162383) (lf 3162383))) (node (node (lf 118759605043336) (lf 1026943869671735392) (lf 8781559997477323096102) (lf 118759605043336)) (node (lf 1026937276495052932) (lf 1008906378532044854) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 127558718603460) (lf 7453151213295266594824) (lf 127558718603460) (lf 127558718603460)) (node (lf 3522875) (lf 6789149498030877360148) (lf 3522875) (lf 3522875))) (node (node (lf 15302172834) (lf 1008906378532012060) (lf 8560289150480558047288) (lf 15302172834)) (node (lf 112713566560397) (lf 1008922871206674490) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355549880548) (lf 7453232278088559411208) (lf 136355549880548) (lf 136355549880548)) (node (lf 3424615) (lf 8560036930209727168534) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9740205138888510980100) (lf 9328607284) (lf 972867685371379744) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 125351037042732) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415303) (lf 1117004866230616140) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 6272586616372495335436) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 9329164360) (lf 7969885242734605287460) (lf 5570224147)) (node (lf 1414164371814629402) (lf 1117004865827602484) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658223678075989245982) (lf 1035951068054077536) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195163) (lf 8560181039900245147660) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 1117018060974129252) (lf 8560172049193664806954) (lf 15944730714125)) (node (lf 1035941177349128326) (lf 918834387998048310) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777123) (lf 7969669054559328321544) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424585) (lf 8781442893991406600212) (lf 3424585) (lf 3424585))) (node (node (lf 1035927981531652230) (lf 119852807815196) (lf 8560289157077627813956) (lf 1035927981531652230)) (node (lf 16040714443) (lf 123153758814266) (lf 16040714443) (lf 16040714443)) (node (lf 1071985919098699946) (lf 7453277314084833198088) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3506547) (lf 8191210135125922136086) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 9328558108) (lf 7969732114849716273178) (lf 1335429)) (node (lf 7046832137) (lf 117656200593436) (lf 7046832137) (lf 7046832137)) (node (lf 5704933443) (lf 1008923970718318664) (lf 5704933443) (lf 5704933443)) (node (lf 131407411994799) (lf 7969876220142187741192) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81000834017453136398098442) (lf 100064886734902) (lf 909835981346619424) (lf 81000834017453136398098442)) (node (lf 11363446580124630417428) (lf 1035951066443415596) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 66526963769431) (lf 9150666041026793046100) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826438225983) (lf 6493992581253686394892) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632915856606773254) (lf 116556688949259) (lf 7453277330577507614758) (lf 10256632915856606773254)) (node (lf 6644359235) (lf 1080983764853276724) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 1117024657439916144) (lf 6913040483) (lf 6913040483)) (node (lf 3457321) (lf 6272586620770541846548) (lf 3457321) (lf 3457321))) (node (node (lf 14966841503) (lf 131949851967499) (lf 7969885249331675054128) (lf 14966841503)) (node (lf 58829174317131) (lf 9150566945342316298294) (lf 58829174317131) (lf 58829174317131)) (node (lf 9076870068535266164902) (lf 792708304429383688) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359063) (lf 8560289130689348747284) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 136348770959388) (lf 7969786158045244817434) (lf 1409392645)) (node (lf 26941055131685) (lf 1080992560946429980) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522516036) (lf 1080989262411497544) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 974931) (lf 8560289124092278980616) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 116553870163979) (lf 7010528450110397169700) (lf 1695889)) (node (lf 105015777091751) (lf 918834384642424884) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930389) (lf 1035945570495938646) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 8560036924712169029644) (lf 3318163) (lf 3318163))) (node (node (lf 12416376969) (lf 1008926172358901850) (lf 7305793449980110340134) (lf 12416376969)) (node (lf 55531042086981) (lf 1117019159478976564) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 8781280757807751200776) (lf 15772442787) (lf 15772442787)) (node (lf 3424565) (lf 999880487445200916) (lf 3424565) (lf 3424565))) (node (node (lf 11476983971) (lf 136347495268380) (lf 8781532985775163473976) (lf 11476983971)) (node (lf 8634004080183119200394) (lf 1116992771602710582) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121098345) (lf 7305649318299359805448) (lf 8121098345) (lf 8121098345)) (node (lf 3318163) (lf 6272631657866327261206) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 125353654517804) (lf 8560181047596826542106) (lf 1105927)) (node (lf 4228243495) (lf 1008906378532012076) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 981896877409255500) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 8559955859918876213260) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 112159514787912) (lf 7969822192339821985828) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 112155286896692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244826) (lf 9150639022727563657306) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293455) (lf 7305739392490930634764) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 1080987064931844192) (lf 8560289140584953397286) (lf 50031738724379)) (node (lf 47833655337027) (lf 100064014319670) (lf 47833655337027) (lf 47833655337027)) (node (lf 127558718357668) (lf 8781316786604770230280) (lf 127558718357668) (lf 127558718357668)) (node (lf 3350935) (lf 8191102047635353419796) (lf 3350935) (lf 3350935))) (node (node (lf 15302172804) (lf 1080963973643681820) (lf 7969876249829001691198) (lf 15302172804)) (node (lf 5302214727) (lf 1008923970718318650) (lf 5302214727) (lf 5302214727)) (node (lf 1630363545429098538) (lf 8781397851398063046664) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3441003) (lf 8191120063133374562326) (lf 3441003) (lf 3441003)))) (node (node (node (lf 106507) (lf 117653515960331) (lf 882796790993436704) (lf 106507)) (node (lf 3288702993) (lf 8456306732) (lf 3288702993) (lf 3288702993)) (node (lf 118211661586583) (lf 9150548947436481200212) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121032793) (lf 7231817308207136849932) (lf 8121032793) (lf 8121032793))) (node (node (lf 14161191059) (lf 1035940073541779532) (lf 7969903257133114802212) (lf 14161191059)) (node (lf 69823216705591) (lf 1008922871206674484) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025162959) (lf 9150666047623862812768) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326235) (lf 8781559983183671934988) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 125353654730852) (lf 8560199070791429079082) (lf 1302559)) (node (lf 48933166964805) (lf 8412670160794827784246) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777095) (lf 693629111553441800) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195211) (lf 7453313349478921994260) (lf 3195211) (lf 3195211))) (node (node (lf 2617548809) (lf 136347495497756) (lf 8781560015069509140550) (lf 2617548809)) (node (lf 15101190349) (lf 1117019159478976570) (lf 15101190349) (lf 15101190349)) (node (lf 69826572574823) (lf 7010591485112017682440) (lf 69826572574823) (lf 69826572574823)) (node (lf 3408249) (lf 8191246163922941165590) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p39420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c11e437780de0dda09bc06b026d028e04380a28143021c05040a5810e02920b5c08902d505a6044816882df02240b7437980de0de21bdc06f06f50dd60378374a4e719bc939524d865249329c1c04d24794876036921ca70309dc97f537f810203cc0b98160a6fb14f401a537b8e821cce3f78732a6f3062c98e9317a62e068a98ec18b00ca0abc98e53778aaa0d521bec06f06f94dd6285850d26e710bc271475d8f7e1d729b8c203041237da3c3c75f0f0d1bd640486f4a6df01fc06d82450082026208fc0f1023d4db6044819925854dae28d8414a6d303ec01a536796ea1a8c5bb5365803e48ba392c7250465489e0459226a6c709c431546dd8976146a05ac6dd016901ee012807aa6c303b41f680d280f7007c03d535f8d523392961c0ed0ddb0fbc06946db80c202d403086db0ff61bb4961535d81064bba9adc2af0d794d663b386c0a6af4af43b4535588b2143a98ac06d26294d4e2b793518fe61f5299cc31b26714d3e07692caa68f1da43bfc80b0efd4b2e045826501a50f0604683c08dd31ba440493468ed702d496581208daf02d436b86db10121fec360876b00ee00241b4534d859e0c229a5c0ed26910f1604683c4a69301b413380d2a68f1c2c0d55345a5e606aa99fc18b01024cfa9a1c0ed01a54d061f7850ea67f03d415792ee8def00e404e46b58d6a1bda370c6e101694cf628881aaa677018409053398bb60eb299bc17503454cd636b80b48fe720343f98648a667018401e838f00ed1d6e3f4875aa56702d495981aaa6634b3437c52b9802e02d495c86b28e531efc39447658ff61d923b8c75f0ee14cbe3518a00a65b4a24983532b80a64ca60dc81d48db31b6405a5327836e4b12992c6a31a194c8e02b81b703a94c8603080d7013201dc98fc6c50d9d4c7607a811e845f0bcc117531b8d5630ea98cc42309d2133a94ec06d25391d3e406874ea62f4b34387523b80d2012c91d46d38e521efc36953158b0e0dea974c08701ca4ba2989cb450d462d1a988c26703e14c3e3a0871f8fde1c7a981d3031a3906a695a81a8a53b099c94e52ed851e073497647b1901a1ec2400c80310011b7e36f80b48f2b20343ca530d851e0a72985c28f05ed4c263548d1aa60f0a3c14d5305832e0c22981c6ab19f94c0614882ff05ed1b96372880b0d854bfe1f880d2a5fb0ff428552fb93821a8c4df52f9851e4bb2392c0b525721c92391c8090e454bde28c848ea5eb06d42b681e88e2f1fec38b52f38e1e1b163fd86c4a5e305cc0d152ef80c602d49658124a5db0a6c94082f68e9b20443a652eb819e0c22366c80b0d994a9e32492a70f8d4ba602980a0a5cf202c39252e5830205d405a809b0dae202436552e38bfa28f2970c6db01694b7e3fd876aa5bb0c6c232836ea5b7018c35e52d9809a48ba96bc04d24711ce639c80b4a5ab0644969c063023d4b4604683eb01a54b3e96580b48d7b1af405a52cd8ff61bb2965c6ed0ff61b6a35ec6bd0db91ce636f82830d7f1afc39c52c98c06294a963c8090dd11ac603186b0a54b02d495286c0a58b09cc03682bf03e11bee3f486fa8d7301a435c46ef809248ba35ec6bd0dde047a961c1f1054a047a960c189023d4afe13982daa57b202c37b52bb8d9a1ad635a870d03451d9e4048766a573202c36c52b78e16069295ac0b525674a9438546b9809201ea0b6c08902d91ac607a80b50dae1b6436d86b10d6a1ae438586f70dda06940b184e902414ac637787e90e314abe37488090d814ab638692ab90161b92954c63905114a9e40887f083bf022c0ef524b811a492a38dc6bf0e351f7640687dc83bf09bc11d41d783ae007c0ef4171811204040b852a590121b5a951c0bb254302f4184529f80da09cc94ec1b703e14a6e0368273036e07ca94cc6a314fd4a5e010803303a94a56027922ea5272aec3528ab6a52302240b85281a5021d32947c4b50d254a360e081c30cad4a2e09782daa5131ffc39ec80d0e794a1e334836508d14a1633982ed0d254a0e92780348e8f20443a3528190221cea93fc41d088149f620580d28feb1fd4324479790061e5a93dc4cf24f30bdc93bc7b70f861d5293ac7930f5f20443d752738b921a3a938c46924df1e4c3cfc8110f3d1cfe401873ea4db1a8c555526b850e0a1406952698846133a20bc26f046d103620680bf082d499e24c9265883610fa931c01d00620d4a930c1b9046d497e241847b021548d61949234a4bb02341f983290789496e05d80bf0a151d664048758a4b301bc1bb867506e9495e3b692558fd21bba929c3770af315e42c18656a4a303140658034a49f06ec0de8656891719d4245806f07e60dda926c06f07e60dd2925c3f5078949263388504a48f0ff4069524581fe10e2921c64b0ca2123234ac66f0d2949061f78414a47f19bc349523d80d248ee074807aa47301a403d523784d618a291ac08d07e60ef2248c4910c9a122a915c08d064648aa919c3ed0a1301bc19083768a0b14240678504a4630fb420a522f80d203ac03d522d80d20fb41bb522b87a60fac1de522987da0dd2913c271047548960df8236a4470e942f047c9901a1f22910c6550c9a06540cb82d8901f2044407416b821205aa90fc42b085a00d28f5d1eb23ca15b489c521d837e09b40fc521b89d2108c2665219893a485290bc49f09422d9a90ac3650725) (ReplayFast.packedGroup 6 0x20de17886928e130ca41bb435b86b6504408688ed282e261c384864d0ce2113c497891708361264a0984408e130434a0b898700fe020c34982e1111a1c243a0873310c607341254709a61a232a1adc86311da5044086833506b61c2448b883712b6505c4c3941324ce110c497841d289a251241bc4a328261112384c335021a0d244b9870911191e4603f8083039e092a384c07f0106074c12587310e7e1f0c15086450a950d6e19a807f010a2404a0883cf0f221c24086808102fa20da1a8c35100420d6aa08d4252821513e1918352a897172ca0e54478e8a0a6aa12d417130e23b4a128917010a0204a23940f128a512c480944d125e106c24c9413088220dc089888ca827504c3cc544d8ce210bc27c93e109120ecc1d78376a897021403f8339079e1e2c3cb9267125e512627c851aa84b1144a1294478f6a504e4c686a52826260aa22c42908a1510e2148454a8830d2422a543f825e50f633c8492a87719e416c43258ca215642ab805b064a0d4aa1cc42708a150de1a4855ca86b4a0498654338cf204bc16c54318a6217baa17c3b709b950b633c812f096e1232a15c535006950960408085083210a4a1254298a6a14cc01a542788521372a12c4d31289508e042807f080a0f344805421822605f2a0fc26f24c150762988558a8370a3c17c5419837208e2a0ac08501065052a0bc6a3131949f61f7927ca82b14842f1541380fe1e3404283cd12021014a08c95b0d4e2632a07c41d09a54c161379304a81b1e34382540b810a0f8c3be5409803a0752a03c32106e94d469a8857086070bcc181540380ae076a82bd0570312500a82bd4071f52064482b5407831e062c0c98faea80b4f7c7d75403831a062c7fb540180c611943f8925702494ffe96386caa7fb05e404c53fb8a6e17ba9fcc0db0792010c04e53f7807a0e0c1b593f5a6b201da8cbd199233e0e348cb519987060e1c8cc53f39dfe15b477a53f18092028a9f7c195020205a29f6c4d702d54fae29b8626a7d30aa496953a981324ea40d253e781d24f960279238a7c7063c15792d2a7c310bc27c84dca73b0c84241939ca7bf05a40b6810909b9001e36692e7000d4f7614493db81a210429bec53f26f94f662c4858f0cad4f5e196832b0cad1c96041825b05e61c929eac80906a54f4e1f68376a7a31e3c3a153cf83360c229e6c32108f248a29e5c06b0336034a9e4c077278f4c7c04d52b7a58e4ada9e2c01b24714f0e2988556a783012c91c53bf84d618d414453bd81a2103a9ddc63908291c8e179825b0dea1c8c9dd801304654eee179818b02c14ec613493b0a773067c92353b78c52189c29b85f4a76b0c5c1b453b38c2a034a9d8c19f25854ebe07c8136a75b016c1a95381833601ac9c053ab834a026c9d4c6cd0e194d861fe9360a74f0b4c1658656a48f09dc923539f87f24e7a9d2c5310be94e8e37386cea74314dc2ce533783024cda9cfc48306f54e761fc8374a737067c287480b8d8a1b9c966880b00ed1b4e0708179007e1b4a9ccc28f05e94e5e77a85671df91b4e12086d2a72b048495881e8a727495400b539187da103a9c7c03306a94e362328124a71718ec20a5389887a04529b0c2770c514cc6090933102c54cfe92781dca6770fec28453398d761cea99ac3ef06f94c861fd80d2a5eb07540de85f4a5cb15541ab47a78f4e1f12003c099000e08c296ec0e70141494e19083549023039c1ec80a2901b0c841ab46d381321b4c118480b822a12640904809864e0c9432b42dd8e8e1cea16ac2d50c9e0b7236dc06d0db51ac60c686b09007036497247fb80de494a245c48b091908be041822e8ff3021499c47f784be4cfa3fac06725e91fc61f092dc8fdf01fc990411f8306047a3f6c06f26c11fae0c1933a8def01fc37b47e980ae075203bc06100ed05860408160813b01fc04e4231810608c20b1c08102c5059e040816686d7019c1b5409980fe02621d4c08507510da6033836886df019c1b7436d80ce0db20b2c08102c907a603281e8824b018c092412180c60482091c06302450e9e04283a6875702141d5409b80fe026a04fc07f013d08ce0418232875b02141d647d790061fd23e5c8030fad1e8e40187a28eef200c3bb474b90061d2a3e1c8030f951e2640687888e5f203439746b78ff61ada3d5c7fb0f551b9e3fd86e68a5b2024296477d90124cd2357c8090d5d1d86404877c8eaf1d843ab47458ec21d1239bc7610e6d1c863b087208e131d8438447b78f861eda3d3c7c30f4d1e6e3e1879a8f1f1f0c3c7477b8f861dea383c7c30e0d1f863f787e08fb31fbc3ec478d8fde1e323bcc7ef0ef11f363f787cc8d77204435d47db90221f6a3e9c8110fa51d7e3af87ec8f831d7c3e047bf8f7e1faa3dec7e90f791eb63f487ac8e231fa438846b390161aca3b1c80b0ec519263fc86488f8b1fdc32446bb8fe21922296c7c50a59005e35d80168d6f1adc00b46b38d66005a357c6af002d0c06179818b04b60c02960c0f500c64b029bfc18126fd4c561f69314a62301b4988528f8ce24a3a20bc08b082d49860459260a70f016c91c522980de48a29c2c0eb24610ef604683bc814f021c05341f180da07c21dfc08d077d0f0e04683c283f301b40fc41f580da07d20f9c06d03e507de03681f6846f022c11b4239811608e211dc08b047548960459224847b)) (q (ReplayFast.packedGroup 6 0x399278fc28d05390bf617882b905fa522a751c097074a3aa2747c4b3287139e630787bf0dbd23ee79781751c9122060bc8fa285fb0ad417e48299052057c47d481f8e7a4c1a17ec087011602241888ea305fa3e940438089048608fc73c42fd86160c4440f815f11020bf47474ea386160c4440f801b0056075478f815f20da220417ec2f305f9207e00d802b03aa030c0f880870116208c40f81cd1e3e42fc1798ea30482432a440c01b00560754188830b018607c4889814510ee22a48d688809e67073c749c5210a8d2486747822d01860304184892105f93a3e0458e931d1e05d40bb8f329d1f3a4c043808b1c9a05cc747506d810e022c74e817520d920be417883aa35b022c0e68f1f217e0bcc8578dbb040a432a85fd0bf1f7e0abc85451738a423c2e11685de90ef0234044887690673c2472181751e150ae646b82b5057220fc0af894b1166030c060808d010e0224271842922260c244d382ff1065444e014801b02353f7611683a51fba45ca847c3a521853f767ee82af2225412e2209035853a40263a2879c9f4b39dc12290349e3f021c04580891ce6405c120901890ef10a427142b9857221c417092ed112d0ae643888b3018600ac044874b03e20ae40e688968e97006c01581d4857340541578fa4856b030c0608877056a3c7c1848029018204dc08e80892012521c41f88b30522412c84782f70ea21d2c17e81391b1646b410482b8a35b199c4d3508f8052030409b808d02be252c9f0905392d21a9c4d3504b810e02248479044a0130bc4804883e8aef15dc32b500982760bf2791c0870112401c78e81791ce93c7e15a88770052030409b8f1f097a3c8a78fc877018200a409b82b51e3d3cde3f087529e3f3c7c791c8b305fe269a78fc2f1291d3c660e7895a9d27021c04580891cee40240bc8f1e93431aa435189a0924322bc17f8994910b254417f88a8905f057c4a342b58052030415a81370976526443b82b5027a050c417815f293e21d617382e910e920be01480c1056a04dc25d949720a50ad60608029026e525c43b80c320960ad44178309018200a409b9497115246b417ec08705fa20cea448f3702ee3a4a17ec0870112221215ac0c1005204dc825943910ee030c15a851b09ce0c24a4988a302be0bf441948a38d46210a17ec0870112057c17e892105fe2216791900c85fb057c20e84a7099e1ee43ab930111ed0ad60608029026e412ca1c8877056a208c451815f10650ad60608029026e50e408e808701120ad409f949902be20cc3558911110a129c0898e451a86525478c803901ae01dc17e93449067021c044949d1e510ad615a82fb1066528441582e7263d52860af82e7293f021c044900b1cf605e47904833811220cc488888502be044c1728f20856b198414886ab1066057c17b87510e960b9c15a549da02605e4741504b8182030c184904aa9371e6c220504b805203040868137292e21dc08e904b11522204a4a91ad85fe2542829c6ab1285412e01480c1027621dc09b801b2096208c0af811b10ea109c22782e9108e021c00d808b0056022473d9037012e090ca4e88a0a097047443b949b02be04ec43b8139016e0234043808b01120c4c17391ad2016412c73d90371b1241140c280d904b6018433f86ab20a206ac385940b277e414aa4ed01b06920772a4dc10d103e525417f8842a9331aac4195497811a02249b9531f894a46b237bc03900ee4c7c37b54958cc20a44172829d05ba0ad2451c8a3094a22b2a49c6a3116d46b60458089209a45b417991ac90ef21dc412548f8ce21a4aa46c6a911a121dea4680c1005204dca4388d7113e0b9ca478876a9231aac462487790ee006c015884903aa0734838548f810e006c015808910ee21240ea81cd1d4205d480d548da9160bc446b548b8d46236a791cf2302f239f2a44c17302ea394a74cc1771d31521e33884bd0d25423e76e8175211d521613681bf03e54abe99992af25a5520e1339478a90318f43218468a8ff0fe4284547d838a071c32b547b8106094436f5479836e07ca209c0ed082551de03281b10d5d51d61f1831b0ada0dbaa39c0f50ed551c647683c4a8df02141f0877ca8db087ca309134a8d7036c0708d26a8d3065c0b4546787f60deaa32c63907da1042a31c26524c15186a308dfb04124492a30c21d0406086c6ee545f8d52516e3518c5091fb01aca2d48e98a42152a46ec8e911ba0cf447e48e9867e0ce4474545d8f2e1f7a9fad3f506d1516e0378490a8b3094c12b8f62a8af132c1d354558bb60ea20b0c18901ea05828aed12122ba037c1f1876aa71301149c4460d8bb61832a29c08b04de034aa28d22b1cb11b961c6843d0dca01daa26c0f101ea3912372c6e502291dae031876aa84b016c01a54238cee195a118c251036608fc118541787ce158c1b5541381a202fc03dc07b03e550460ca8101026d503623892cf87f20dea384c3f30e1145d60c192cf024526361338288930f025c1e8940d02f9260e11685fd22e925ce262869692b7147c2a3492f8836125c22049178fa61f1a480c6730b961a42476c42f09bd1e2e07d816886b726344b989170d4a1a9c4c1895b282e261ca11840511da0d6c3c5890109721e5c19c9267125d25cea0b8987131a1a9c4ad84bf06b52516214844e919709c4930488d897e5112431c0e70825) (q (ReplayFast.packedGroup 6 0x1e827ecc5eb0bda165a7d7c31706fe0da27d3c021004e00b4019921f08a53c8e92883769e130fec1bb45f78a6e17da774c58728f13b76846820521093b16139934c9d0b02fc05e862a9cfb0c8c1de4e6f81e605dc0b14e6d84ae036c970499581fe10a408d498fa51a07c24c1c3a90c161efc3c249498996059a4a3c18901ea04924a1c18f01e24fa249ec0b9016e0c8c02c80349263136491a492584b207a2490c18f024924360c480f502e64cc246dc34f00ae1572468c3f70bce0cc41df48cb82b20e7427047b58fc21ed2464c7db0e7523160358069029d230e03681f30056034a45ec427116f19e432b48b3867a14842a248af8c7e190482548ad8a624e9446585ee913f0edc1ed48918f1e1f3a442c5590aae016ca2748818cf2122243dc4c1288921ce02a80a690b346fc7068383239121266e7912b070644b241dd10f225e176c89b483385ce079489a48298a4220962a38823a88e1f42235c4c30d2507760ee846b11ae52340ee846b11ae52440ee846b11ae227c17380c3005607c415c8849056a03040438405104a22f404b8e6d1d660abc1848edc88d7030c060830908d520762ed912688d7077444f881d0572214c23588230d2220a446688c510661ab446848339092006c01585cb119207640e781e5215a0aa48574829818a02dc2e484149047227c15a80c501860304338866f112222bc92488c3119a0c2446d882f119e18ac301885905524762235c2b910a6077444f82b5018a030c06088230d2619bc45788cd0612236c467862b0c0611aa411c4c303ba209444f82b910a60ad4014801b0236021c04488331101207626282b9056a030c060802900361a4c326830902a20c4c0aa93e7089e046a235cff91fe60a9c7ec41dd8572208c23581dd10a620742628693115e21a42ec82b5018a030c060866f10ca18ac18488730c060bfc7fc91b3055644f240ec2b910a60ad406180c101162074459883b045a0c2442182ff1051207615c885311520ad406280c30182022443d84c902be131434988af0612143c40e8885045a24c42778994910b022c0449037204a0a9c81c487b85722214456822d10f622ce43a88af811a022c32585f490f70234044887b128d2216442808d011221ea456c853056a030c060808b061220a68888fdb055645a20eec46b104620a415c82b5018a030c060808b10e220fc4568405133607744a5887720da0c244d386271306264a0eec871107e030c045802b0112057c0ee8993045a40dc7d382ab03e240920eec40510e2023400d808b005602249d2897b0bea14dc47989890b9a16a444b81dd03a6408a456c2b5018603040468087011602244828097115e08b44c993a5116622b44a548b392f6241406180c1010e00b400d8877123a0d6418489a7067e0bfc77448af856a030c060808701163b0c73482a906123b12456c15f1cc639ec15483091cf911ae41490530572521c23548a7839e1532235c46b12561a9c49e48818112021ca458f23293e0aac4408f089143249449584eb1279216e337869088d7116441182b9056a031406180c100560224450850708d619bc0fc8309105e207442c82ff110a057c4214859a35e3fdc155913888d70ae434984c308d520ae18d92b888d70ae44298459018a0304450850710460ad4044846b1056244448684e902be20768278faf055640ba235c2b50572208c450881d0d22214c349849508b20314060850708d620be417894309de25ba417c4e909da25423d0c633082911ae3368291056a030c060808710b211ac42d913305520c2489c446b883602dc046808b011211ac7d78fdf0f4208b412087f3105e3f9c28e93bf0bed216e06180c105560abc18491ae90b33b8c73782ab1d79214e061802b03e1207622c80c50182141c148808910b62074429885902be1074274904f099e3ebc154927891430314060808d01124dd42704891818a030404680890c9a14342724823904622b435388b6904720a445982b9056a0314060808d005a022441188910992057c45488a7114212fc349866f06fa22dc28784ef280a419422f905c914322a441188a1108d22a625c948e914322dc0af84c9018a0304043808b0112229c28784ef20763a141168097115e41b445048918572023404488a910f7138c3268875898a1a4a414d4930572444c3558921114621dc351887b12de1a8c3548087011220a44488405120e025ca4488751cf5224604680870036022c04489491122263c0af82e525ea39ec121901a90531a8c354808b011220a44a4889102be0b9481b4829880a20a4172889c9053021c0458089206e3b0c04b882890f71aa40458089045a525498f887b05ca40dc0af8829080a252243dc891080a21ea98fc94302be4d12490d1130d56228c351896f05720ad404680290036022c044931f09c619442fa811b12414c7e351931f12a2241c0af9496a63f1aa40458089080a41b44a4898f02be4c7aa4bc0c3010e00ac044809703e2522a836c08d01164e94043802d003641b24c1c2ff13055256043808b012e0b9c761548b9cf6398c1558e74a913057c4a853458116022498fc22d05ce40da3e2c7c525db1e6c21f4f358f361f12790c6130c750bf679a8f2102ea394215cc2f105720bf488951ada9361d0a889c6a310e541b61ab83da9f4b151c732c7cd0e8120ce419817302ee) (ReplayFast.packedGroup 6 0x41b68368ddc9eff032c05c80f7082a18e47bf8149210701b40348dcf03f637ba7bfc0cb017203dc20a863911163dfc84184a909462462841c06d00d237647edc1fb1bf13dfe06580b9081e1e8406480c7004e0064012878b014208dc7bf844f07b6194421485f107893dfe06580b9081e222c063806907a60d2422584e30ba6444c2858e389ea7175c2ea852f0ab903de7bf8f53029203da7eac081100503de35580f69ecb1dfc38a40f7819602e420a8fdb070e0e0c7b28f53111601b40128fd5130a03dc841856b8ad6454e2aa9402a1071e848fa4fd580da00942e294030ad715ac0ff82110c7244822b5d0b5040a18e486940f787ce17e4445881b070e0e0c06580b900da0d942b685690ad64504207863907a644848a98257112601b489080df00d63f5402f9083030645d48ae828d01ee4ce414e4fdb91163f6c905c4a920071a9c4d14fdb9eca032c05c806f00da452c20a8639040a467a7b2cf531efe222c7b290030292482c7ed91138952128c24e8935123219d4889520b819602e41c1838723e6484420783c707a63dcc905500387220e240a48fdb8196031c03792010a1a19d47ed4f659ea63dfc7b2900302920e44037806d041a452a801c88b0196031c05c806f0046481420790030952128c1c6891923de112c1e9850b02d2138a801c06f0292480a7b2cf531efe0e0c1c483871eca05248f94f65870e0e247a98f7f0292429c1c3888b1efe3d4c0a48389019602e420783d91e06035c1e9920b07be0214036915b00d63d9402f93bb06ca522c18591e89ecb05248014f539116032c05c806d1ea63d941c183891ec23e7c7c68415081e0f4c1e38f991ee6525c7d0856d2775525e0368f611eef18dc1028f749ee70c6c1ef80cb018e1584286850b08b21324a27836e9ecb3d4c037806d1eb6167e1068f948b37167c325859a9ea7032c05c8f53082a01b40378f5b1ec718e47aec2051ee13d4e1c18867819602e420784150c721e8403688671eb2260e1028f6e90cf0f1c31c862d07a60f644c1806d1eaa392c0368f631eba032401282370be63d4c12085db10cd260e4c182051eed260e4c182051ee5260e2b6826107ce0324012831b130617642ed8239040a3d927bfc0cb019202e4037806d004a525c7be8f57082a103c1c183890c5a0f1c7bd8f8507a61e847bf8f8707be0c6c130856d130617642ed82391ecd526ea4d8391070e471aa4dd1c30712474aa4bc06b00d20554a4b888b00de131c226949b293b52741c78383238d52768da83892379526e06580b9082a01b431c949507065272a4bc4b7292e0e241c180cb017201b420a949b0c724094972949da25608148c352e5804e00649725025a0464092a4dc06d0032009489a81ff03aa438aa4cc5551d41525e06580b9082a5256037806d225a08347ef8639238d4cc6063878aa2d745ac120918883c701fc01c809b0d9e1b2c966877d03c64b4a74bc17926613a06740901102ee3a5a740c17902e63a02a49c6470c8211a2a48c5c50cea3fcaa46c3b70bdd522e157825f22e9522622c850ca89f4d1c1d35447888e131aa02c31b074d4fde0c49472a7d7031c0119290a7d3107421f87930f5e4bc426753bb8d5626129d1d34d1a8a34840ba8d42a69b4d3469381771afd4d360bc81731a494d160e9854ca663026c9d18114a63f09841298e0d0c6a37ba817c33d083640bc9434ff980de01a42da83651c5924564ac89151ff14bd620d92869fff032c063850c926724cc2e48ffea57319cc93cc2ed0d2149be22f8fbca4a30c5c9fb521380de01b40348dd5237f42cc108911ca3674ce414d51af853a39942a2516983f607fc6fc513d9046256a89cc06f00d238f42b68e289fb7032c063806f00d614347ed850aa24f0a340e8851f12b619ac953511380de01ac213848ea223032c06386710a1943be06580b924e61052445c2f11115245645581e512b122962ce93eb0b3d222e445806f00da01ac0348915092243bc71c8e091af2376c71582ab08be22943398692a1df222c48a90ef0d2e032c05c806d0412086c9dd9122a1df01ac037849100da47448e28fef2266117c349866f0ce63ffe49681e511493f6e217848e922b032c063948f0a1923ae03580691af20abc70b48b5916a48142b29206916b159c2b69212911712f445a868d0196031c03680690a1a23ac44591331bb618e410d9122911722d444580c70196143447585cb0ac21a3403787a10c7224548e284c31fb524562b0856d09863f6c8ec48eb819602e420a488b916a032c06380b9098612f42868415004e006401285c90b9623ac48a897106ae0cf40ed888b03a243ba45ac2f122223ffc45586a711693ffe06380cb097a14347ff86910cde44e48898365224d44e649c86a7124d449e4c586a712b1444e47a86a711cd3ffe037806d00d647147ff82ab229944463398690a0db07ec6fd50659b36081c6cf505d841a087c83d503b9eea35341068f54a0734024986502fa4de10fa812c06d00d2373c88c82112159408e10281ff21913fe6037806d0b6a0d948a74ff380de01b47f3c52f0b393f7e03780691c0608148c44fdb804e00641ab80691fb63f7c48a8971067a080c1048df29fbf01a47ef856d040608246fe4fdf80de01a410182091be93f6e037806911d6080c1048dfd0ada37d23d3c6690f4e4a1a3d0c0cb0172)))) (q (q (ReplayFast.packedGroup 6 0x104403f806b00d2017c7188d7b1b5e117c0c180d91bf618dc720826107ce15b47c54dfb80d236bc06c806b1af6117c06380231bf63f6c6f6824110aa13e4948922b1f2d3f6e0648025046d38c605c80cb082200640138355004a454c31c86330b8a172c71889850d46262a718c0690ada37f40fd8dc89c4b01bc0348fef0c7218cc7ed8e311c3615b47124e3180de01a41bf8e311be93fbe03780691c4738b41bf8e229fb701bc03486390c663f6c6f9837f1be93f6e047807f00de01ac034805f04a651ac7188e1b1ae23694712845f03060f9c7c5c76b241600541b74e3180d2023ca35806f00d600941bf80431ae6369c0c18e31275209143f48dbe9c63031c0378069004600640ba811b1b1e4fb4227475f8172032c208862d018e01bc036806b00d2017c0138e291aee37646d58183102e34e403f80d91f16387c18b83811c7618e43198df9227238f412983e725c21b6437092df0efe1d7c1b7860b08b2176428783bf099238c41e483a69f1701a405c80cb082201b46ec80251f1638ec8a986391fb6370a7c5c5a31f1601b403482071bb1205e00c80a68fef16c418f88f90fee205a7cfc0b90032028240bcf93080a01bc0348f9f1c52387c1c088171c753e7e7c9840500de01a47cf8e1b0716205c7164fa183f637d27cfc06906fe0e14711881785e23d4a3fbc0f7063e23e41e383d307b21fdc40b4f7780de01a47bb4f9780da01ac03483851af637746d78e351b2a117c1298183010a0f7ca3948179f16205c7c9c0250fd13e2e037806906223dde6fd8df5070a37e23fbc3d907a60f1c18f88f901ee031c037806d00d601a40129153102e0c2c188878b1be237d46e68df91b3e35ac6fb8d2f1b0e117c1ef80d90fed205e79f806928d60324037806b00be009411b88171eee3e2c7c98dbf1aca36646e081831f220f7c95a4f9380da01ac0348041013a1b4438881fb1b36359c7c8c18303553e2e036806904a609446e54f7780d201b46948f7383f634aa79fc0c900d2009411b89711a5208fc6964db58ef20e6a4b8c241048a36d2489c2431bc123e62d8831f00d225c428c81491c11237646e88f90676244a795d4810add25c62d8831f12e20e0c03785191e5525c62d8831f0a3225c40a4909492e301bc4b88f2b829247124b8c4c112e135668f0830f233525c64b88149237525c606e806d00d6017c013801906a60f1c1e983d902924cc482791331fde473477180f5031235624acce0b070238022d8c0f711162594239c6a312d50c7e034806f063e3e4c035847301ee0c7c2d8806900de35540368f5b019602e47b184148b6301a40378d551f26032c06380b91f2a0e447c885191116259420a85b10b7225644a994910a190c7e07b80cb017201b418f838307120e1c4b88f9d1f1a3d847cf8519082a103c1e383d31f323dcc4ac856d1e2b3ddc7d04971863e0e0c433831f07060e1c4b8806d00d6017c7cd8f5f1e2a3e2c79f911307a63e5c79593eb09ba111c97281ff1e99444e01380191fff13041a94f9781ea060c06e83c707a60f647cb8e5d1ab30f7c6a8c17503c525c6034806b08e714640a7431f80d2353c6ad847312e2222c33884b91ab21a3c1bf831d063e354a4b8c47300d201b46a480f7019602e46a8896512e235742b385b9082a2564a48895292e311cc4b88d5180d601a44bbc4bb029d25c622c80692716351218fc06900be009c00c84f91d1e48ac97283531a8a355c6a383c707b24fac04283df1a4247d46a1431d80d201b46a4825f04a60ac66a8830f1a990ab62b6826125c24b7c1b78015063e0c7497782b1055a1a1c35d87fc88e701a46ad806b029e14640348fff1ab503de06580c7017201bc036806b00d2017c28880f71116444c4bb8d551a82356c6ac8415081e0f1c6a2818308e6131c28384c9085211541e983d90692355c690808507be0c6c4b883a701b218e43d087871a9a5164370447380d235640368d491ab601bc6aa85111116009c00c8459096e11cc9c58d5d0702159c6a983571fe64eea9c5c06b00d235040c180cb017210540368d4900de355402f86390f4235346af945901c20f9c2b6920b06de004400a876aa4171db496f925525c20034090497180d201b46a4806f1aaa35747b9856712e226124bbd1130a2203dc037806912ee380c034806f029238a2889c5111116482a4bbc88b241625da7bfc7410e3e08924bbc88b01ee444c7bf8069019602e420a938b1c1618e46f780e100da373c3d08e0d0ada0f9c98f806b1ada060c70480c700be25dc35587cf10361dec1cd831725c24b7ca44836e9eff03dc44580cb017201b403481491c7237647bf840f0702159c1e38e1f07a638c47b993ba9eff3dfc07b80691b86032c05c841500da37644458019004a38ec3d081db227217149dd4977911603dc8898f7f019602e4036806b00d2017c6e78d6d082a060c316938b0d56382c40d87a10c724c7c7068def07ce15b407086df27761efc2e2860b1d2625da9c5c0cb017201a407b84151c0e01b46e7888b004e00641c085671c021134263835729224eea889c0691b4205246d54f7f81ee032c05c806d00d210547bf91130c6e41b41c282012715500e2978558a71701b40348dd90292373a889c06d00d2444c1888dcf0402382a8fac041100525c62d885b912e14576328864b091d444e06580b92715) (q (ReplayFast.packedGroup 6 0x461a433c0cb017201b47ac84110c72260a2b5c38907060ac4156806f293a05247c643d787ae0d4a158c2ad004e00641588353019602e41ebc4c1081d0ac64ce82ad02920ac218ec06b00d2061c0c88d62856303dc2b5899d00da0f5c43382b1063a0e247b0820506223dd218ec191078e0f9406580c900da01a402f8d49063a35741e983d9080a159c6ab8d211a8a1fc418d80d90ed24b7c3bf92e1075209842ec86271abd0ac607b856b055a26741eb886708ca14441f280690d1a38f418e83d9080a34846a280d911fa265c49a82b11d1e4b946a34e3d855a267471e83d69e1f08147274e3d8d1a0c4420285d70aaa38f40368f0d840a08447a14e3d80da3d54712c1ff1e8d219e035886706223c3a433c06b00d2350403682051e190f5e034856b066a03dc03583d708ca35041c488671e2d0f5e07b856b066a0f5c1c4886707ae0f1c1f280cb017201b40358f611e2e0f4c1ec841503223e6472f831b1c4a51d478a4e2581ae02140368f610192017c012876925be1dfc97083a904b2176411c8f6c87af01a41e383e500da01ac02f8d411a920c741e983d90322355c690831b07ae35742b387f10ed21dfc1d384c909964fac6a143d7819602e420a806900da352402f87a10c72357c6a6947525be39b218ec07f010a34841eb8d56856301a40368d4903620c740358d410322017c97086e10e2e1f0427a8e2503d207ec15782b09c4b18b406580c900d215842ff86291abd167e037806b0ca2192c249456b933a0ab407b859f029201bc01380191e763ffc034806f1aaa01ac789819100da3d6c27380c700be0f1c1e983d91f1e395c1f0856b27be3c9a2b5c0dd0ad5167e156899d029201a40378d5500da3d6c06580b9082a08147b886390b3d267607b806f00d6009c00c899d06a60f1c1e983d91c4a3df47f691c11dbe06441f08e3c9eef1e743a282a29c7b01a40378e0301ae01b4896806b1fda017c84893310ad64122712c027003226741a983d300d20ab407b84e700d638946a78d6d1c0a119471e93310976362427084cb124538f6034802700320d4c1e98e05078e032c05c84151c7a382c9728639210636e271ec31b00d201ac6b6806d1b9e0f9402f85670fe21da43bf83a709964cc46c44e2581ee0f940138019133a0d4c1ec82ad019602e4036806b071238f47f891351dca064423280d71c4a10547bb8205231d3dde036913500d63fc4013801906a60f4c8e7805f0c6e476c130920b28e938f64ce82ad01ee01b403592e51c7a38942328fcf03fe3f0a71ec0cb0172105431c90249c4b009c00c83531b57101425d84c51aa323f449a499d855a1134499c06b00d2053247ec6a30d52267240cc8191c060e348da4819870e0dfc700456b81ea3542156c2ad01ee3ddc40c8f8b09ce23f4037806d126636ac71284e711fa24cc06580b9082a0e0c4338e3d040a01b4012856b228138f6037806d004a15ac8cb4e2589ce23f4499806d1c7a0e247124e3d89ce23f4499806f00da36ae8cf8205229524ce0378391070e36ac49389330a26428a6d5c38700de01b4035845d1fc608147e9493380de01b449389330a26420240cc2ad1eee01b440c892da26208148c6481980de01b41c38fdf22590ab6035806902aa3ddc07b84e711fa01b40348fef055a206422d8f93124e24cc2898d9a903301bc03580691f2d0ab627388fd00de01b403580691bf238a46bb8dd907ca064423282ad040e38ea156c81900d201b46ec806b1aee01bc714805f0b461e8471e91391b5624b407090ef055a24d27f7cf8b01ed3f6e1c2838b1c353e2e273851a9267032c05c8415124e18b4254893505de24ca7bbc0f709ce032c05c806f1f160c447bb949a9f170c447c54f979ae6369c22e8513124d3e4e034845b070a249c2898dae9f17139c06580b900de01a47018e07070a382c7bbc63926d538c6035806902a923e647c91ed072247ba47cc38d071e480a3afc38307120e1c8f940f791f203dc0358069063f0c440aa40f791f203dc3af8387070601b418f9141040a466218fc8f901ee1d7c1c3838900da0c7c712d15b040a46a218fc31f11f203dc3af838700da0094712912122a607fc8694e25863e23e407b875f070e01b40128e2522a6084485a4e25840a03da6fdc1d311ff0a8c41ace650a991d7e07b88f900de1d7c18f806d229600940ff87e921ed1d7e47c806b00d2055407b8391063e1d7c037806d229e07fc7c990fa8ebf03dc1c6831f11f21d7c47f806f00da20d401291530fed23fe31c806f00da00948cb911d22a621860ff90ce8ebf03dc1c688f900de1d7c4308311232d2186037806d106b081489f475f8172032c208875f063d1fde13d820524251d7e011801905e2046c2d8c3490bad03de47c806b00d205542d8831f11f2146c07b80cb017201bc03680690fee10443af8dfb0b460e146ea88171a6a389431b859b1c5e159447f8835012e2182712c06900de01b46ea85a3040e3dda6fdc75f00de01a46fd8e25102e34d41bf8d329c4b02e4065841100da01a401288171a5634f431c91531a5e07ec6944dfb8ebe02e406584110c5a01bc036806b00d2017c012807f1bf637546ee8d671b360dfc31c8633030603646e98dcd1bbe454c12b83e71b66091439c4dfb8ebe02e4065841100de01a40128e251bf638b48a986391f4236fa6fdc0b90196) (ReplayFast.packedGroup 6 0x3b4a374c18301ba00ec07880270032144428c84c11ada35641a983c705621ba449f93e31dd60c3c76c46e981ba1ba26acc18301e235626b6c511030603744c28d598dd224fc9f18d589aa303741568389070603dc01d88c5116235b426084bb098a3e7c46285190a22060c07b80f1055a01b46a88eb5228605e495b893e9aa3231428c8511030603dc156806d004e00641a983c7080a0ac475e84651aa135b60c180dd0076125407880cb017201b420783c71f3e35b41e98da11d7e45546d5c8551d2e0f7c18d86cf0d961b4496687610e2224fc9f483a69b43032c05c840f07a60f1c20a818301ba00ec078806d0d1a1e8431c8e011b423ac442a8e970d9e10ec96684c708b21faa6d0c06d1bfe037401d8dab1b4138061f383df22ad37fe03f80851d7136ae064806d004e0064012825704a23b0488b8e97087608e4a1883569b43037401d806d00be1b64366885511fa084474d4d6d819602e420783c7082a01b402f91451d6a1e8431c807f10aa451c88d86cb07ce095c3be4d5f8872195a6a2c17902e63a0a699c3d51a65231607b810d1189265e1ea80a29317193432a82de83cf00fc03f80f10306215406c86cf0d964b3435b877d03ce4b4a4c2c0191021256606480b9255124fe0c88465024124561e9922b288a0d4a47ec019004a15540ed47f7848a0262156c2ad0fee01bc036908110ba07fc83a48dd88760452458c0f7021a24ca3fbc06f00d61fdc0c181851fda0c2c7fa481782f2068a3fbc0cb0172205c20a82ad292a217418887f700de23f240bc0b90032205c05082ad01ee037401d870d0d9a01bc06580b91162237404d83c708225254188885d0fee23f6430921291bb01bc0368edf1d6e08141888ed49163031c037802302d23a0240bc511055a167e06e81aa855b01bc03480f71c06369c156859f01c20c446fa459f8a22205a156c06900de01ac6b980f7055a369c0c180f102421bac034806f1b4e032c05c840f0b3e00fc0228d3507b2386a2cfc3c70d9a01a4037859f10ab05e442a4867810606d4359485581b2026a40dc6e70df1205e034806f00d635cc0c180f100da375440b81a50e1e4b349f18854902f01bc03481790b3f3e7c69a42b182f24eaa156c2ad0a2201a4037806b1ae603dc08680cb004e00646d381830562231426084c50b3e10141a988171c3634d402288dd02f203642ab81a50a621c341df86cd1c4e0f2404d459f80de01a471685c300de01a471685c1132d0ac607b806900d60434158859f029d1dce01f80d91d2d167e034806f1c0623f4175806900de1a340358d7300da22c46ea42b181ee01a4037806b1ae60ab46d3851100da375470184050c7237d4433806900de01ac6b980b900be00640c180e1023e4b3438781a502f2028c69a42ad81ee01a4037806b1ae603c40368dd51c06032c05c805f055a38a46d38183082a0ac42cf85a30d1a1e8431c83991c5e37d43ba877304c2038439e879f0d56206c48a82a50d7a224c1f481fb29260a6a48ac06d00de01a46ea806b1ae622c64588867855e21561858e1090a3155c36ac65108a9167e034806f1c06032c05c84150562167c03780691c5a01b46ea85c31ff2081c4c28df50c6e166a2cfc06f00d238b40358d73055a38a4445868b09da167c7f98ff91315167e036806f00d2375400c80250ad7076c1008dbe856303dc034806f1c06043415889530ad616f4716456b80de01a40358d73055a38a470185a30d1a0e644b287790cbe201434342b1819602e4207806f00d201ac6b982ad1c521164063856b098e0d2422a84290a0e24fc1588e2a8ad71a3434582ef1fe62452158c4ef12d50ab622e849d0942222c4b240f780de01a407b82ad056215ac2cf86d51b5601a4428886700d20e0442a486780d601a40a48d411a8a11949c546d58196167c05c84150ad60ac407b806f00da01ac034805f1c06373c6b68e0107ca25640c88465062e1e8431c88591bde15b41b7877110ce37fa2cfc56b055a167c36a806902923512433c07f04a6036c37046d58b3e15ac0348da08b3f219c2b582b101ee01bc03481870b3e380c70083e512b20c5c6af86d51bff3e7c69846d58daa032c05c806900be008c03f80d900861b8498f825f082237fc1e3809b02ea51a46c44d5f80d201bc701806b1ada11941f280cb01921dc41b785610ada357c706459f8ad60ab403780690b3e36ae0a48d548b3f03dc15682b10ad6167a6afc6330c51167e03580691abe167c0a48d409abf01a41c088508b3f167c42ec019004a07522cfc46509ce006442e868d0b3e029c2028f5290bb01a442ac1491ab9167e2cf831100d205246a6459f80d23cfc2cf88518292354a2cfc8550b3e12cc2ae8851067a2172433c56b055a01b40348dcf029235222b5c2ad00de01b42b58867225a05247ad48678ad60ab403788671abe3df401180190982046a6afc06f02920c447ae4867819602e420a8867071e15ac1569495019602e420a806f02923d8c7ca499d8cea124a4c1c2450139219e2b582b1055a01bc8da81491f1115ae2b5838301ee0ac415680cb017201bc0368867130652748958d5f133a10526afc4651b55260e15682b1070601b40a48f590622260a6abc4f10f821bca433c06b1fd60524788456b855a0ac41c1856b10ce05242b583830562032c05c806d225610444cec2050c72))) (q (ReplayFast.packedGroup 6 0x29147cbc6a3148d3e4e5a586a316913e3e06681689f1b03ec08d4f8b8946129424b8c289f13323c3518c909eeb28bc7b6c6a314613d8e3518b2e9ebb01c4a364f4780b64dda79fc0d927511c960c5872483c703640f14edda0ba3b72736c07f1cd920ce2d988329e3303740d24f1783225002181c25b06051b4e12886d281c7021c07149838082260a47cc20920451d7e3af88f8929306344a44f1581da5192789c0ed25513c4601f93fc845f096c11747f987be1fe23fac25d0fe91fc603387f08fdf00e43f74d9d8382367218ec1990639219e0cc886690ab00fc42a4eeb85e211aa762c19b1d892636074898c8b4b16944ad411f80c6047a064c57b01913b4e17894869d8306649f64e9f84da48926d5c3eb078125866d589609d3314540d24e71804239ae1f583be9ccf0204041941a9c7b0ff413880d29c6f38dc6e0820521a138de0fd81ff1bed37ce1fc8471280d36ae353899e9b53074c1254da5836e07c2318c085010618c42f04da38b563c6236bc26703ed000e36b800300224fd26cec2bb03e935fe0db81f49adb4f5c9e94d638caa0b6a6acd3af02ad354607380a49a8b067c2854925836a249269bc057023534ce8e791db0bb645ba696c33f11d1349e6a28e9920252716334865f0cca345a4d4c6770a5e165a4c2c5bf0b5e311a4acc5c10b7e310247ecc49067631b2462cc97067e31aa071c06901c6491a458d2b10245218607193f090bb06e40ec48038852137a3fbc1990f151e8629d80348d7b0c8491446b38afe3c22311c5550c43016c0ec43d7a37e0814430431d87ea136428542b18a7a0ed42f742ad855a26a40e889b8855b07340e789c481ef06dc0fc40cb8c42034431140c98c96194494680b184ce07ca02fc8c5056202c415680f7019602e4035806901920cd41c18045070235ec20787a11afa0f9c7cf806900d601b46b389591ad6094c6b180e1078e0f5c02f8d2307b605e440186b31ac20c749f584d91af10326158806b00d202c415680f70196032405c806d00be009435e8d671ac60f5c6b8840f130a0f1c1e98d231aea00fc1ef831b10aa1b2c3b083a7075213242ec93eb1ac2200c12c82391ad11af61c486bd00d60e2403687f71fae07fc42e8fca8fef01ac036895911fa1fdc0ff82111f991fde036806b1f7a08147e046bd80d601b469342b1816222c415680f70d7a146403582b10fee06140c3830b1fed1fde0358fb903260c2c7da42b1871201ac03682b11f623eec4ac82051f650ac61c4838300da01ac15887f71a4f3f447fd8959040a3f823fbc06b00da26147388e6712b2081473542b181ba00ec288806b00da0ac41e3831110ba1fdc10282111f791fde1c1806b22263f8235ec069016201ac0368d67116221746b281fb062235aa359c06900d601b46b3805f12b235ac12986d90d9a1fdc42e8d6487af03240358069004a020c11b8d6883cf107421f41e3807e0ac2058c8c501ee22c415681e301621acc693833507ae0f1c188803f092a03c4036806903ce366c6eb818301b236aa0f3c08f00d2017c0f38d9f1b5251ac12983df0d7a06240c78d7f1b46008ca3446bd80be079c01f808f00fe03c403480230d7a356415786cd1b46026ca34934c83cf00fc03f80f1030603640f388549a4f03c406580c700da01a402f898507ae34dc6938d2b078e02141ef831b03060c4469780e104a638046ac845908ca1dfc69d83a711d7146426485068d6702c435988c486bf184c2cd41e78d9e1b349668d59024202cc1af81e690cf136494846b387a60f5a058c1e3118a22c407b82ad1aa234b4433830b01e201a402f88eb062e0e0435980b3016202b41f383e51ada34cc6d78db11b5a14643d04d338196031c05c8069004606ac0d1851102f205cc0b4840f07aa3492475c0f1019602e4036806900be374c6d28df304a6060c0708d6d0356068c28881791a66103a433c2ad118a078c6968d51116203dc078806d00d2017c71e8e3707be0c6c3598dd31b4a37cc7078253030603849ad46b381e201b4034805f008a23ac6cd8d9f1b46094c0c793e3055e1af4375946b0d66219c0d88d9d26563662475c04501e201b4034805f030623ac6f88dcd27c60abc12f86eb0d7a1acc43380d903623784697932b1b6d23ae0c1838101e2043406580c700da01a402f80e111d637746e8868d04aa38046b6845908ca06ac6ed8511098e510c28348eb81c2060c07880cb018e017c12986bd1c02116423288eb1d2f14642864e3780da01a402f8da91bae38746fb8e1303060e040708253055e38d46b681ab0d7a14441f387a11c6d38f618588b09c03060c070876a9b4307542ae4d2d80fe020c0648069004a3e7c11b8d2c9ab31bac6ac86d89adb1c3c38592cd0efa35661b081209aa30c4445846e9a4ae0dba0f1c1e3055a0e241c1806d0dd2421483f88fd20d62564108907a8dd322c418881e3055a1ba41028d5087af032c05c802700320f5a6a8c389211a07fc47e906e8dd3078c1568383040a42220f1c2ad070603dc46288b11aa208143748f9f019602e420783c7082a017c1028389070635640f1885d03fe43320f1c18301ba03c431c86371de247e40bc83e703c5356606580b9081e0f1c10283890076356437586cd10aa07fc1888edb11fa3a7a6acc0cb0172103c1e3805f040a03c43f593e306be0d840f383110616) (q (ReplayFast.packedGroup 6 0x1a9453d4c25998e12846284a85950a129c24d8a72950b2a142508a70982b3054253849b1849305660a84a118f9562e33a8598984f309c3528c2aab1320d414d55878cb6197c66355858cb619845de55838cf651f2ac0caaf03a62cfaabfc32106f155f61d28c5891e3017c478556b867e55aaabdc6a515e13fe62fd8ff8aaf32adc0e98b48aaef314c3528c4eaaeb0b8c86f55738cca199c5c955718fb21e92ab7c0bf0a1d55b62628836aad70cf46055567867a559aab4c33b2acf16f445343ff880e0ffc06955658c8e538a474c8e905351ed62ee87b509a1208e4118546aac719d432b87a18a721e82547c4ef151d55861a18454aabf016c1aa803303b155763b086caa3670a3417291b2a8d719bca35555b975655663528ba6aaaf4024221551baa361cea99cd339054155560e9954c9a5b444c69648e99cca23a2aa9c3ef0a0d3cd679a8442aa2f02d43de84f0a0bb4174a8b8d00aaa30a3433687d6aa9f1dec3e7554d83a22962aa5c5a310b551963379464aa9314842ef5547a6f60a8aaa2c1e50ae1550ea0795418f6a1772990c06f264154fe0198438aa7b16a44ad553b83a65242a9cc4b524e52b7e19e8adeaa6f4f5c1be5535867e079ca99d1130a9954c666986a3299d54be246848f07f2142aa96ccd30d4a333a825c28d083a412a8a1cc7519ca450ca858c50aa5709d44c755298aae016c0ea55278cd2549620d87c4aa47033c207552187ea0f02a8fc4310cad54769558768aa371ebc26754b3851a0734a595519874a4fa2a8bc5fb19ed54561fa83beaa270ce49335511885e5382a87c52f0ab554361759432aa1710741d284a3067210fc1e5878d0f31542600f803306a540961d29024a84714bca1155078cc219745c05505992212a460d55039752128c5b75501851a198415954fd96fa129c5b354fb87ea14327c5c0b7018a1052607d4fd1f16303ca7d54fdaa065404a7e550398f2323c2508c10aa03126c2538c1ea9ff0dd42cd54fd9872126465854fb98fe127460c54f98cb6198432e8bb6a9ef53dc59184e9162d53de27684eb161153d606880bf051146668cc83daa9e70f6ca78c0e7082953be1328238a55b045495681a4a9db0c8c1df54eb898653a61788696a9cf0e941e554e58b8e216a88dc4190c8e446c22a54e3839a0a6aa70c59d0b320fec1ba54dfa49e07528cdc423233553761988556a9b743ac2328fc4a22f109c88b54d988d21e8c3d948238c82208aa6bc0510141535633e9212a9a72eac2748b94a22f12d488b54d184ce18eaa67ccd10d4e339aa66c6770a76195aa65c4ef09d632c2a64c6a31399531e214844f288a0c8ca62c05906a9530e0868f1ea98314bc2e28556a97f19d432b54bd9f4a0a8aa5dc7df0f9615c2a5cc429296f016c02b8454a96b321c6d18a8691670cf445992eda5da1f3a812c339204933c63558cf0a9670b8c14d54b189460cf421f5401a8022732a57cc53295b1a9c61c54aba77647d2981c10d0545484e98186a3242552a63388656a94f10146d55035a06a1112a52c01f2621528e2e4866f29430bc4348549f95f21a8c57b549d851a19ac35d549b83ca42e2a4bcb370b522cfaa4ac65d1595524e29286031ff150ae2af8559069a50aaa48c28d0535522e73282a2a91312f43475481897a19c434751ada35a3c7aa39c2ef1201480e7b69202a8db0cf461c546b8b921a42a32c5c924f14b269648a58a8b30cec60d5407851a0b9414d54018d46272a9fec41b08814fd655d86a715454fb60c1876aa7d739ac6d0c033004236829f4c5250c0617729f1c097079d4eee3558f62a7531a8c59c538b8d462c1a9bbca350d4e28a29b4c6a314853db63558f6ca6b70a34150533198c61a9c63b531f9a1e1a9c67753098f1e0f3a6d0c33106463682972c3530ab94b4e73282a0a56b1f3c3e887450f364a0692382a0a4eb014c05352478c8e110a7c4cf89244b1a9c3558ca2a4271a9c67d520394921a9c51751f5969a1a9c5964f418e7a3e1a796cf2d1e8205d473051f38a5e17142ac51ef83a2256a8f6c33f24c9478619483f3077d47361e983eb089e10ac21483c4a37f0fac20a51a9817e0f128cfc6750b41466e27784cca3330fac1e25175811a113c228832326d1455e93b82f8a2ab455435286a3193d455665086a91945454e8a986a50d4e32328a9cca10d5a32428a3d14722a61a943518cfea2a7451c68086a91a05451e35386ad0d56347a8a2c6a519f9450e35386ad1a3544fe89f8b2b0d4a2cba89fc6a70d5a2d2a89cc02103b5446e086829ca22f19c424451138f361f3a877c7b509a5428e19883230aad425625d8488a12312942538c3682e306540b8508d83961572844c7ff0e7a1e5414e86470881420e2e3852f21053dde7bb8440a0ff13bc83f50838cde165a83fc365240d41762fe860319e5303e24f84a9181d413e2198656a04b1074a079275087d408e2778caca0271cfc3d94fff9ab205527fdd41b25024c1a7fcc3650add179629286030bc93fde19e92669feb1a9c5a34f8785ca3c7a7bccf791f0e1a7c7c14ff3948a044c64f4fef9fde1a943518d189fdf4c2468e4fed880a3f827f5c6a30d522d2a7f0cf931fbf1a943548b4c9faf2fdc3518bf499db33c43528cec9fa3018c8ba4fc385d60b527dccf7708893ece58386a316093ec6138863a9f3f06fc13682389f33) (ReplayFast.packedGroup 6 0xa5c4045689a5a64d12b43c3df07ce418ab42c04d03a95a0e0df826d03e15a061f9832906f959fe06494830ab959f61919514acf70fa43085679876e138ab3bc27503ed424e770909302f205d47c087f7209959d60898f1eace704bc0aa48238c7a208ab36d66d25924a2ab38c4b50d1d59be0f681d4acd759ac540566d8a720dc42ce566b8d462a0ab34c65109be138c1989514accf0fd41de47bb8caa193c24644f189e2058c95e87baaccb14dc2cc566387d618542f756618c2a17c2b2fc307062559761758312acb7016c8b2486387aa218ab1bd22b089d49de93b84ceaa6f132c81440478ada15948e340178632011c00b54db890211eca3e543da51a07d2284c5870a114f2601d80f302e603740b1963700ed4e366ce837d2a6e00cc16281f49f5f0f947d7531981d601a40cf86eca2230f7c18d8368a00703cc0c0816293470e341e493c8838f08ec11b81c70bdd25ae28981871e31259608088668dcb00ec372495f83224e3208fc85527fe047a4a9c0eb0a3256d249cc5310be115d60f2857492671e543ba4927a61a222e804892e80330094355802512a6222c4938025004600644af84c30235249e012893305c22592491c76d24aa048247ac05f11e9222e491888b004a1aac41b89a292471a9c012488b804a1aac445490f82be4c62473d2f300ed222e473890f11164444491864d124e137a491c025127213b4275892292cb017c47388e39116238c27688f492bf268c276893492a7222c8014927818e008c0b4490f8ce222ae45588e7a0060092455c6ab0049220e896847388ca44ca013c9170ae50096012805f11cd009601288ab05c6220a012c2e108e6259444584e712be01bc036806b004e00640128901250a19cc44181db12a60b6c0e888e70caa50f42618927121e0d5c19e94da92bf257c352896aacb31b542ae56578b2656ca181c18b0605594e338965281c7067c071498381b6260a788c0d91e2121d633982ef10e91ac604086b0a417018c9055655830657ba9fbc08127ed594e25c868eaca3044c986564f80b20d4ab26c4c108a1592e260851aac9317c474f85a0a05b364c80f81ff2059591e043808d07b55766044808d09c538ee3af8e1f2bb238ea099c133091e577c2465201a42248041c48e38ac8b4b24ae05643824e0b6ab20c64d0c9e042ab1fc533068e155ab1eccc918a61264651563b8abe15642998352ac73194c32582d8ac6f4af436156358b22195ab19c41d08854346298888521a158c61f5840eaa0719dc2ce54fda9fa540a216c429085a4a42b17c8810caa5792ad8d4cb2b623342b16c5352bed58ae2188332aa3f19e4a8f5591938a56428add1051c7607fc8ad562983aa06dc9455627845a091ab12c4f911d9588e8718ee5048645ba464c22d2b9223242ef562186ca3322b0fc745100e1a1ab0ec6332861586e1a3842b08a957e630985f0abeb06e4afa504f8cea413a868d5dd2bf13aa675490d10482430ab00d161217a09147615165811a5802765cecb22ca3b5c12190d2a18b09e40694ecba18a08fc1228ecaa18b3aac12090c4ac334b2445b5373a6e61384b0bc3ef0a195856292822d0bc554463269510ac27166cac5924cac23099411d48b7885e22daa7fd58b29fd568e6d083be9103568c440560f84ca09ac2f8560d8a6247cc30994630be1582e1328236ac1308b417a4e859d0a18eaadbc5310ab256dcb03c05b0aad3c862e28f20ac0b06e411e55298ca606eca9453cf82aa04bc9e753bd817a4ef2b01c197252155f61168ffaaa4702eca915409805e5022654cca92afa3302b00c323006957fe19195fd87d60ef2afdc3c30a660c8c2ae55f9a86214c4adf95f7803e00cc97255f581a208daaf9c1e5191157c6006877cabdf03c4090550b9946340c68e8c5318ee542c67355ed8d46567aaf5cb4514ad0cbe19783bcabab130422b54fda9fa12a4aea492d925a381aaf4c65109c555be05d956eabcf0b5c0a182deabcb04bc945943b2bc709cc0f954fba9f6138aaf0c2770c55577e1fc8376ab87570c55d55dd8a6250c42fa81b92b7d576e1dd9430abb30e0471455d7aa2a138aaeacb6116ce12945b755d38cee4b2432b55d18b663122ae7c7db0bbd4fb607893ecab9b07347fd4def9bde36e447c90acab97073411155c9839a4c1aae3c2db020a195aae2d18d21be08fc8b64b4595b608b45a255c39a3a08b460455c18cf2413aadfc5f50c2e08daadeca75094a29c2adbc5310bea4ca42ac52c9852656da52ad2c914a9204602a8810ab7729f455184a3151556e60ce8154ab5b2a9454d84e9152d37bead68deeab6f0a5401a55b587de103a8cad1951c32081489d55b384ea07ca8f4c40f07e218ea8c1d18323d20bcc833463f8c7e10faad8c4ed195156be601860317fd56b610881fb1b9d24e64b5894d09d224e2ad5ce0b231e081489a55a18cf210cc14a8656ab3f5684a82d59f2a094a2e33c928aab532f749838b06ab4f04bc16a55a58caa0b5aad1d43f098d540ea818b84ab43314c65184a31a05567e25384a5187556762538bc29bdf446447c8dee8007019c001559b826a50f2a30d461044208741058dccab3303f407f8656aae7196cab95597852a0b5aac6d58d223208346f75595851e0a345ab4725836a1c92ac9c1e519e9564632e8cbeab1f1a8c603558d840e087c6e74c7d94fe))))) (q (q (q (ReplayFast.packedGroup 6 0xbc44ff4161ad46113428d922b09b213e41e9969b0a220d8406c81ad0e1a1b3495e870f0d8a17342258059252a045c0aa82eb05e216440b083d32d360c8c1aa85310cae0a5ca3e924f0be2507431985d482c3036429b86570d7a0c4414b830b28fa4a349279031203236ec7de90af2152405417981608b235a8c22685cd252a055417882eb0a3648ac27c805906c219ec28d922b09b213e426483d32d36192c2ec851101b206b438686cd257a1c3c96686c50e160c4418586bd207e17c42be85910e4635ec8138fcd0302365607a81629af703646bd820d232a3fa49bc90409af737c46c393791ad51c8e3918205040e35ec70c931d1b291c8e82a8dcb1b061c8c6e850558072087c04c8241222940fe06c8e9f265240c480c8dbb1b6642d485983872d4d36ee1028dbb1aca4de46c050199f82432c80c9379215540c606c936f1b9237c46c38d6b26f237326e4d6a703fe0f5c1c3912091cf187c11a85f08b9b5a8c226851b089601641b080d9252a144403580f9033a06b4387870d25be1b14366813b0b9a02341e9922b06464594b4d84f90a7e4ebc964865705a60c4cb0792c28b9b113428d819d089617343c584e28b9b113428d819d01f201ac1f7844b00b2173418980ed2596239c6e4826b276d372618988e701da06749ce806b07de143c22c8485025e0ad4b459349006a493c20883c70692026c15680391b91239e0ce806b07de49ac0ee812f0a1d1736226851b033a03e49ce806b07de112c02c808f061a239c6a185cd20620c1413b8273275e5a2c22c8035249e40fc01c83d72d4e02641c38ecaa07f244c6e4cdc91b81244e020936f122602626e4cdb31b9251d46df50318a36067403583ef01a64f3cab745cd816e077409785cca05b51f411b501f8942197c2e182e90d0e4a24a71501d87ea39f20dfc1bf0b0207ca1b0c3612d453eb626492908b631a8c3548cc689630c9c1aa436189624a540ba8361089a146c186844b0fee0c2c0aa939d0b62361c6c48d8f203a239c7d68623041e36027d6cd891b0e4a341018d829a8751f420b48e7833e0b4c2428ffe8b6305d42d883872092086c81e45b182ea023cb52909286c312c40ba929506c20c4cb51844d0a360fbc3fb8d43115216c480e83ef02aa4e7447345b181da16c26a1c7f707de113407681750d7a05540ce8d5910ea239c2d8901c91cf03b482d8d8f072216c482f436186c2592a310c57b0cad0d86258817902ea4a5428c83611d1e114435e8ec11e4e350c1c38f2886c31fdc258929502ea0fbc188805908961464170805f0a2210ec3109031068e239c7d6901f281215641b0852f2465407e82285350ab24c8c92792591b1e40f4102902a9f5b10ec288929502ea12c428c83ef0622188481888e7027615547d6905b0a1240b27d6c17501b24a542888fad0e1e06ac7c88fa9830a3ea27d6c555068e144421d87ab1f5a48cc91491f308b212b435186a92d313eae157812291cf03641ae901d0aaa04ec7d5818303561c3c38987ab0d7e407c1c3845f1b0e36046c584ad048a239a80fcd93207e084480f436181de03e41b05045806a0bac15c503180b20b8402f80d906aa00cc0168031062a0c8c190969305e204ec1758fab2d16060c0d5870f25be3eb480e85d70ba618cc2b085852d0e40b422f836e8c43112c02c84b1252a05d41f783110a320b8402f840506860d24203862105e20bac0eb85d703ba00d480e904520620e4482d9259251a40b2818d04120be081492c928d206141162eb8d871b02084c6ca501da03a0e1c1c28d94a03b364c1c490668c431464288802f005203bc07c80fd0c420d841f79259246648a432b85370a0216242c6823d21890d8606c807f1f56018c0c181ab0e1e1c4496681211f5a117c1b09055207e095405a4fad9b1e4074108903c9f5735847d683871f551a0e22f84aa8b9b06741829695279512c6258867d01b24a540ba96a3089a146c3fb83ef0a2210ec2e696a70d8e1c443d681ab02fe06140c186832d5212ac22c96ab208a0c4c34280ed20b216c631c85b108215aae226851b0fee0fbc2258059022e055403593af05960b4c182850f2d2a202432b83ff006a14fcb3456a982ea023cb5490928d070c2c09d8fa88b9b12c406c929502ea5a8c226851b0fee0fbc02c85110876364c341818503561c3c38992df0f561afc25584592d5617346c38241048a36149948d808b9b19f418880ed1b121a146ca863908220d0c1a483d3245217346c88d8f0ac25ab618d83df06d55aae52696ab06220ba46c456ab9b0e239e12a86a905051a0e6c98d8b06161a0c6c444b181b24a540ba96a3089a146c3fb85110876239cb5484b10f561eb438786c703560614b538d8b061a361cb558a7d149a21d41718a5aad5709041228d85283e3602b54c0d91b2600e403b86c70e2206ac0c29055061a5a9610d903e91cf1fdc0ba808f2d4a424c09d88e6ad4b036425887ab0f5a1c3c3638f9103560614b52813b1b125a9e01c8076ad4b05541858fa891cf03646c98fad0072060c47381aaad474a54b4f56a18176033c208569f9d1e13040ab851b029e1144175819d2d3b041409b569b87d653b2b46c01d2d195a6655c809718e90bde14882f6ad2f06640b45695818a21dc287569380b600d41a38620ad230b3c1618312ad1f154c310568d80620d52b45c0330062) (q (ReplayFast.packedGroup 6 0x4af46c388531a4a0bcc07a89489b0f1fc43b687bd24aa11941f2818f011602246c280f50996251c9ab82ff09ed214e2b087f125be0f940c78067018a030c03e808904b6572c97080db1b0e214c2cd86370d7d35be2b0808d0112384c6c595f91ade572c70b564582861a3aafcc66f0b4657e428c868eabf3023406280c101124dd2ae5c18901ea119449187f0ab4b19bc2d19278aaa325ec2de88f2aa8b1a9c4b454dba8ea25ea9abc08b011236146b48deb0fe24d5c4a454758b6e266a2b5c0c301820afc18442b98ad60ae40448d8f010e34d441f81751b4d0ae62d1866f0d220bbc15c456b8186006c01581f30ad637527bfcf7f053d50b621183a52aa21f7c2ee53cf822e04a425b81528dab0d2436a9436a78b00c421a93a189c65a5c26e538f811602349d240c9a90a03242f84cb98d4632e29bcc6a315e14a269448b04a6b31aac563531d8d462d2a956c0f103220482953c1b72cad4a2619f8af6a4e331543518c56a4474d242cc51b3964a073c5285195962e1a8c58a518f83a2073454e512585d6055a448c3d11122153288ac6a7177d43be322829aa197037403b50c582f20ab23d4c7670f5143063518a10a17f00cc1ab50afa6b24442854c6a3183515169538544a1271b3442a506d82262bda82fc11313fd416e5178113191d41663568c38a0ab19dc16f50458f6a0e94911864321dd1ed61d287b4a0830a3c81fc22d05f140c629b85f0a04f19acaa25019acee1b5c31d5017a26a3fc415791b0a02b4c3cae5500f81f6219a805c1d105c60a344144ff988e249327f4c01f271d3f9602880a69f7f0d242274f3dac8a00d2798c3fd07ea4fea794c42f065d3c9e1c9893303cd3c760f2829105653aa62d68ff89d2b3a448368dc69d233a4410281ff21a93a4685c8211224935ce030806300ce35ca71bc06101be094405a4e198d4e28aa6fbc4271be319e4097848e9bd303c40c192ac9ba3109ca164dc99d1e12cc6e0c059089d3606932841b24e135ee17f829105e934160978152949714dcafc43a394960e8c0bb900a94c3184c9fd4a4b82f20e8a511c17902e639d24f5c64d2b49277613981f093930fb41bd49b5939227744da918f03f644d24eec9dd0426080488c49dda192081c85649c99392087410b820b215527264da81fd041e44924dad0d52172080c8714985867615124b8c4bf0d1d20e641c817702e63a5241cce7f02f2403a296c52d1cad10962128e4a8d7f189c9d086288b9b48a401092388b83396c79481751e79164679281751e7114b679d81751e4d109678e81751e610e8e74881731cf50e860fd8e4a863f19bcab64095863e02521cfc01d24710d860e681cf166d0c9e1938ac9039a2982193c1d1039e292a18fc5b30b7616fc6824283809a537a04ac09502c3313c2de8d0a812b17044c2404185c62efa003c0eb278900161028ebe8003372406c929506c25a8c2e68511035a1c3c38686cd02c21644002844d0a361c2c36287f700820c7c38986bf000e093c04a809f013200e400081811b01027e0478ecb013e36dc1c390ce813f09044b883872181025622680d92646075c2aa815505e20c2c6bd40079b92036494a83612d46173428881ad0e1e4b3438686cd02c21644002844d0a361c2c36287f700820c7c22584e30e261afc6f88313000e0b8402f809f012a4c8c6f4409f80b217d4193853f022e411204ac0d9013e02541e3839e812b036404f831305c2017c966844d00b2045c17582f105060d548228541035e0252141c0d9006607c480c82831ba1027e04f8099136a26ec01c83a51b8102560478ecb1d5202541cfc09b007225c46db4095a5be01fc04a83a1144627ac512822d07460e7c250836f21810e861d283a1107229044ee89c90a5a1adc3308425236537c61858154800f158436680d90626244c0038de983ae15541788d7b9af60a0c6f882051bd237941c28dec9be341546e54d7b9af6447489283891b990a0e120825105061aa44df491383ee07cc162928c800f1b3406c90191ba20904128809f136a001c48983a51c6d374680b8fbf217e4b026e4c0d9252a0d84b5185cd0a2206b4387870d0d9a0014226851b0d8a1fdc18f805902aa0c2c81f491381b201fc80a90b30302019c1b1877c800301fc00080390efa36fc1ef8dc0863f113418f4041863e010404c936f00fe37446e489131b0e37dc6fa8e9f01ea0c6ca3b8dcc9b93090c0e5808f1b923a7c765838722c537467f28d6b070e3f8a451c039013101be6e3838721f5001600283212d46113428d83ef24b2112c919805901b20d8428881ad0e1a1b3401c809b078e0d54297959901321af403785cd252a023c0aa956d062237446f88035114620fa6f8d4db249e3b2a6e8c32107de496491983c706aa1af422c806f035a1c3c3d5843b095a228c01a924f23e6364e35186a9148d0016b51844d0d7a1164288836101b206b438787ab259a173494a843b000a02244218d930d4612b2002d6a3089a146c35e84f90a0214441b080d9035a1c34366870f259a173422592950e46045c35e832107de4964037805901b200d46e8818300093746190806f00b200d435e83ef24b2536c9278d6502aa0c44489400588b2048400280f50132536c9278d85048636026c9cd771b26060c6ddc0f502411c8e07d92908b230d8499783610b9a5a8c226929502aa) (ReplayFast.packedGroup 6 0x8447244e1d827e050c69083871cb5385e06e8e469c274e0c724813f03fa39426f5c13f1ca1379e9168ddf804248ba6eec56d062e0f9c1b7457da86a4c2a2bbc57d0aed374e3c584509b973e246d7d4ab0226480a17ec3a305f936b67a58f69047e3dba6c8c47708de195a6c6c47b09024a326c5d3f51b0f1a8c6c2c6ab1549360e24386569af34b24a1d4d77826a19e4246456b884615aa0e1c033038657dc1ac4d7580420dda6b8c0f125b535be02d83588def035c37b4d6980b2046a306c25d0c19358630996649abb1dac9058d41802a0da2695cd2b21c644d40ff8e0a9a5734ac10682011b7134ae85682191b9d349e69390b9044236ca693c215042e3772002c0051a4e34bc1038d2a9a4f083410f8eb0800b3b6c0028d3c9a475184ac695aa93533b748328dae930354a40eb497f829623ea2dcc5b9294123ce81d88f31aba08147b04971820e05a2479c8f3040e352247dce9512fe20ac4b88e9512fe20ac6db45b98b7223ea4bfce95042608641008dcc92e3081c6d9492bac1e244630b863a91f719c432683ef24921434a9181992cf1233626284bd0a09223e442835090bf007c85f45b98a3253a203ec8fb0b7207741758911271e01f400d808b005607548f9885f1302223c46681cd05d208b485e49118b6601f2485c427297d23ee4d0807c893f127c24d84a51255127e485849f122116e603e86a30b7225fa47bc1131e59233e116808d010e022c04480971d9239dc1d2815f119d170669385c08b7301f42dc88f690cb0d24b23485f80fa16ec2d9885f23e621920edc01b0056076a2b5c3a52a82133203ec56b20a601f40168029003600ac79180c5005a01f41ba866f0b465222479c20d043e3d522b5c07d018a00b42d1856b2ca60dd22b5c56b080a2414438808b11e6292c4c9807d011a021c41f809711f6252c1d28ec9045a235a47dc0c5005a0224b12837491e701f4016801b005600a479145f7811a022c2fb48a58c9e194c2cb472dac4e08b4ae7872c905f025c1e8407d905e01f2450c8fb1e35214e745900502ee3cba417c5a325720772415c20d043e0864855478187be20aa03ec8d70f02264c03e82210432087c43896270e621cfc98388968f0b57249bd96268f03022c9c7897b0b5616dc4c48a4b133501f60ee85a3257201f44c485b511e51afe0bb8e8c80fb01f40ee85a30d7e26a23b7c1d523e51afe35f871d8e9647ca35fd38f018a030c313456b93361a944d34543a2d63b7a296ce810a590b061608d29047e34ba160c241048636da15cce490a86395203ec00703ba01f42d182b92572262215cc1dd0b460ae42d492b911e50ae695c897a8123372c2ed8dde80fb030c060807d012219dc18440918b46024415c807d0ad60b0215cc0c501862292048c76f0d7e024408e807d0572030c06085a30e3a1944249830924f214dc04689a71296264c49b84651c660e9448284052a891c762d1859d0e3a01f23b7c07d011a02242d184e30c9a19442ce871d8ad61a44aa842c18b461a44a6d40918ac20ae40468087005a006c04882c11a4635d435f84c910ee1c741ab8d708e3b0c6c1ef83810792513c1b546bf8582031406085a30a16143c45086750ede14644bd871d0d7d1dbe21384b3091d0b0603e80c5018200b400d85a3058211f423a95d90a1622844bd871d0d7e0d54227472982ea069238ec40528e91afe48e897b057200b400d8359120a0cfc47983851c3d0b0606280c1011a00a404481370a1e0b3caf49502812301f4046808b0112168c0488d851bce35a46f584cb0e390246048807d0186030435f8309011a0b041678e050416375a35fc5a300fa1c7415c80c100521afc1d28729026e19dc16082cf2a0614dc34889928e531ca438ec0c301820c2404680890cee0b0416795030ca21394348894a8d7f0ae418d83df00fa158406080290d7e1c741d3878125be1c5c1b7836b08b20e0409b82a5059e24946e9471d86360f7c2b080c10052022439481370f0a1c743b8836b070236342658e208e530c6c1ef85610186030404484590ede0dba35fc2b900fa158439484c900fa158415c80c3018200b400d808906aa1afc3b7c76f0e361e1418446bf86360f7c2b080c50186030401485a306de116409b867705820b3c2cd86bf080a20bc704820b1bb51e1615282cf124a360c2658dda8e530c6c1ef80c1005a00a400d83a70f024b7c38b836f06d611641c2813706ae0a941678877124a3764261894a8123158415c808d010e00b400d80891ac2348c6bc8d7509960f940c6831b01220e9c3c0878325be1bec1b7836b1cde116c1c08d411aee35c40b2c44d06ad02460468d75010e348c016801b02c901f615c8067011a021c03e802d0036022c04485a32aa219bcaa596451ade57e482b88531ac2348c6b48d791aea132c1f2831b01220e9c0b2c3c707920d546b8409184b6132c17987850f061e1c39486fb0dc225240b28091002608ba450c0c50182142cb29850e90a7168c33795a52a9659146b7818f0ac2019c046808700fa022c4298e331a7637ac1ef825b11424b7c97080d91b5922860468e3306360f7c016801b0b460dbc1b5845f0702480471084c306ad214e3378561011a00b400d83e508ca214c6c3836f062e38741ab887712e2445c4504d87811202346c880f50eda495449f48538ac2021c04487f10ed2))) (q (ReplayFast.packedGroup 6 0x3922091cddf07f2577c0918e4b0b0e397c03e807b01d64b5c9a48f1a9cdf08041038e492706393a091ce4707f20dd42418e4303061164aef856100d201ec0758fd11cc21acc7378e5f1ca601f415780d3024609c43788e4d254f1c6c4924fd1a69e391a004c07700120daa7b4c14b1ca1388625d84148dd302ec06692a8835f0f943748e5680f701ec72581af1a424b6472481fd03f64a9c72846e987d20f847308e5906521aca317c2051c9506be03d8e4b035e397c06682051e26393a27ac63708290db699e8414855351f411c41af80f605fe1068e4a8263038472340c78b0e07ca03dc17f0176033403d8e43033606747298e5d1c8e031c09881f71b4a392409f81411ca2396c31782170a26398472f83e90d3e4f942c38e5509ea395a098c07b0256390a03dc13100f6031a098c0cd03e2007c05d9239018d01ee03d81310b02161c7308e5707ce0a9496c8e490dd2394c71082eb1ca104c60f68e5f272a393c10996851c9101ee05d80cd00f503d61f38e60818f033469080c728f207dc7248f691fa2390a063c0f51cbe3484030817f017603342b085810b0e16147308e5707ce0aa4721819b032a06747298e451cba391c131869f0102037492886d90dbe395497387bf0c1e18b406381f12d0606bc726822f05020a2472740c7818e03040f68f69059a04c47978e48855303d472f85811cc2161c72b83e71a424e341b68e5d033e0aa29c6c0cd03e206dc7248fd19a42085472882111c9e0c3c154c2a91c8d0db672b84651cc215840bf82a502461bcc3b8836d06de01d4008801525b6098c1838e5281eb34840668219044239247288da505860afc72180f51c8d18be066812b027e36940fb8e511c92160431744f588b63ebc27a87bd0ed90db6232836c8553348472980cd1fa20a941548da51ca2392410892a78622393a7e8c0f51cbe348406e8e53019e03349538e49042208547278e5129b63984131944d1cae161c0f99485271a393422c8d8d010639741f48fd0a9b702ec9df544d82fe098c1f3945108ca39740cc8e45289a020496d5451a4163f4404192af802239341b7856129094a9e07a8e5f1a42037406681b71dd251e472b85610b0239841f392510c46395207acd2101ba394c0bf80cd018e030407a8e612a0608641108e491ca206dc6d29483254e0b1415d82a50ac2162c72b86570712536c72e81991c8a513496092af0de6495472a87710d8e3cbc03b843700120dac1ef9450aa0753a469040f59a4203d4a74c21f1c9d03d669080dd01ea39140cc8e5d07d253a4729817f019a031c0608061043208847248e51036e3694a6d9483054a0b1415d8e570b1a195c0848f2f1caa4ccc95795f10d81536e06e817f017603341c4846507ca000c13182551cc2393c31b828881eb53a469080f51cae0f9ca6d950281eb348407a94db836e536a07ac0f529d23484a8183e31cb2536c194817f019e0334063807d1a42369415292af1caa016c919916525921634ae08374aa0703d4040817f019a1b6aa74cd2104ba095c7268e4f28c6536e10c8e48a9970a940f842c7833e0b1a1bec3fb06f952960cd8136a9130afc1108e50a8eb09541319474a8f7094412e94759c9e398407683f126914e5607492391cbe0bac02693199c92085c72846e984e603ac7238183000e4a5491c93191caa007c72e831703e611942b086e90245388617d82e10c5e0c4c4c6c639131918be10b8e5e83d315841368e4d0106099c72782751cc2018c12780d1017a51ec74b877d0f7e4b7c38581e90c1e1844316862f0bb6397c72c85871cae0dbc18b8e21082107a606880cd0d3e39740d5c50d0a2206ac723401385e6059a007c18f00c60abc00692e125de1c5c00981e8801b00340079394a8c3093c13382691c96394c0da82af289f07a49588946a86b1b7c3ae82a505860c047218e4525b603bc0b454258306061472182cf1ca54ede9db80eb1a414ede2c082191cbd4dee139802f020e4dec32b95c10cea07e29bdc02f04e6162c0f95357861e39429a7c4591c86060c7d5d2951caa03ac91c92d71162392472b81fd03f637747288e4f0eda0c3c92a8fab1ca522c60268e4903f6393c7098e4303fa394472381830402397c0d880210d663984130830f27a648a4729856108b20abc45881e8a4f3161ca098376a49301a407480d2a4030e1c28c8e5aa2d703b47275125a456395288bc6a3299542fe0c282550ef942f60c2808304b602d43ad9065860240ee0b48e449d2f020c12d92e0857b0af40a18e51207634841ee812f0256419472b83e51d2e3972832c9c906ea19dc9eb82cd0412392a81dc1410579401612982591c9e4d3c72642c787e23a5a15ec2bd01d6449215ec12f025601ac8028d2102ae0b0c16382bd1c9640ec72b9057a7ae48a281dc3dd07be0f9c72c8e61011a034c1358f0ea00b04bc095806b07ba04fc72885cd1cae0f7c1f38e591cc20234069827504d6392c1018e4e9ed308540ff8e510586392a797c80928493cb605e80bf0c5106fe127825104a6095c7268e4b037e398278dce490426393a76fc0bf247138ce1f28e331cb93b7696c8e489d6309c41fb85eb077e00cc11c4e95a94a48e2746c1fb040a392496c8d209d030f4cb4d4e6f833e0fbc03480eb28a609dc9dc808d00fa397c31993b69c670f7c72c808d263138861e98e549c3f) (q (ReplayFast.packedGroup 6 0x393c0188377040a392c2c38303843e397a119c0091c8603bc018823304ce09a41328e4b1ca639341ba837708b215844908301a5622492119c02900f61fb20ecc267025300bca654105854a07d2032c6fd0eba0abc180400980120194730826b1c9e09d47258205040637ac6904065825200240808e450102041408180b30606393c1338e4b046607647098d21041a397c03285791cad0196725806507ce385c36c41d9846600241818e4f04ce392c03281011c8a04a404080b303b21b6470981a08467040472280090606393c1348e5304ca393417982671c9606d409480d1016603bc01892e7257a08cc0b385d90bb613241e28e5886073a3472583031a4200bc0818105043e086c72f8e51058607d41cfc5850c410c0e00480bd073d0a9e0fd8edc825304040948e44845f10241df41298302391a004c0091ca644940948e4a8343385c69041299d1a393c0098e131a41004e10493568013449472580650202391404080b301de00bc0c58009015a068437d801307ba0fec1fe83f70dc2395c72e8e590f0e132c4a4831b05e604a41d64013801244947258105020600a400985771cbe01ec103820d1c9e492469040138052008c03d80d303421bec00480ad020239140c591251c96041408180ef006200bc15385e7045e39642798239249639342648012845f00c400485e7045e395c05681011c8a0204059818b224a392c0328103020a00a4011807b01a60a9c3708787063618ac032807b0bb20eb426486090cae17a41814609890a143a2f3c009015a040472280810166062c8928e4b00ca00c408181050052008c03d80d3054e1b843c381a10df603bc0178e5d0bce3964265894905e6393411c85e90bb2195c1d6831b1cae121c1be45e79c8a13cc26f83c489e701942ec85eb06071c9472642a7854e39741f283e11cae39641be85e71b050a9e03d822f1cae0a9c1ef8e58854f18a4204840b11a2195c242850c845f120c1be41a18062040c0828009020239140c58081016644947258065015a02d4014802300f60f7406981a11cba4b0c0758e4f0357081469041a187ca395c9ec8f08815b008c014807b01aa4bfa004c1011c8a062c8928e4b016603bc0118029005e01ec730800901aa034c1f683ef07d6395c72e8e590ada1a7c26580ad0fce1e0cb3d87f90253176411c8e4c815b0fbc72e83eb1cb2132c05686fb0f7a058c27981a11c8d002673081ab0252040472280810166062c8928e4b00ca076436f87bf0e3600c40048e5d045e15b4153422f8d3e449472580b3005e59ec2ec82391c9a2494152822e8013449472581d900624cd472b80091ca207f474682091c92393c9c18d2080134494725856d00ca040472280810166062c97086c525be04fc70e80091a410766081810107d20f9c1f18e5d1cae396492f9680835739848928e4b00ca0404018856103b219d433b822f03560f9c153d2291cad06ae2ec85611cc239140c5808101661b7c05a87bf0e22184434f8e5d1e62062c03d81aa845f040472291251c9602cc01782391c9a0c0c1538e51027e34840ff94091c91076673081011c8a062c8928e4b00ca02040828103016603bc018801d005e195c29b852f047239340da82f30c1208bc11985db1cb21c5c05a86fb02ce07642648e492496073c72e869f17f91c5e081810100620fa41f38e5d1cae497c9144609810202cc077872725ce1bec36c816707ce0f8c2648e5724ba3962181c18b00ca0204179892516b21c6438b875b25c218241815125824e4e52802c58d0b2a195a059c24f005e401405981f084b303b40759502816702cc730937b1cae4e3480280ef005201ec1528295224a15842c5861d269e570408284371c86143c72e8f171cb217ac12c8e4ca24b4014127802f03e502ce9c69005049e00bc2fc80b327f607ca059d005049e00bc0f8938d04ba39342f682571c9e098c72985f926f6395c80280b30156093c017829505a2195c21b81f30ac2165c89280071a4144969289124a6f7401401793b7052a513472982cf26f6398412e84171c994dee018859306fa10cc9bd810aa89b0a549c690050062098c12d8e611c9a164c2f495c106f94ede802824f272b00bc0f8538da00a4e34730825d1f3e39329c6c3f1200a093c0118029005e01ec06982391c9a094412d8e4f1ca6492469081f30b024edc72f8e4929124a729a7c58b2c6940160118e4b04c2398403d83f120090966a3d82591c95179e1fb85e728e13eae13084650ada513a4c6c3e707c6395c72c808d0fd922c610a8e48800f03b403d8069000e3c6c7309239131a392c7d588b11cad3eae72383a11cba061c7098e4308ca3eaa78dc26b25fd39be18b83e706fe15841b587710d920dfc01e90cb1c8d0e861f780eb0742396c28c84151cde4b6431c8e491c9e083c7b443a1874239be7378e4f1cbe084e07592d704263922737c3ef1bbf03ac03d8e5f00fa4d246aece6f1c950e8607583ef0246395c723806900f60e84727800701a64d249d8826b1c96394c73081851c26390c22f8faa87434a5496c8e4901d60fbc0918e5700d201ec72a831706fe357472c808d01a60e841078e50874306fc72380e11c9204fc721818308be377c1f38e6104ea0e826efd20b06d135760918e571caa0dfc0df8e4701c202141ef8ddf1ca204fc721818308be35726efd2d9041e) (ReplayFast.packedGroup 6 0x99c03d80c71cbe01f43f640238712505a008c18728dd00360768f1a8013000c015801b005a023403e8e591cbe0f7c72b857f1e45000e03d8029004600c40918e5700ca391400183dd07ce0f941ef8e611cba396426c83bd063a0ffc13a826b1c96393c1d081aa8007003472e800900ca3914011800326da393a001c003001f3a3472540098022000c72581231cae002472180b3016202b4730856d001e042c72940b181a200440018e4b001a39740918e570012390c07780a90262393c1fd826b04ca04947308e4d0de215b495340ad8022000c72580091c8602cc077827704e2394c726818f055e4d72008c0031c96003472e81231cae0024721807b08b2117c72d80b10262004472780d10a320fec13582650a0e3984726856d124a3d9405640b18012390c11980b0821709a42c540b18012390c0018e4b01620aac728810b1ca6048c72b845f1cb615e410282a681631164058410b8012390c22c80031c960abc058c0b10012390c05980ef25b6003472e80651c8a008c014807b010a39641fa84d92ade034a058c00d1cba0194722807b01a202c40428e5909b2143a058c00909e6390a001ce470006003472e826d1c9a09d473080830166099c72781310012390c03182731ca6063c3708787015a1df438580d101de01ec3b5818f08b24cf428340ad80ca39140918e57099213643fc8e588007003472e801100ca39140918e570012390c05980ef004600a4017807b07de391c069818301d63484001845908be396c28c850709b2396404286da8007003472e80651c8a048c72b80091c8602cc077876b000602141c18e591caa13649154011804600a403d80d50dd90036017800d1c9602b413994cb001a392c05682730012390c0c881231cae11940328e450212041c05980ef005e257c379877101624bbc04180850022393472c836f0ac23e7c0fc85ed05a2195a058c02f021502b60068e4b005e394c05680b10262393c133810b821615840f940b19ca604a40918e5701de002472180ad12be1bcc3b892cd001a392c0c8846500ca39140838063016600bc9778e97002239341b7826d0ac202c40fc8e6128761a7c49d41298246395c07780091c8602b44af86f30ee24b340068e4b0322119403180b302524bbc74b92ae8253019472281090262393c13389130ac2042a056c00d1c9607647278131054a002472181910246395c23284e700ca3914084802f03ea07c44ce81e8801b0024721800d055e059c729400d9d1a393c0918e57015a39842b681290012390c0c88465016603bc085800d25dd059e7468e4f0012390c15593568253048c72b80091c8603bc13282691c9a394c157830112bd02b67468e4f0012390c0c881231cae119405980ef04d602b43b580b1805e020c0428e4d1cb217ac11c406582ce394c0948e4f00ca02c472581231cae09640b38e530252393c032807b036a0a9418441b5825206d2153c14b1a41059e0948e4f0162392c0048e43055e059a094c1291cc2008c014807b04d64d0c09483f11cc1096671981aa836b393c098858482cf019409880b11c961614011802900f60f7406980eb0355019609881291cc202c4725800902b2590472181890246395c077807b01a209dc1388e531c9a0abc17980650b0a059c1f284c91cba143c97e843325ed04a60588e4b0012390c12c81b51c9e04c415381291a420abc2bb8e52836b096406881231cae02c4725856d0012390c0c480ef00f609941348e4d1ca606d4a3082f3055e3eac22c845f0fea397472d8715257a23ac0b342598246395c0588e4b0ada0024721830f0262042c12c8e4e861f02c4725830f0b173a34727430f8012390c0588e4b025209661558e51055e0c3c72941298246162c72b410b8246395c0048e4301de008c014807b01aa034c1f783eb1cba3c5c72c40b1805e04a408581310162393a085c1590252042c01781050b0906861f785190a0d042e0918e570012008c014802f00f60f741f383e51cc2397413a81f901a60a540858437086655ba094c1590246395c0048023005200bc03d812904e606840f882a5052a042c21b84330b0a0f741f280d32ade39720d0c5610246395c0048e4301de008c014802f00f6035409880d31c9e0fbc1f593111cba39641528f16825304a472f82590262393c00381a084b3158472981291cbe15ec2c082590246395c730858b87ce16160048e4301020624279c0ef01664b6a12cc1231cae39841f380091c8606240408063016603bc018802f00f60a940ec8e4f026207c4b4186d90dc2034472692bd0ee20bcc0b384c90be20f1472c831b12920dbc9aa8e5c825305640918009004600a403d85a309e609d409483dd04b2034a094c009024605642d184f304ea02b42c58e430312020472b8063016603bc018801d004600a4017807b016a4954094895f128e397422c83fd0a1e10dcae981f089e7590445285970ca2042a119c1831c8d048e0048e43046613cc72582ab1ca20abc72981230af30c3c7274123824606aa2bbc2691e1d13ce0918d2109e608cc152802f0b0e4c44a748e5e824708cc15280091c8600c400e802f024648e405e80bf03e20dd492c8e4b086612341558f688027394c0098e4e87f700247218023005201ec1fd44f380624f4a1fdd3b101da394c9a482af1c9508ce1f6801d046648bc69042338466)))) (q (q (ReplayFast.packedGroup 6 0x2b82283c3e50a26116c1b487a9095513ce07986e489630f84a2b43fb810a1e021d0c4ff07da12421b5c5df1e6e0bd2198c557278614cc8cc40a380a2028a187d3d706f10c0e0e885bb29790c062dd8c4285a31aac63242c3ab62340a15fcd2b0416349a15ecd2b1a4e08240fe8dc6857300cc11b823d04e20ac2119c1d104660a8a157c53f01590a9e15382af1b3e07fc83d42af842207ec6cd42a7a0de3664102906a84ef0cc41e141d98d560764343426d8b96512c02d93c284b3298452592351fb107ae30b93b283b3076432d86410c7a334c0f58cd9164616ec0e882e9104908ce73285488427015c026815283d7196c591865b0cba3374119826d0cb6197c65584bb05d209643308ba10cba33742978951129a19642cb8c310b8607ac35491d319ca084ca6041eb8cb6197c655865d19ba30c41b889510cc22e844a684a703d6321402d842725924012136c65b0cba33748f9935e84b3196c32e8cdd0a5e197c655958b046717149af41eb894e07ac2138c8483d71254253844f1909076632d8b230bf2076432e8cdd0c2633840f582e923e6072c320863d05361d043f08a9b0bbe08b45f54213857607b410942198a021242109d5c11e5d07ae32d8b2319b20ba432085bb03d3074441441d98cb64d7a0dfc323078901960328edb1d5a08fc76741b5994e13b466641af8c9a195416c41aba7d21494a5d417fa86212c42f74167851e074c820822d1b5205dc1504131884e3efa094c4b72871048e0899039088903d61168d7a8173126c8f640b1833e1432056c3b70be901ee329864b05ad01b62fd85250e590196032916704864352032c2450482431a009c3d51ce2029a007c31928a90026065862907ee17d2003c3d50149000e00780071a42000c725825304be004a001c00f001202dc03d800328ea394a001c0071a42048c15f800311623942007c06d1c9e001c69082051c9601b4727800f000e348470f81b7001202f40038d2103e601b4727821f1cbe3ba42c080f51cad000e00480bd036e07cc33b80b9016e001c6908003057e0b247288f2f043639540328e4e801f002405c80b7000e3484001800f0162392c09182bf05920b44728821b042a393c72481b7015a019472a41238012001c690929f1c9208448b5400f801245ac00780071a42084410281231c9206dc7254123801202f40038d21040a07c4725400f9ca6003c0408e45000601ec0b4400f854a003c721818f001203540038d2100c24b84966800f1c86000c03d92c1207502b60db8f2e801f00240768e4f001e02b40978e4f001202f40038d211b4a387a056c0071a42000c03d813700da393c0588e4b058602b2058c58b00db03b4004c0b1001e02c40038d21060602c40038d210012395c2c3931527a60cb40368d7f2a3e3674056c21b1ca101b60038e1f1a4100260038d21015a02c40048d7f1c3d00260038d2100da09b472682731ca6002472340ad80da09d4730826d1c9a020c1398e53049e034405881eb024639640948e55062e02b2094c12514963a02091ce611c9a020c18d80ad8ac20f9c09880071a420184108821b1c9239443118e55070639bc1b58e5b25be050c970818f1c8501b603680b10262001c690806100f64b4472c80850246395c1ef831b043e084410d8e5f015a39247288e6128f24c9c6d282c305760b1412b85610af6394c7218657031e4b8496f836b06de1fc41c3838308b2397472d8e5524021a34a23412380da01ec1f680d3005a01f472f858727a502c672781231c96001c0588d20824b0f4c20841238246397c13392a8824701ec03e81250252392c036812307da395c2b1800d1cc104a6092807d00f615942b38e611cae09ac9904125800e3484092806d02fd049603e80071a42000c03d820d043208847258e491ca24d2494e81b7058a0f7415d8e171e5e39541f692511cad041694681f2800f001c72f8d5d020a39840038e5f00fa01a403d827501d64bfa082c0071cbe04142b085631bce395a085d239282635d2082c0071cbe041472b92951caa0e040858e5b07ce0c5c1b5876d0f5a03ac72392d705720e8472e845b0a2612bc3428e51027e1244611950f1841042e07580071cbe052c96b9318820b0fb40038e5f020a084c72741059bbe001e09281050b4602b4730800701d648e4010922924f2042a082c1bf0262168c0568e61000e390c72383a11cba0fa40c18e57245e119400f804f241639546ee83171c960dbc2b0810528a1001e09f8e5125b23924003820f1c9d04960038e4e824701ec9a5400981ba0a94030800300f6048c72790bd01da099c03d83dd131a4d240048e608247096c041942501ba0a940368061000601ec13d821f0422048c72f8e49286a06dc1ee8125035601dc0948e5500b6059a0d5c3dd00da000c01b803d1caa059e8b285091cb20f7c72b412987060e340d78e571cb639742c3940c824b000c03d86c10eb24192091ce4f054a04c40308071000601ec85e82bd0299042e7e88e4a816714c42ae40ad816603ac69080ad1c9e397c1f88633021618ba059c0ad1c9e397c1f8807b0166003a085c0bd0b0218a2063c3210d6502ce13a8581118502b672f80ad000e16046908e4b01630c441048e50815b397c31983f1246d019613380651cae07cc2b0807b015a39844c68e1724a102b6036807b0b02397c03e800c80cb) (q (ReplayFast.packedGroup 6 0xa5a2fbc0970005165608592d9009e0c842ca9239017e05140a58377217a0dd22cac3210b2a48b211fc23f1d41165679e8ccd009e042c96c80691dbe0c8483d85950b260dd421384b70d2a42f408b928d006a4594045808700fa17dc032884510d221c442382e51a6542f6a1c907ba8060d5a79ec04f24720c840278069016e02fc964837706ea07b42c68f3c89ab1e040898dba865f13541fa832e934326844cd506f949228942778a1c9aeb35d4658465b8cbe196a832c08300fe02147644f3daa3e3cf282ec6a51a1540ee13a81f0a07334ac229500d8d462812801c6a30d5231d27fac437086a00d27e8c5370cad3eee66386a319893ed61fe850e9f5f03fc69b4fab9a6e35a42ae43978f9a1de43ec8549072e07fc2b9446b85de19cc2354fa9965a1bf45fa4fa39f4606240c1818f20193e8e7d1818103163ed27d1cfa91f453e7e82e8cf89ed33a7c0ef82d6821749e42c38033021602f40f94e3d811638f27b2c0bd27b53d7605d80cf08293cde59784ef16153cd627584e918553cc699686869e5747e48bb85db23e13c7686d8201225538de71b92429e37129c2528a749e2f061c0c88fba9e1f073caa64ee9885e1232773c6a513bd011e8ed8047226922d645a915e9dbb29243528a449db733143528cc89d2f020c12892e09d2b03b420a47278e5a1c9a748c08300fe3b1a746cce1268e444273cd30f044d39c676087f708a139be089841b067e3cd2730c635127124ce24c926712660e4a4c2c5a90a3e261272fc3b727f539767df8651286d1e9e24e842309d21e9a72dc5d52839396624a81509caf109c25b844e9cab06640b64e53884e12dc2278c2d28fe3742728c427025212dc6168d2b0642113a29fd2c9006a14fc45e4e4f8a4a409a726c3f7077935de2808d769c974a54b394e499422129c5004e478062008408d4e459c2e0a8a721c229149538deaef915c9c6747cc29783472b32267270fc15f083a546c9864e1d82be107417b4e139c261c3a17bd27705ed37ae06192c91bd5385e56e89f302262f72709d2cd131937de9318d689bd719e495f8d789bbf109c2274ddd891a124433a87089b9312cca244bd981b2027256cc6530de107a614781e884bf10bc12f49ef867a048a476c55d016659a2245cbd913de044c56c425f8916137212dc25f04b6443a245c42f11da4fbc2454dbba0120a826cfc5310ab222144564d9b8672048a6ccc47527de23b2154c64f0caa0aa2081c1032949360e083816e88d3108c27784688cb7198432d8b949aeb1a8c6594d638d4e33226aed5730cda2efa6abd5b119cd34ae08b811900691ca60c087288ae3198c2b84d2783024f22306c3e30c190ece1d993c4905720ac7484d21810638da599c65116652ca61028b2899c30f7ca0244f581da13d2666c0e91d29239e29d88e6994f06f4b474c7d81ae5a9a616c4b71bed218e1f58862983b116c7d74b5982e6400a5a3c2eb2cbd2c4633e8b109687109c6e44b3b8372188a405c0f110152cd614a95c6966710d4a884b2984f63d72588c65b2b212bd6172950095d70a4ca664ae186420cac22a4acd983a30c42768c2c94e3355caf7499d80ae4a0a394c0d90e5126360c48dba91470904451412587d604924afc2710bd650624a8d625272125363268d629293064c34f8e78928f192c329830e927709cc0fb492faa9e4862492c4b50dda4a3a490c6712ce115d62da857491d716f433683650a3e07942b948d18cd63c72347c68f1fea2ca2458c1f3290614d42ac484d8cde420c7f3940304ea3692425c7330499162e1b2858a904b0fbc05d850c8aeb19b41b285748ff312fc22847f5897e21d4b4e93af08a11fce29794368913109c24447f18cde20da347c68f16861a945a3468fa6261a3c262851a8f7b12ec248468f8d1e4c4a3d4c34929811a3e34786712ad91a3e262927316222bac96787bd1666172c20187a90d1e19cc566927316760d9431582750fcf16d40f2914e8f7b2c443de840515e91ef69398b3b06ca16a428f8669130a1f1c3e9857303ca21d456647a98c760c4434b479f8f321f34ab447838b8e4ae23c0c11308891d762a38e650df91d6e672815f148d1d668b88ee704824642396c72d1a26180c68c472d8bfa17fc68847279a2e347c2fd8d1c89eb0fc427a448f8cea123a2b8c5250c0615c2392c1cd039e2cd238dc5f50bde09c4314416580b2059238cce8127c11c5ea048d368df714bca5f42b3949a1bec52d828d021a212c42682e30e2e1d0439d871f0fb21d1c63e862d0e32168c2e585c914ee29e40e8851f03ca19ac7bf8223204e15cc15b82b304aa037c1f3818f0e711c6638b87430f3604341788697290229cc26284c314ea24bc5384717949a1bec52d82e329851c562e585588df71bec53f46fd851e0a822d2d48b0b491bee43a86a714e91bce09e86f185b20b6c139810485e7443c17991288ddb109ca1c844f00b20d54190813b091d1b9617f8a6c842704bc94b8213259258a236dc2910fe51a16217942e8c5f074c3e4873d21de151a310c0ad0ca259e215fc2ef290d0af615f82bc8c2319f48a34609851e56222f6c0b3113e17a602992dc8bcf1604b3b45a78b4e44f22c5c6690f3e1f4c79541bf87ea06fa2c2c16902de066426e400f87c6003a2bdc08f048258022bcd3d706e915de01780332a1250ac1ab4509867e) (ReplayFast.packedGroup 6 0x19dc2978373298247cc02d834500fa490c175812f286637ac183840901a544e6019913887eb200c1fa933ca6af00cc11b45b38b76170c2d95355838e17ca9a4c1511c4205529a3c40f01da0c4a9a1c14d27ca115299ec4290b2f4e8407d84e286e718641b98596a66b10bc281959aa65b28d4555809718d10c063518300a44f489c0e453278852195a8c9d18b249545d6131825723250b3632a82cd092514ee6e09174868714ec228844f068634aa29dc42b231634ac1a584568a7314ec29c450d8a1a066427145398ca214e46958450a64b102c06953218806034a180c5c306014c665a193189b833704228531b968612cc98cc3551bbd4c560cf80d2a54f03ec0b7527ba54e4c32599cb33274149e614a96429eab1aa49924e6f824e00d2718c30701a536ee20d81131b761102436c43124f11ede96d867f18a62dbca5689ff1796314c62087b710da4bf4617486d85220bfc0af93010eaa1c1c0bd8c2909de108c93d417b9d1e12cc6ef810d02f51ede4ff829105fe30643db8c2f15de21b453e8f5505421cec3a6930127320564114822d2c4a312c3108a4b1cdd1ede148866702be107498087510eaa1f5c3db851f0a42503c6238e3118954c4e3a693989f0f1074aab930c8cff4c4c351867e900312cc6ef467fa5a24b6c33f931b179a28044008495263230ac74793151bbe04340bd87030e7e3e1c57853199402310c5e6964b25fa139c5788c3114fe057c211951b2a7520065008c43179a198426093191d1e4c546ef810d02f61c0c4009320a633310c615931925fa30c298cca01179a19840af8423264e0a443a787b10db60be4269851d0a4208a41ce85f5189905ee0bd800102f919fe98d8c1b1402310c98c8405181a0cfc5788a7f022619fc6fd5319983628043309319264f1ffc990c5bb0d0d3ba627c8ee8a6331cf4b3a8af0a62b05640af962518614c4e35182e716e14c46351931aa61f2b3427584ef183d4bfe7409426a5fb10a4b2584c11ce2138ca6383b7239930ce3538c32a5ef1a9c61b52efad06584a973c6a317994b6ea2f9576a5a31a8c5b852cb8d46310a964c61d0c3e034a961c22d22ad4b06a3e823c8ff74f5c3fd52bf832e200a958c39d0799169e14685a68b6716cc61e5157874a108c0af915709a54abe9868423254f057ca8d47db8f8e1f6caa4529f884e49e2941d18b08a149f60e681cf15cd416692182da9eab2bbc0e98a7c8b2b3d5482c40e581ca029200cc0190b2938f600c8e3c9feb00647fa5039803240e2728c0191ca114fe00c853e933b00644ce4d2b803234aa719c0191c6537ae00c8dea842700641094577803215da3d0c0190f4149e600c9562a4ef0064b3641eb803207aa935c01925a13cbe00c8f2ea4bf0064b2d400d803200326bcc0191af1492e00c95d2a4930064a14516580324592923c0192c310ffe00c83fea4870064964522d803250aa8bac01922e9487e00c92caa4170064a295201803249f28f8c019277147b600c93b0a3b7006496151b3803249aa069c01901a500d600c8034a317006490f50ef8fba1f52737cc0b1852311c4ff86690a3e39ba82fd3df09c1416682c8c4e9eab1aa48774ea99cca368a718c39d14c1389629b96489a9b033405d8289168d24d643a8c36923300bca9f48f582be025c0be48e382263eac00148d3869e236c22a4051814e21cc02884549157029c43980530165226660c956b1881224e00c937c90db417c60c41ad876e50bc270843702d1069e1a1844e81531494754406b862e0d02034c215041242da02fcf551c4a3532012c1ad0152069a00cc05f004a3b4c00c405f9156009644c802505c2238c4368e31092a017c48c806900d6053408684bb126a106c220879d0e8a234c44981cd0df9226601286a305d22262478c0970499238e2628e3080bf13047184025804a23c435188f4804b3b4c178806b00d200942628154804b017c4718024a24f16ac8934fcd83fe3f328bbc9a902f200128b8c4c9077945ae2648162a2cf491c14e4db7840636da872d0dd215a15b4872515da91a1944a17513d84223762892c7c70fa21d3439b874502cd43be3558c36a18f0cec44850bd86763d4604b8890914b229468385bd188d22962da85ab18811676329864f0caa1674a9588a4855317bc2fa8271205909be13782a89e6f1a8c5fb495985220a3c5634851a1921a348694847869221421cbc51f0b7a0e5a2cad5990896267216ec2dd056d09ce29a81b70ab1042e07593c104e648a407583730b26042c91c801b0b2a04b49a4863a8b2b09cc914884701d648e4085859325b2165431d815108e2164c0a884bb096e007c4ac950f2c16292ca558f3719e20ba40e885bb21c533c63518cf09e7b33ac1168bec9e6f4c7c90193f51f12074c0898f511e8a3d3434c95c29143463c8d9485390a62282794ca21142a13bc5184ccd8bb6462a429c85302f205cc739427384e607bc66680e905112c66a7b8f3716313b7e0978150999b3334710c04b245d33361398ccd059e211c0a880eb24520fb47104d339dca05e484b4ccd908e0c4a139c847199a0c4c139936503e1256625e8694908f042c0a5922f003e01e442382eb199a07c4068837508f64dac2c9863a82c305842dd89590b8630fa0b0c1610b6e2562646c3f31e524932434ccff21223232423d22f003a007c80288458576))) (q (ReplayFast.packedGroup 6 0x4a4a7edc50109fe46ca79cd11f274538ee33581e51e71388e19092588ebf38ec3af8fdb1c4521b629b886c91e745dc4794f39874a06aa792c52d27460e0c41c80031e7205d4792486da09e21b401a4f3b8e123c24a184f399e720e0c79d51618a6e242a6a3cd4703f635221abc03106ad452e5df86a7175145069658c40a27b184c53092ef149544863098e24a23f214c0ff8424a21b4934a339430a15759841de4f35ad06179c49c45638ac615942b391c88ac744b42b191369c7f02cc8b293a49bf3292c49c85d29b87475c71f820922bd23be0fe8dda801300242f848e5a49a15fca1848df84e208da449c5f10be6023444948cf919e45a46e1820521a5233e890913d216922ee02c8356909f4c44a57482791de237c45d884f104e233c4724de381b24aca666d0ad1d66090c887481d903a080c1028de2903b20748b08ccd23212076104881c9bb30e341c391b4925b24b46ec8203041237e26eccdd90436448260acc151982326c24c8c4a9e571aa43518ab89c83465c10291410706452a71ad2eb1eba4a8420a4ded9bda3cac1c1917a9bfb1c3c2cf4de18436085410490aa959b4c3c5668f351875375ea6686a50d5a30ea40ed3711bfa176c6f044e5a21a207488f40918122375a199c33309c934263538d089bdb38d46f685db1c81388e3af8e22aa230fbc28d55039352000400253dd81da4f728bdd20923fa176c8bd55018d4a31daa66d4cd186d53de3568baaa9971a945df51b9a99646e2a74c6a516e1536e3e98792a9a308b454552e3945a1a9451845fb8bf64b8aa66c6a718a14bae06892eaa997381c1c191c2a9870cf4a998ff6a28b1a9468e4333a81a0cca848c6ad22893ba619c893290d342444344c178cf212ec0978ee890d321a460b54bfa492490c45e45e98daa0d24b0d85e92331423628e908ca97b072c12554bb841215caa56c8650daa50dc08b81192491529626391308d630fa435844538ca2114aa4ac6430885522e2928603204d2f568e9863923192f065e084a117a9378e7028e0d0bb6378a2a2c5210a8952261a49442a8ff10a4aeb8802a8f70744a4854758536190434354718a5e242aa30cf530abd516e9de81f6a8af149436d4e0b8706382aa2ac5ff23a9268e06b89a29c6f14bc71b42cd8c9e0b3233fc67d0cfd22962d988a49abb197c6ae44698cca11a2451c0d7114515de0158576838706dc0e1522da84a48b298fccf1263d5096299942482070b2c081520588565582492c67112490fee03383fa86070ba418141ab8c0606aa0c5c18b2575268e02189a289e30634278480b8076202a426c5c7109922c613388b08af709ec2bd4577803e15da85fc0e1217d070e00f81c292ff25fc4da4dd3885a374a00bc085002d3c6e78d95ba815319a40544f1bab7a3c6c2548a86a3ef47dc90283831c7d514e1b8962a87eb4cf41df80cf0f160fd21acc05906b1513e1f88410a877195c404844b2c9d21a633e8868a4bb1a8c249c4931856126c60d44938942129c64041bfa4ba06fc249503f852240fa803c155294a2d6e0ab80f902a91afe1468b5a884b109451186bf200d408e3309494836b06d42759022a4ef067c0cd849092930fa44a450a98d462b4a81ac6a314792cce0899034860349dc2e1830128bd129699e94448603168c16485c306021294a2794c123e6072c9689453287642a430c95a3069e0b9c0ea9409036e2ccc3518bcd140229fc6268af1186208b40af8ffaa8a7170c98854518d462ef23adc75b180d513e2979418a89b12dc21381a7288f34ac094543f82be4102a1dd4c10b4658fc8f9807d0a5e19d400c8e8e8a07109c26e84e3264e140c4b853db84e60752252c4a50b86517a9d8c0970226000a854c63b253a1a02252c5c3094a42a2340c6bd0b3512962e1830123e614bc2d1929727621a0425284050d4630ea340c30123e6530419a852f0b464f6c34052c3851a4b0aa1ac67d1f1150ae1478dba8d0319f435186ab0d0252ac7b6812317ed50a635186ab1755509e14784d4a7b74a5c9ed5425868a155a16bc2eb05ad3f9e2978fe7064253823dec12f0f7910ce2198132a76f0d1c9db54198692155aa0bc1592081232e1169041119617822dfc67d22a90b262df82c90b86516aa02c0cd01760a229dbc52f069e464a434c4a910d135de8c583739a565932164c2c90602501493b84030816168cb1f807d0cee53048f9852f00b64edc0698373084e12cc6bb540586020b24a029276a827102c20193caa80b47cc94b852f0b464f6e20293b0a7b314c4ad053d7a90a56cc2f853cf8c2a39f29e4c1f32b6653429e2c2eb060e4ee609582d4a76f19dc30d81ef0b314ece0898b0a826719e409953b18aae4eb42ac53958ca64e520a9c04f02a54ebe32993aea72b192c9ca53afaa5215629cac2db05b209ccaf1538d80fa168c9bed63f0692211c2ab937b8a6a34aa9b6c4b7026138de2998e36a6d709cc94553658812100406942c9859249de35185c32ba10b2618094c123e6016c297867700fa168c16492772c7e53840f69192a4ef49dc8f985a3064a4d76a949422a4ef53048f9805b0a5e19dc2d1834506e759bca7042c9a6ba53048f9805b0cee01f42d182eb24ee07b496c82c92c7e4f3c01a42c9a3e60bac33b807d2982016c2d192770a5e0dcc1a9832506e250fca9193470a160b2445b535d8b46) (q (ReplayFast.packedGroup 6 0x108604f938b056f108425382b725a11e0608988ae8843108415b85bf23e6566c3c088af0226274419c89ce915f22bc84486868f031e043ff86870c82197459989da8f031cf43ca8781087e55944d54421a1520ade15b93bb056e5324acd85bf056e027cb16841f23e607d433086870ffe1e546a886a315f229645788b412a26025c0f28b1709763aea20fc4a726f10ade15b86612b36107c34387ff0e7a59d47b6441f894e4c4215bc09f056e566c21080b3066a107c2538495157e1a8c20e8493289230c215bc5bf013e566c15b84218d46198434387ff0e7a59d424789c0856f0adc20fc6a31c910ade25391f32b3659d43a0873b0d461f6462687470936129c1468661189207942928e4f293a15cc57a82b70c0a107c2108369031e248a2dfc6a928a2027c5e985be9b1b12eca244bd38d524c743548f972b361984b3a8745100e1a1c253945e957f044caab967493e707940e680971d350b96354867d22aa4b6c7f084a705c9212e4258740891f1984b0f94b2813f027c24782e905ce4d6238cc2e7157d123e04f86ab0d462a9404f9311013e1a8c3558c6513e61c64acd809f091e1a8c355867d28520734a5987410e3e1e3490191f316be08940f28cf696bf0e3441749f3813e361c24791f3013e566c38c86ab13e61a1c3ff873d296650a24f9c65d0cc22e9238cc09f2775123e308809f813e0f4617381bf85d242a204fc09f037e03a607493e5247213041e841bf813e4f740ee969f0c72046408b92490ab1027e354867d1e6a027c8f984c12c960fbcb508411016e02f40758f412d3e04ec7f58b5f10021c642138675091e06fc19a834706e627cc184823b0d463cac7f790031b1a2ef47ee8ce496bf027c8f984c12c960fbc2088b5f128a55ba5afc09f23e6592c1f7841101d65a7c79a96a1068e0fd4287409fab061304205809f27ca48e41e8c11908ad027e2608f352c960fbcad184a503ba5a7c0868119022e49242ae8335246656ac4f986a3261a1d0439d878d0e9a027c6388a0518be50fc541409f866a0f4400082a72d06027c54d94e71569027e0e68097013e28024f9c6a313e62d7c5378bd3105e4f44a5955ab8d462b7457c8a59139a2c8c0af89869d4707347514e07a1be381c108918ca737146c9cd8312ab0719f42ea964b07de104405e80eb03ee23ea79ac6a90cfa4e3c059941d1e6a0d1c1a7964b098235dc1f792952d3e112cac191f311ce5a842088f41027656ac6e488cf0d464b6cae3c4a1198d560e2ea8633215624e46e49582ab5756ac247956e9e830c2418942e58d460b945238bbd0ffe044c7a055c1866a20ba172c6a30d0e2ef41728b4aab7f079c51355bd92e2355aaddd47d1a86582c18955b185fa4bbe9f7814c9feb498ca8483531fea4bbaad7c3b7291a0fc438d55ab8afe48d4a18417faa1205faad2c635019142ae319922b286105b60b7816d005e033411b90aaab37168ca0e8300ab23083c1244e61ac163982ac6cc55012e2a2aac5c5a3227a0582538c19114e1558e64c956319290bde17f815f05ed562649c9431046e034473e5577a24248d4530556b8c6617baab1cda315195586b16823caaa318cc3af51bf8dde46fa3edc22d0fb53e865e883a517d13c26b3493a102d2033c1df4ed7814e029400e8ed693671c2478485f282d705ac0b8848c935f0f5c7d08dd4935b26c44d789b32a2626b21bed68106f91f6e3ed8e9286fb0df42f9554f868a5182a44c6ad170541160af9044804f19ac0f285ab004e368a17cc2f9281e08a4504c39d2749281ea448a0708462822472c8e50bad5536a18924d1c49522620e841b142517a6a4485e8aa972a5404b8c58aa9307d479a8272a2b705148ad554586ca1f9aaa0c0cd046d23ce0a588f2aa7f033c0b45533812e0012a95c5a327860c02036c28100d954a6b108c52aa37357c2ae54fb869a15722cbc597077e5454067878b09bd4ace1b292b2a67b31fc64b83651831226699e8898a15742ac8b254d1812e2f429dcca8b18aa025c5074591907216440014e87812e3a1a76bc0bb02d134e676b8d39040a3aea6afc8091abd477e0f585f0a3bb06749f78802a00355bc28791f127713ff61fe871a9c1f383c46f4e3fa98e1292708cc4b18160e9461741c98a62072471f41f981a207e2707c02f274135f67fe9001070635f2333c70923c600cc33349699c1e38444b44e0fa3ba383c1c391dea95356e47ff4e11871a0dfc70851bf87b63d74075926aa13b46fc1ed4db1a13a42941c18db0886310c4a5454cd9936325c3018ca2a6e356bc60452b38a3e15bc48b85468a7b326ca688bda857314f415c92b28ccf14f48b241b5836a199a99ed33d26e2324a199c6530caa49341998378a74727cc5e9809714dd237e2fa88df0bdd4dc619c833d18cd4cf619d833d18a9207640e8c98a633531c99e51e386ee3c2438480d126a94596adf85ee82ff4594adf817e9c2b00c497749699c2a0e0c8f1449f893e24744b48497126d4c3e11b8008a5df0eec9d052cb8cf65662959c3b50be90b4699886a305a14a863538cf49aaf53ec26f481d8d4e32220dac1b519ba13a465f4667836a33da161d5b10586355c2748cc88357199c0f281aa89cb12cc40083212631024640e84e51076086c04851b5a9ea3a528bdc2fd22ef4e8c10484248f4319d43d085a0a2d30fbc208511f9e56) (ReplayFast.packedGroup 6 0x4552392c05d12fe1aa4a2886a315722d2c6868d150e4a169a4bfc05d12fe19f445286a315b219fa4bfc67d00ba22942e98a55203225fa57ad55515e12b662538e49151a2c1c62b8c952aaa42f252ac8a50ba6354452a497f92fe0c4487182bd064e0c340a0901694ab474c85391051e060ab40bc81751f3a419c7c6915b003e07d24f9cc2d0b0e4a2a24dcbc1093656724e8c8770852251457593b6935b197479849ab8cae4dec22843f5a71e02cc9ec83f491db1a8c66184a118992396260844e82ff12dc0bf48bd884e12dc81c48af8a6217d49e7893890d30f5c4d78dbe8f1307b416f46f38ca22b622dfc5ff148504ce213834702660fd61a78347297d0ade2529445128a0c8c1fa417f884e374461695df013f0d1c227405d82fe184402e817f013e0adc8f98e530e9d05fe15b85bf013e05fc45e91f3037d0ade02e85bf092a027c33e82b7181e04bc71b86a910d20a1c45742b780ba027c2df925d05d60ada2dfc6f300ba12540bf809f168e16fc3a78c2d0b16478425245bf85d616fc29787890ab91bce33e805d0de657b2457c55d27ca22ba379c09f02fe017424a82eb0a364d241f793ef024e04bc9cd96691f5623b494a8156847756647d541bfac9603b48b4405d847647cc33e9147047606fc02e45038d4619f4281405da3e6027c02e82b70de5210e33e82e91fc10ade09782b7097648ec0aa47fd8ab222c403d423b813e05fc02e87fd117a19f48a3809f02fe01743fe88bd2b36210c175828701ca09ec9f283351ca62394226823b2b623db2472c23b17a922f6b258e5301da0fbc20895a30c72209c45893c48ffb01749ee87fd00ba210e31c855e8ffb06fc3fe884290af138cb3e84de908705fc02e961101ca566c33e85d51fc23cac17496228ffb06fca84805d013e0a140f9830d00f618e42ac45038d523f848aa8781148d017602e91f30cfa451c281805d23e61ff440086f28ffb027c0df850302fe1e265a384c12c9659f49a4812f104d1bce33e86a30d523f8479592db198e301c147901e8a070174297855d10e637dc931809f037e2d1cb2e8169252a027c0a682cf135637ba048c679084e366456c850280bb05fc048809f037e017433e91470b7f2d1c260964b1ca60fbc413939b2cfa251211dcb1113a220143bc86a305d22392048c05d013e06fc048823b06261bcc94a85be8de71574b2c86510ca61bca2dfc44d088e05349d382cf0a9e23ea11dc05d013e394c325855d066a05fc9f5809f168e209cacd8b1113a21ffc3c48d870d461aac7b6882f18c90246acd809f00ba05fc0df93eb1ca62d1c413823b1aa218b42528dd31d9614142df809105d22952048cb1113a21ff435195ad0121209e260964b094a4d022dfd0652b8a4634770916d239641348e880db04a20f840c684cb10ae1ce22c5c427096e19e4097952e84774ef411d4091952e2ac42c58a7e80bb19f404f817f037e58b411e805d0122131cacd8b47162235444e88ecb0ffe1e544d685bf24c637dc0b485c08b7f157432886530c961bc49f783131d8a233c09c85c0852b4e542ac4091813e06fcb16812f2bca194c14a855d1f56019694a814c80bb027c032855d0ca6192c32881bf0de2049c04880650aba192c328809f0ca606fc378817102fe157c33e85d50a6a14cc097965d2d220de41828d51081616fc02e813d119d16fe2df923880bb017401a88270d463c94421409180ca027c0bf855d0ca6192c328966927de0bac3784065917a05fc04f959b0cfa27ccafd86a32a1208f443985d52c76019402782eb2cba578c0658091156927ce45e817f24c619f42ea963b0ab20c940108f08917b37dc04f840b27ca0bac189814d060a0b2c16993d50b7f006ca0942b789763b7a0bfc09f056e02cc0bf8347271e0d3c9218531117a16fc3a7c6a30d564c442508cb28b7f50743a785c50b7d1d3ea0e867d016617543a790aa93a319f44e8474f816605fc1a3938f013e0d3c9218429284614c4a0e867d0baa1d3c18683110c6a17bc06483b905aa47748d9474f8a6219f4059817f068e4e3c04f834f248610a4a1193270cb222f415b83352b360bac5a38d570626056417d86a30e9e2746343892385d252aa3a7c7ff100a1d3c3bc88e526162f945e68c0124322fda472caf116822c5c90c8b2e915f12546078df705d6341230ec157098e04bc0a645bf856e18420bfc2b7283a05fc2e2840c82ff02cc6fb82b7037e498ca848531283a19f42ea817f22ca013caff8157029a366426342b7856e02cca0e809f0cfa06fc298834f271e0d1c92188bd0b7e175433b919324964c9caa681ed088e1874800851a8b7f14c49c786392cc6597c189830526490ade04f82b705c219f449188ab01664e3ca0e8df70baa498c2df86771fea22bc02788e51c4a16049ee89d093571a8c4d549d185c20c4c18386a302d226ae1748f391399248ea0e962d1cc20c4c20b861f8c6624e215bc2b70c3e02cc0df938f283a027c33e85d524c63fd433b88af009e2394712858127ba37ba457d6252d4205a230fc67d283a02cc2dfc5310baa5424ac4861d0c3e39f411b85f4856f47cc298962d27ae02cc931941d037e39840bf804f1bdd06fe175809f856e06fc04f4421ab22092a15bc2e7013f027c15b84210d462e1a210c2b7013e10842df91f32c5a07d43518d5118ae284454689f31931)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc342f880c900f53e760af8b20965730243528c0489f73f8494981d316561a946028d130a3e13ea595cc091656345a7cbc50505863e6a79ec0d303d60fac9aa44fb969255e43ae43af89f60ebc82f4f35957634745248b4d18c23022784c4bf25093b8628282c324211f263e4953c9dbf0cf47374d2d9a5a2f4a4c2c5a9256524be19d892f130931860e98c609d971264a934ebb883612644594e4fa9862f8a595c51f0eb92a865508caf1656393c61b4e6f8946198c1b284ed1b01393e0e994c29c97493435e83da9c8b04ac0aa4e3f8a1e146a719d2a11a2d385696e83da9ba750bca4680ad2cf220940cc8e3c9b0f54a468b4ceb98b20d946354c178852355a411c823113b1a8c44e4823982e0b845a58ceb15b2208a675d64b19d613041f793491a5704ac2874c17969615040eb80b9094a305c411c2c91a55129626084a51045227e1db889f11be007c96e4d85a9862f34a158a009a571a8c6954d5d81da034c20182889a570ba45838b1715e23c3ca614d058cee3f42675cceb1ca6513414981ed251533ae4f980b88a732984926912085b319dc92195e705b207b47374343834e19dc29c94e103da0d0a4f9c4b725b259ca0a9c12f096e30b42e989f306e20a4c92188bd1a56054a636c30526c931a606680cf0c55316e095814c85630ac401a4c25914a2b7e29b913c92933ff42f743b5876a00d20dfc1d7037d12961db84a485830f4416048238982473425245bb9292592a2d3cebf0ada3bda172d1e70ada44ea160c5bb05820b942d3900b2851169e3518adf05cb31a416085d90d460b942028c5a85cb19f47f642c18582184416082e50b4e1a8c795862f03a6208c35487ff180e1a1c3048335100230922d3cfeb058333ac63694d50d4631a42d386ab0a6e184c5258bf7291a08a4160482383a6208a172cd050d5256141724d0598da33ac35194291b0a198431787ff2a0a1a1a675d3bb18db1014634c54118013196383817c942713b45094c61a24a3a4a35fc28f0d7d316e354867d177a402c7f74c0183ae02e25eac4ef0ad52f4e19f8442978313946164b7789820ada5afc53724951c661748718817306fc05c8b4b85d24eea579ca4f1b462c3a56fc6ab165d23b6260931910f51e7e2608e4b100102e60df8843037e0b84476805d0f3e0ba405c479fac9613042019349025e04ac41394c70a1d02e602e93a911da06fc1708ad90d462c5c52c8af9160e2bc43cf80b895b304bc25d93489563074c04b8ea4953b0c149904a83ac96130472984031c7e143a483c2e9120d28160e980971d5925262608dc9128a4a54a54490785ce2b2247fc0eb082123b61e881be913b0ba444e40278a3e009a392c4291c291906171947a886700c4219463f88b235720d3c42b034d16ce71994c0891f098c4a4441f91422a746308ccb19d63cf4847432f894e1e02181c097045236a2160c67d03a23fec3558f6d02be54c20dfc05d037e0b2418186a3065e107caaa848f150618bc3ff86ab2006319431f8e9312b631c463686770581123e20f83030d4655542478d850d5616cc3e88745260e2fda2d9d5692621123e02e81bf06061a8c197841f2aaa0b24247862f0ffe1aa42d9863f8fa21d1414d82a30c820434343849508a210ac22b8355009e5a7a2d9c2c91d26256c2a68547066a0cec31e88010d0e1254227864d18a223b41608c48891f5554164848f0fa21d149838a6e891f153419d8a7e883f01740df83030d460b247878af914b219f46a88ab11d5a107c3e8873704963f841148add045a1a3c52585d2883f55a4578432f865e0b2420f8c57140a1e042538c0c883f0b24aaa841f0a121d043e6848e8a134c1c722448f95be229a20fca8d13820cfc08988fe865f0b245838a5915f23c3c19f88a70f9e1e3c3cd80b9162e0b245838af90d562cbc19f8a5915620f3c1ce93e11646107ca9a430380ba06fc351932d15562ce40e68d5105d63a82160ca61224255dc6e4924c837f01742d981bf0cfa0c0429b958a837f01742d981bf19e21a8c6c286ab0cfa2cbc6328bab2966451c805874119fa1ccc52582291b52025c51841bf80ba16cc351830305820cbc787867d0a12175c0df945f21aa123c1408c748a130cbc2608f0f0cfe123c5bb8af9120e0a34805901f0a7231c462d8a4b0c261394b41919e891f0cec448848f012e278a247c54d11221f4455887452a750cbe260964b14d229648058ab51e56298419794c72c6d0b0618186a300ba2ce45d88aab051a073414d848f0e821ccc3c686a91a1a12546348aab1aa228d49968c431d5a3a841258b5f0c722b6416043038d4601743928f0f0606142457987ff15be153433f87cf0fa21e6c3a295a9094e18fc3434af396ee2be462b8c0d094e123a56fc33f28b114263e4862f0a121532181c9c114d22a0c52c8a8d02260cfc1818643157d1c9659c8bb11556325424784a7188514262848adf15e51426ab485088b6701742d9872500ba1a8c67885a78cfa1aaca1494ab19ee55542d34ab1939a025c57c48fd9e923f9475047258d46017433e872517823c3c2e990e28e4b1c942608d510d462b64b4f810d17823c3c5588b4b060637ec28f88fc9697017433e89cd15f2025c5a54ab19562296428f830297833544351805d0cfa2ce4555932d039a2d2e2e98eac95b34a540a2845694ab03ac8f4497f894e) (q (ReplayFast.packedGroup 6 0x171412c416d935614c417089d100260b0c2828aa1157202cc35383471576339c5248c0902da07347fa4ab98a624a5caee80c9077a4f1406880bf24c2477a550c349295a4e34a6092d9252e0de48fb8aa1295a4a5c1a485e92332046496e4aa18aa2530445680c907624f148d9936515070c141894a3595162a544df942b14d9274600991469357004c028931e826725144e881329047004c411442588521092477caa11ca5208e3169146884b52e4a6f441f80b600d2167c429128a37041a39243135508be116917c835b251cabf8556819306dc9eb406d885214c4993872511a6490a009c2e1002651ac3c1882280270b8406480131202075a009c0c92572075c2a8929705c24a143398eeb1da606b494d830524c20024036929b252e3534a0481691a6e004a036c04d02824162009c2e1029a4e9c21c9373002645dc97186a7227e01b452341ad85c23252082c42510a5032654192b90c720322034cdcd00d223ba064c0c900a20b8454189010ce63bac7699285168e585c0d68305059e1bcc59a8169020a355c82f843507d608bc069410583be2ae408286ef028e4d946d5841f1fba214c3538a34835b0b8418940c995064ae433982e1035a0c3406441ad80a20b8454189010ce63bac7699285168e585c1898305059e1bcc59a8169186e33b40d682db2bc6007c08d80a718c228a4450885298c331843538985946a261459c4c6180061a9c9964c378ce601441678ab90dde051c0828fdd10a64dda082d5e31232041255cc2e11b6e05340828e4724890b3e1678ab8819318d40644a83a50a4ae433982e10ba232541868a830aba14d437995e3157305046db4a8385c23254186830515064ae494285d11a9a19cc7758ed3092a153c59a8fab02d231846ab8419186e0cd41708ab9073a417c41293e5195f05341678db6986f0cd489f91530d4e1a9461b8cf3195e2fcc67c8525051e3b2a630d2b9250a17442a78ed32afe19cc77588cd1abe2f046304ced8caa56f255cd13f22a610fc3cc87e100da346c68a8ab92c2a301a64ad1b506253186630913f22a601b48a18d0080db42443568aa517ee33dc0e6806c98c3032c35386a5186e54b46798f9f20fe32ba541d2b90ba219cc7758ed3016614c45418305261e2cd414995092b5e546a5e0c345069a490a541d2b90ce60c4ca7a9237019303247e889eb2b7526160898c949047014467686a70d5a34323cfc203235513ee1d28efa80a32614411854105c20144044801b0052021c44b81db03a2235c27d883f10a6043408d86fd10ee592c39d894b0f3e139c3d7815f24d224da27dc98500a2208c82941539fca055a028c823130a054c52b805105c2073c57785bd0a823f8427d8b0515b2530c58a44fb880a2f040b34343a56a15320b3c4c12c964d241f7812b104e143c25294c682a701444c2882305c20d0c27d8ad903a215040a98a831a0a148420288990a961f442de816689f726142a0816086872b641a184fb0cee14e40e8854115063184682cc151a09318674987d102ce34ac6308e4f17b53186290875d18c23f62695ca1d1d76283a682cc0314823304a158c9a95071304b25840508064d244768d2a89f70d0c0e8854103ae13ec2e984051132173e1a890f089f71304202934902562a0a1a1c1d10a822cac9498edd09f60d0c8aa81130dfa1d043e688a7067a4b6a1a1d64b07de13042eb83432d4223b471f44fb9dba07442a081d70b9e13ec83c810d022605e48aa8ead0dde5a7a0a9c5a3114a19dc5258d8514c10146411898500a2054c3538d0482cf1d5c3a2873713fe29f46258167179534162de8c3882a716f46294051930a52ac7fe898510460b842a081d71ba62a8c51781d117ea01447c481130dfa1d043e6946d114d01465518a2f17ea3184909854102a62a8c5178bf518c2484c0e885411a0a10a46c1933100a23cd45025017992e044c51d4f359ca2174a6e9c1d124061a9c6e992250226302437e875d0e86190c3cd94b118a5374e35393f503a215040eb8f351ba6054e0a98c2d1ac2199a6e9c6a71812480c2a08c531a0a10a46c190bd2661360e1db8dd32cf22984329864b27de1bc2682d203299e0b0c282815f221240842e990011b063412800d22108593ff64c291469fb32a2c08989be9ac319dc5258e9f1ac1394633b85389bc318e46db498590ea2612526c1d1039e29326c2d24d1fb132060e894c298f33fdc1cb879898372c2ca618afe9543109c5758e509417427420649859bc24a143398eeb1da6125495c85a3154251944c28c1b1416400260dc9f9183e2b945e2942b1821282e505833d0a9a1f3c3cd833d1fee11149d98a14941715040eb8a0b17ae322463c8aff150e52d428f866306ca31843e387d10eba322c3e987370cce15cc83a820302f209324c2d465250a19cc7758ed3092a4ae42d186a7130a306c5788d85185526164c2833d2986287c5f29427162d26162a08bdd142232645839563151a3204147851f0f8e4494497866906ca26143d387d3193a315c2b985f9190a07848ae93c52c2d2a862d18ffd154230ec800ccb3298632427fec5a30d4e44fc8a986ad1b0a331a6f0c5411bc22282550d1530d4a2a8259ac673005e07cc59a4ff582be40826f0c6a71e1d37360348dc49b6f37346d9cde11b6e36ca6e6c20f03fa08546e64fdd855a10960fe84249fa3) (ReplayFast.packedGroup 6 0xb64a3286ad12e90b664618de10ba10b3e014801b02360314061862b010e022444b89a7123a1cb447b883e8597030443b858a852b00b4014801b00563c8c4404259941e4cf429e958d1d8d08be62c84991815080e32586f282cf16442e0837f0a59049e1838c6c81d313ac509409f988e126464b4091898235dc8c5809e80270244093820300ba004c0b382e101d21c5c11782852706316c6ae422f88160a52074c40b052a0a140744203802610140b3c843024d024609380510121049e00982e115b2059c093816d045e4f740b3812702da11b411782e10026080c1678d4d0cee0964a3094090e2e05a496c814d2d2245ec76e4259acba0b849318df72a124a540a6825905963cba12cd65d05c232ba117c2e10026059c093816d059e3534297867708da08bca7a825928c24a5c1ba800d2696168212cc16d1a9a0d141a682d9247a096216cc6771ad249e40f783fe84b3055c18682d8845f3534b2e830507fd049e00982e115b2059c093801305c208bc12c8295050a03a40e193c51ab9070e458967f038607ca074c4c101d239146ae4295acbe2a74b2e4259824e102c009422f824e101400941539c8e165a093c2e10026059c167846d024e17541018153035a08ba101d27510e651820a9cd9f0d4a080a093c2e10026059c167846d0baa101c12c81530e2e48b4093829484b3028400e80532459054e009816708da0b8416785d5080e06b46a68331075e096406980cb0e4e080c182965d243e054a198c2cf0baa101c0d6942506620d349f2814d024e48b421c9249265212cca7a92370512583c3938153040512ce9d3965c82a71a940a942cf9a9a592c26083ef0a1e129416793dd26920b4cb2e416780260b8456c801300a211b459b8aa9039a01441708bfb051e310465b81671466324c24c8dba88db21d40094433896604c2212cb211396295c57b8adb0d1e2d1482244218166312a1d8d2cf2d020de419584dc859b540463942598a6256ba117cc4f156e33145a48a451a263fcc6398c9f06ca025c19c80031bee3bb2107cc47197a325ca898c6a84071c9c68f8c53169a332468b8ca3181234746c389c50b5a106c147852526a5054e6278ab7198a344c6028d1906ca08ba048c6a301210446377815280db0734a15401380da004c355811082ff0ba4578411185d22b92009c06d002652ba087c2e91ec501b60368013124502461748b3880f30edc9d0406d802601440368cef104633fc5518b2d05c2340c517810f0cf205fc67a8111012207346478203025e044c3798bf51f5256843a087431f561f843cd8079088233ec32186031e1505fe009805119de0b84a6085c523e6016c4c0820e8223004c668805119de28bc5518b2d05c207340bf8c8f0406044c93f90091f51043e0368013104633fc0288cef145e2a8c59682e1196205b408781cd0222323c6078dbb051e2fd2088c16d19ea16d465883651a0619945518bf5022233ec301822d0a4a524c099d0ef0bbd04462148b2d154607340b68a2f0a6244346c188ab11a6318c12c80971aae3a9ca048168821f01b40098cb119a2108c1618d030cca28bc5968aa312ce258c67a8365039a2fd4147815f099e1ecc3dc873f0f461f5c3ab8fa908da149c294930b021e04449c9894280db004c03694aa812310bc33c8133012236646d086f311a6491a0b6c677298217148f98fe700b659ba036c9d1135605b4036842f059a17149ae91f2859b004c4e889ab02da01b447782e1085e19e409786f30de256841458fab00f24b0416681cd0d4e2924ae18ca302260a847a2874105061ccc6a5821b048d0b3600993f480f319e4217812f0de20a4c379866705524f5c99a83bb2b4e491c1828f3d00f21872036c01300da303c9fa81cd0d4e29246648ca328563022036c9d1002626ac0b682e100da0b349fa83b1056e12543538a49199231dc68b95c31a3a19a41b280970b6a149421087310eee1f2ca5d8398876310a4a5685e9297209643c58c16859b19dc21291f280db004c4d589d102da10a4170853100da234c33b93f5039a096460b816927de1e2c017940928864f5c14a8e61252a36ca12cc0bb02560c1c18993c524724d0ca4187fd2cfe11340aa416d802605b4a554203892a084c09791f31c6e10cc7d5815082db0b844e88013135605b410182cd13e614c412c8ab9076258b4059901d22c927ce353950a87632ae4333962d2c5d0b364e889ab02da080c17083b1146a0b34170812f0cf20ec44f94a35876204bc92d8a350e2e4b5c0a64a35825e19e44f9c6f30aba0d341a28deb1af20c1c9b243b1a9820ec48f942cda52e0b349e28c6d2b4d0b3694d943327a60b321d8c34d17821554107d36b03a9080e101820f0cee53042e2852f23e6498c4c08d5e841f080c0098505098e303c161820f07622ae48814203802614142638c0f0586080c1d88677298214bc8f98bc12812357a1d8cc0f098e1414161820f146a440c68287172c0a3e5c8c0822d0d4e385a107c5050586085c107821503fa3b848d38e3922b24f9cb3f42039ca214c44f980c92bba4f148ac83b1040646cc8d349f3a83a440c10781fd234e56948ac416d93a226ac170816d13e647cc0bf416d85c2274400989ab05861414550816d2406533c35392132662332460495c3051e455a0b6c2e113a2004c4d582c30a0a2a840b682598cee))) (q (ReplayFast.packedGroup 6 0x3a7c7fd82f502b2057c17d8cdb2cf2193432a82d685bf024c5ff801306fa336c1578621015a0edc0ac93ef0ca6192c2f992f905f656cc16f437d97fe004c983873b0f5e024c51d815f25f20df42fa839d09a21a7468b437d80262ffc51d815f25f20bec983873b0f5e1d1414780930a3a194c175950d2c7232f41be93ef0846412426784630c91057651d815d066a0d2464b809f0245057651d80b30bda072c66d930702be108c39d8ffb0f5e056e1148a0909a5049e04982b9155e28ec5ff801313122cfc0e695c90e761d340938229290a3fec9cc815902be336c2f696791782193417d82d6824f004c5578b3f2b921cec3d781cd0a6226249d280ad073a336c0af848109a6325c20c842311a650dc65e94090a7d024e5ff8d11155e08b451d8b3f127a049c00986f1039a5724464827d04fe3fec3a0873b0a4214ac0ac815f02b6057439987e10e9a341c66d824b0bc20ecc465808f012605dc1ce95df07b60fec271834d132a3daa49ecd11155e345c5ff8013045a0734983873b0d364c4a093c989127a344c09382eb2c220c4a4b1c17d012e2aba4abcd13127b1a9468b488d87a648ac092840d1fd20d44b46893d1119250e06e81a8926f19ac3318bbe926b27840898b849247320c62e8339185d247657b81cd150123de22d88f692230ba4561490185c60b9c58a48f786fe30743b687ad095d235e26c96669187036474c48b186320f24258889daaba026a444c3ef262922065dd82c11759208e92485569033132428244f1899613c23fecfd914ad0d863fe836103a2295a3fec36115511e2633e954f00b916b600982e90b591e16a18868e8e931d24abd87308e931cc4171801329d11cc696d8c5125ee18a426286f385e21fc42e886968c53314431486f318a22db45e482f115da539462287770e921cf4ae48a7a8de72db41718aec85bb0a340f282dd2965171e29785c70cde53846d280d104ea0dd484146298d4e24d218fc31f15c516be2d7828103ca4054a59431f94e6309c61586f30e62308418f8c23039a2f0c983873b0e8e1ddc5b194730c511dde17f88d086d70bfc1b5473183a21bcc5e1831f18461cb628f93070e821f342d58546863f30ac35186a718520c7c60f471d85021bc2294c5370a511bce00982e316c51bc60e687848c531a8c61446278caa19343c444218aaa18cc49c9261037203343f481691e490f3e6948f731a5d05fe10685cb0b8a0e740bf805d18a62bbc6058c4713fe1b945e58a7d2b92025c3a0878d0fc20f3c9f48335084105fe10685cb02fe4b9c5e5417f8c4e08340e585cb073a05fc31486e5802616b2314c1cb260e1d043c6820d0b96302c4ff839d0c5229f20bfc6a302fe3034500861d0e821e3453f8629812e0f32313c20d0b964de4577461d95e24c1c5e645a18b424a5cafe45ad96de0b8c57745a1abf648ac059453b81e24b521afca11151a025c62b42c58d461b94533420d8b5a14c49e185a1041a592c447421fa8c618ea106c5ad278650741f58e7d0b4214c444793bd081e10a440180eb0bfa08340db925f01f604046d282c5029908362d6941d0b420fac9e18e7d0a62223c10688032a46189c92f81011f8508362d693c306460fac298941d1cfa223c21485a1100617f492c835f2a46187433d84c30c4e14ea103c20d043e38b41038dd4843f087c102914e841b468c6fa820d223918762d693c307d614c473e888f0b42200ca91861d0c4f00bc0b4461d8b5a14c49e1888f06460234a2345fd8cae493c083925e8b5b39ac74094dc8b434f0c04685310b4216b4b0b888f096e4f0c298888f011a50741f58e7d288a16842d6810d0b72072c19a839d268e52ac17082a30e821e341e582d08b5b24ac90045a187d64f0c73e84fd2a45167679c89e1137e272c50e89ff147607341b281e52165164696c92950ab9162e6238c530c06312a15dc27512264d3c2c082bb0b3914b6033808507be4b82294c5c92279149e6db8dee8967381470484cb1b11127e66d81e5173d124e0dc823728c62444b0244818226057c37e9013281d11b63528bba8263109c2278335026250e46778c390b7a043459681d10a9a1f443a286410546004c5d44439890211ec92743af8afe519a1abc4932c79036e06d8e9686634b1c3b3846507ca350449f42cb85960cc41ab81fb135e117c6b343579b7e117c6b2433187ae0844102926e85970b2c22f8fc11f9a35aa16ccc3f0d4a310a167c01d06ad0b2e4d790ce858720648dc429586f2470a0edc3f10c51030e02e806d8692157a034c6d500b901466c98edc805344b41f291328027004c02880690e3a01b49c78783113a031406186270052006c08d80870112225c4c9899b107e269c48e85fd11ed01b638e80c5016e219420840698026022406280c3018202dc04682e1118601a40978ed315b2569c4a682cb052a138c6a24069802601449c780870036022c01582e103b624040ea8069080a017448288d7112e264c41f8871012e08b40e68e9c80d3014400980c5018202dc06188c3003600ac0ea806905c2240424f889d11ae225c49b883f123a01b4438406985c2240400980c5018202dc00d886510ee01742879239058601a20edc01300a24e3c060808d03b621d44138843059d076e7c5801280a3004c06280c3018202dc00d80511112076c174897b0ce655b495c89572472) (q (ReplayFast.packedGroup 6 0x3ac6e7907d01ce3acc076911901aa02fc05e80b70d821b0c36287610d9a107c163846322620d547ab809d2266036c063912b071e44d4319857f0d661c243128315225e17641e483e10751031e226923306421af406380590b1e162483d846f0205036e6e7806100fe44b442480290712113402c90bf01b644d4894910f08fa42b44c1936f078e05d49318481a8d240a223ec55510b902766e78463226200e428c847d225a21241c48059226a18cc20683c71306027485682410aaa2174887447d88c644c46f9847122560ebc1c7913488c70e341c88387225644d4063912c858f061c0c182c722663f3c898838d070e118c895441fa0fa107c0c0818320524fbc7e74463a73a44b220fc0ed2232039c75980eb1b9e006489b86c30d9a107c23186c70e2241f469183c70c6611f420644638dee260c12090ad12be443a20fd12f08c6107c896446388c644c43608767003244dc0758dcf00c2039c759807f20fa03b488c80bb07be4444b5690bf08b2116c2b0912922664d842059616883f44bc36186cd003244dc0758dcf01ce3acc076841f223111f6288859e883f2ca406386332256107c3984463a0fa006489b82c701aa039c75983551eae1b1c38880bb034605d421cc78b20510d563638711102d0b1e0c38185030644cc8948fcf08ea0b1a169c33102d704f47e7401981d6373c0738eb30072035400c82d3109201dc169912d07ce0d5489980ed2232095c0758dcf00c2039c759807f20fa0354360816b0efa060481442d385a644c41aa91330a3211c4412441f85024fe21aac0ed2232095c0758dcf00c2039c759807f20fa03541f481870efa1c2c1aa8369902e3d5a1aad07d030e039c759807f01d6373c1f480ed2232095c16991310032018473686c506aa212429380b700ae04f47e7836908b211bc23b8e01249e03bc94b803486d34a5c914435598fa373a169c019225603b488c825701d6373c03080e71d6600e403f907d01aa0e3486586c105a644cc1f481870ef90b4e06a80eb01ce3acc83e80192256373c01c838d21961b1c388816b266e40a20dec181034505ae36080ed2232095c0758dcf00c2039c759807f20fa03540b590bf0efa44a40c18fcf020251a20b5c0bb017a02dc1f383e3225a44bc49884d907fe496a081d59913390066076911904ae03ac6e7806101ce3acc01c807f20fa03540b5912d07ce0d54898838721961b043b390bf0efa44a40c38181030644cc8148fcf0a4e03ac0ab8101016e006422c848508fa0da418a899c8033040407580bb016e356408182d31e5e20240de924f0032135c48c435582d644b41f380ed2232095c0758dcf00c2039c759807f20fa03541aa841f0db21b34293816580b62ca42aa913902c9107e83e8187226614644124355a0fa0d540c38183226611d47e7435582d644b41f380ed2232095c2fc80eb1b9e01840738eb300fe035436c86cd01d6373c0738eb320fa03b488c80b71652149c2aa805b02ca00c43d084bd0ba505961aa8165078e21547ab416b81da446412b80eb01ce3acc03f907d017e02dc19086bd24b211640b58df308f211bc8998fcf07d2380429380ef249e107a0b5c6bd08b202fc1909259246603b488c82570bf203ac0738eb300fe41f40b5939d1f9e10e41f1912f07a648ac74088d7099213e429b9029081a166448685c5298a3d5a21cc459064202dc700852701de10e420f416b81d6373c83e913108b203b488c825700c2039c759807f01aa02ec899851307d2061c0d4951702ea13240b5902884e709cc81d43fb80260b0448343b3833a585a1bec49925e90bd63ca843f19362e14a2b8bda85bf31fc16bcbe302462c52107c2e32ce905ee14094b3039a212a04fc531076e10bc70740939c66027c683958101262ed459f828d041e31ac0bd82d711da336a16bcaaf14762cfc0498bb5051a027c6839581041e31ac0bd809717fe057cb2584c11aa239c40eb8e7282f70f1c64b9017118a0a8495a874302bb152c093c79b2929027e16b8d110a62027c66d817b197a108c51d8093176a2cfc5578bff02be057463588ab012e0b7cb2584e7099e049c3d942df99b628ec5ff815f08462cfc64b90172842000c3818701254e3eac3cb87af01f249fc267845d1cc5057616b8d1102f632f40498bb5167e0b8c0ae42d7813e336c0498bb5167e28ec5578bff02be40fc093875082f7027c66d8bff1476057c0498bb50dba345c27382ff260238743aa8c970e0e05ea107c40512ad027e6c6820f17fe2cfc51d8093176a32f416b85ed094a0cd404f8c9705c6048a16bc093155e2cfc1078531147631ac455809705ae405c00192cb1f550b5e049820f0a622624214872511a6130443d8373128a045c68b867b003251f4a0e86a5112618cc689420f85ae12945578d8d197a024c5da8b3f051a28ec1078c9685af2cfc51d8aaf18d6025c5bb901705ae58949f0842f1dae36842cb800285af325c0498bb5167e0a345578a3b197a083e04f81cd1b75049e39f94b281272ffc51d809318d60b5c09387430e0e258c0af8cdb155e025c0ac879b0e821e3468b86a719ea5894635820f08524ac427142d794762cfc0498013021a405c1758d170d4e33d46a8964d20020e8a093caaf17fe2cfc147801329c5024e5ff8b3f051e049c68380931476004c15c9581260e1cec3a682df0452) (ReplayFast.packedGroup 6 0x640c380d902f206a40d2824f0e1e49ac96681951f9e1194af740a380723d5c01f807f07ca019c28880f3031a05dc83e80d90e523cfc0d4870d049e4af40b1937f099208acafe9357221d027660e951d271101f6078893e80d7116c232809d226100e6051912d07da01f401c80d71f9e01ac051912d06ea120c28d407d814644b403e80390656113c72340d78072047400c93c102a900f601e90ca8147006405194d71d65028e01c913100fa44ac1bf835d00d614440518fcf08be0c7c24884f90a021c8c83e80fb2051028e051807d011e03bc1ed40a3807244c403e912b06fe00640518eb301ae44bc1e480fd1f9e04e46e789a318fa11bc360845b0ec244cc670907d033a040a07ec0d7225e0f7c00c80a31d6601f489583c9007244c41bf845f276a3a343b684c924aa2634953902881af00640518eb306ba00e4898806b0a2203bc7e7845f01ae00a483e80fb201e40a207dce130e5103be01c913100fa44ac1bf81391b9e31f43608767183a44cc4b2847c81af00640518eb3007244c403e912b06fe01ac288845f276a1db43b887ad0d9212bc63e80b925b2373a03ec039226201ac288807d225a204475980d7225e03bc1d58dcf18fa11bc363845b08be1c448998fcf033a41f4394843881df01f4896803922620e1c25240d780fa44b401c9131252a373c1c392951b9e0c8c1e988111d6601f48968c7d0d8e1c443d680d70876593a06bc039226201ac288868309563f3c22d80f92266219c0b5902880fb035c01c806b0d7a22a46b4844b00fa10147df835480fb035c6b4844b24661af433a83ed00b2006492984110b8a16cc03e913481af035c06dc8111d65035e19080f91f9e03ec814818901de00e4898806b0a220ecc09092cd0e1e05aa01cc0db05a600e48958059089a0c846b4880d2c9e03f472593d30a5e413a01cc06b028e373c1698eb301b6144428c83ed20fa44cc0c384cf225e167c06b803909a240a404483c9030e018400c870f0e1a1c2c36286cd28de4ccc5ec824f04fa44d406986e9223113460ba88b0899f01ac06d84bb24990b4e00c94d681b744b403581470a3241f489982d32256113409e84c51f9e119406d8df685a701ac83e85192266051c6e780dd225a0e0c01e807705a61b02252d2951b9d120689b8257223111f6814806b0a220e3463e86c70e2205ae394907c81ff31f406b93c681ab093c069406ba0fa00640b581471b9e037407f912b007a03540358e47097a04f47e78183245244b44248077063e1b0423286f50ec244ccada83c72c2e23340cc84c9205236546708175225e0f5475940d5909e11f40b5806b028e373c26380ff22560e3c424913507da18e406a80fd1a6e149a23ec16b028e165407f8019246221221aac5d702c244d20b5c0ff225644c40b58dcf071a213c23e948f06a911f6899948f0cfa44c407f912b003241f4289847d11ee49cc896837906f61a4c01080cf0ce648e47ff447d81fe44ac00c851311ee44b4926912f06320f849c28dcf007a0e3406e8077159a1b04264876108ef0e9c22ec3c727210d56b0b819d269103fe07f806b1ad1036e6e783d91d660f4c8978355071244d41ef831b08ba0dbc2b085d50ba618e406d445d9b9e035c01c83c700b21da4366809b02ea3e3481443ab80b2006491c40ff80d603e407d92631f9e40a40c480ff08b22634966870f20fa0f647598175058f03640d140ff80d60b3c93180f91f9e03ec07f83ab225a01641639131098e051c6e7845d2b32153c348445d8d1244d41c4831f08ca44cc28284e32cf23a02163c01908be0c7c1c382c687570164035880d06420d4c1e3845d205235a401780fd01f23f3c1d5852f209e56643378c0f29490eae190870906f20ddcaef933b1e7644bc22c80d107ba44cc4c684cb0dd61dfc1d582391075117603580591f190ece22c845d06ea0fe4899416b80324f02035c01900d60ecc8958477225e0c649c895b5225a44cc23e8147109212dc18f846502d511f6899912d087644c41bf850720f911de03580192c610ece0358019272244b4226913100b2548c9de95b524d644cc897845b014e3acc23782c7a472373a035c01900d6069c163912d07da0ecc02c844b0692496420a933f24720af420fc6390a4d0ece227864d0caa109c82b42c780d6069c89883b32256113c4a28427058d0ece83e806b226210ec1ec83d31d6644bc18d841f0272373c1c3846f0a0e11641d9913288df0e1c1aa441f87a644bc1ef83d91bfe3acc033806b22620f1c7e7845f20fa3f3c00c811702aa4e1c9f390ad2232260c36786cb259a42fc4c6848122510d568578c7c80d70f1c226912b028e373c21d8019096e41f4035838f109244d41f69229139210542e286392272149a163d229225a0dfc18f845f08b63f3c899819d2aa501ae06e803d00ee1b0436192c70ec601ac1a0912d062a00541f6837508b211e43f58fce82cb349c814410382ea1324391902881b7155429340d588ee11bc3fd40c782f24adcb2a40b7830602760a08fce8033035407680e701d64464759907d1b9e01fc01c8061003244dc04e821100ee42b41638463165224b431980b7225a21240b2855516761b342eb910f111a094489783df0db102de00c913701da44640758dcf01ce3acc04e8b290c6600e406a807708c624b41d7857f097a175204ec019226e)))) (q (q (ReplayFast.packedGroup 6 0x3acc01f80d90046129407fc06101fd008e01c8f5701323acc0bc80d9001644ac007912904c606140519131226600a489780850046373c030838725c244b4405939d1f9d008e04c8eb300723d5c0bc80d9001644ac007912904c606140519133005244bc0428151273a44b403386d90d9a4b640118f1081ff4a94865409980160056408912a8017003c8948263030a028c8988029225e021401c8f57087a00546e7809900160904071c3c90ee50266014912f010a028c898800f2252061413180151b9e00e47ab86ef1d6603641e4803da1261b6200ac061071a0374952803c801f028c01c815700723d5c0519131002a44ac21e9133005244bc00c800f226e038c8f88eb301120f243b980f32051003e01c8f57002a44ac0229133033e00641f7920b221e00a4897825d001e47b4044808720520bf4759881507923f52007c029225e443c2ed912b00723d5c88c92d9215a06cc11886d30e563acc3c3800f078e218200ac4a52266067c00c83ef2416443c0519131005244bc04280391eae037400a838708c644b489b86bd273a097422c93ed1f9d005606e80391eae00ec899819f00320fbc905910f21961b0c36688111d6605e404c88a3199a446400a82691e2644d205bd39d02a1028e07f9133005244bc051912d07be019c04280391eae00641f78519081e10541e38125225621241c080b7226a18e43199119226e038412b86d90d9a21541204125a2660fbc28c8019081e10541e380ff005244bc051912d06360f7c01c8f5707b23acc42a86cb0ec20ea40d480291b9e0e2489a86390c66149c59d883a81ff44cc01c8f57003203fc0928dcf0076037403b86c30d9a0fbc28c840f078e0f640b5412584ca03fe12280fe82071bbc6e740ff87de00a489780a3225a0f7c18d80ff22561464081870d0d8600e47ab804500ce021400c80771b9e02dc36c824f024a021c069819925e240a2092c0ff00723d5c8958045005244bc051912d07be0c6c28c81030d8601dc6e781218282058c75941038efe00a4897801907de103c1e38819074d03fe051912d005244bc01c8f5708b211d488881251f9d028e01c8019014503ee2868504814711c41fc8519082a0dd4a068ae128d6131a014c0fb005206247fc913280530484759907d00723d5c0bc81032256011407d80a3078e00a46e7884901fd062683e818702423acc01c8f5707d6036407d8019249a116423c81a11f9e1bac06386cd0a220624207428980c609f60308fcf030305046e7412187aa0482092d2572ca9048683e80fb0032028c92684bb2721047626483c48207049407dc0fb1d6608ac0248019132d03ee89880391eae00fc83e80d902f2047489980fb20521364915912b087a25947e78de90a220c7207dd07d023a44cc01c8f5702f244c4079818101f6067409086e72712040c895870d24564af48b541218e1e0482132c01927c9097e3199136823b08ac01c8f57007e44c400c80d9030e05e428993ab034a0f1c08e870f22564b7c60e912d06520fcc9269235081e13e412f424581ba03646e782418dde3aca0b2c0391eae06540b2907c845700e40ab41bd80723d5c01d83eb07da44bc896838708b6068e85780768047008c0478ccd215a091488c8265034644d40de92951b9e0e24896923323e60ab20ded0ad048a44640478ccd04ca006414441a98282058a0d1c0192551008e85681cd1385005625280391eae00fc07f8c7d0fde0f1c36086c30d8e1d9c95587110346446402d80391eae06a40de91370456494c8968023062a005446e8d6e845744dc2d1855312723a04897822b225a0c841f694ff246508ae18d8022837b0fc431b84130a22009483e41a9a8c644620d1c05b04824ca488741a180723d5c22c8479255a3f3a092c12507a6028c83e412583420c8c1f992590e12493401c801907a6478464685370bfa049420791f31d1e0d420d0c3d3249a00644a8923482c700e47ab817901b23f3c0c18163078e4aec42a41639f9e03f40c180391eae068489583c903c614440b141a188b23f3c01c86bd02a244b44a9847282c700649c895b5110503f60c180391eae05e406c80192caa031c37592cd0a221b343878855078e56d44619132805300e47ab83d503123acc36786d10d9a01fc06c92cd0e2203f48148029028249347e784592ca903f606c80391eae05e40de402980723d5c014819909b2068422c847501af59547e74029a25a019c01c8f57003244cc014818700d61b64af7824f1f9e065493540a3a25a0fac00c80a301fa373c4a9840f2266035c0d140fd80723d5c06e80fd0d8e1c440b181791aa23aca0b1c3eb0032103c2888519034a061c89940fd81ba00e47ab803b00e244b41f5801900ee21241c48411064644d47a3841e814744b401c8f57205203cc0b981810146373c01d80dd03521c3c38686c5257a01dc0b180fd109106a689680a31b9e037401c8f572052060497840a3a0520fac00c8953081e44cc05181a3a7e23aca081c0391eae05cc079913102064e246e7811d2255062601c8f57078e0f540b5c8551d65048600c926b07d600e47ab86f926fe048488c921f04d20bca090c18101dd0476191804f1229040e01c8f5701f603744b584f3226644ac9ce922b225a13241c38d2681fb132491540fb80723962077c0e10345035e288907d00fe0f9403380391eae) (q (ReplayFast.packedGroup 6 0x64966803a804700b400a800d005244bc00583e1030e021401e847903423f3c92a8063007e02d200cc00d00723d5c007912b008a002c0c38029225e091429692df0d8a008a00bc02d002e00540068029225e003c895831900723d5c022800b07c2061c00c912d048a14b403292df0d8a1dfc1d38339004701dc88880231b9d0066014912f07c200e47ab8019007a116423c81a11f9e1bac538877f0a2211da032c00d005244bc00583e1030e021403382450db100b600b8029225e003c8958319001600e47ab902909962d6437f878709620f1c1e483391d66349c4308dce802f00e47ab800f225601140058029225e00b481480f302e6132c00b8114805b003c895800b030e00a489780391eae00b428880891d6600fc016801500ca3f3c0a0806a81130f240f1406b801a00e47ab800f22560114014912f00160f840c384e7010a373c03092e10d8a05c403b93e109ba212421a922880cb003401c8f57005244bc00583e1030e0214078876b08b21194896803da45200c41958584805b00540068029225e003c895831900723d5c022800b07c2061c0428019005a103420a83c707da44b4033824525c24b343b28341007721240a0806b01ad00b6007912b005244bc01c8f57005a0654a918fcf01e2038c759803f00723d5c0788063078e0034014912f001e44ac18c800b07c2061c042876b0db21164232877f225a0e9c91484e909de4814648402d802a003401c8f57001e44ac0228029225e002c1f08187010a00ec01e8eb3007e00b46e7806125c21b1496680772666212489a83ed03420dec2e484c6807f0374081403d802a0034007912b005244bc00583e1030e021401c8f5701b20f24144803c807700e42168454805b0054014912f0dde048200ad13100723d5c014912f0016003c895802d20524fbc00a402d81e605cc2659389002f206c5ac400d8032003422c80171b9e008c2e6912c804701ac005401780e2003422c800f225600a400b838f109244d41f6837b0afe160c89b93fb0af2098c12e912904de443a00bc00f00e2003422c824f007244ac0058019004644b41f69229005a034c00b814c804700e47ab8045015601dc360824f005244bc1f0835d24a20cc42b08fcf007e4464011863703b5008e89b85630c0244d40118730802f00a489781952a6e0592006c0ab00723d5c007912b008a00a4897803b1f9e00346e7822b002e44b442481a2802f093c00c83ed08f248a41bd831f005a0e3c9e59135225215fc1319136801b00ec7e780391eae003407993ef2051003601d8fcf007e44649c190ad015e02ac007912b0016061c014912f00723d5c00c800d221e096c12e81b3225244dc00b938109ea1c4404480870a22288c0d2400d80763f3c01f9119049e003c895800b00723d5c045800d226e098c894819b0fda44b4032809d028244c2032c0391eae05e4120400d805244bc00583e100723d5c00684f5032a1444814817309e100fe00c825504a2095c894910f226e022c9c0403b80723d5cb2a803b1b9e03f4120403ba4aa1b1c966870f015600e47ab800f225601140058187003201c403b9333109244d41f6836d004718e43198480801f00e4032800f252a373c01d90290112065401f9131004613240b8403f81ba0184014912f00160f840c380850032144c0de80d51285008e01192951b9e00fc89a803b20520374030800f005244bc00583e1030e02149e6912d01460d9404c89430db21b7c28884ed0efe1efc67083c7081a18b4319860f226d028e94a803b20520264014912f0636008c94a8dcf007e44d406e8061001e002c1f08187010a250c29686d90dc2144496f877f0f820dbc67083ad09ee0f1c301825f0819026608081950112006412780d307e244dc1319469225100fe1c8838922624f34896403b9b9e037401c8f57001e00a4897800b030e132c35a8b588047003c0119131013240a4044803f032a0604014912f00160f840c380391eae0064030803b01ba01dc36086c70ece1d840088711049e069406983f107da44dc896831b22225ab42748607075900fe00580391eae3f3c0518dcf0076037403b86c1258e0cc401f40a3805244bc0b180da8133008c898800b005244bc01c8f5701e6132c6938b591b9e1be496681411f9e24fc01fd655225a116435e4023801e002c0c380391eae144c252803b21964bcc78c400f80723d5c0bc80da801744cc0518029225e002c1ef912d07c644dc007913100723d5c05b912b087a00540ce8483273e48a41d7869500623e9c89a8c19059204da00ac03902a1003e8988039016e44ac1c59135075e120c0a8400b801644dc0519131001e118c6e78015252a44aa00ac00b226e028c898800f08c6373c899837f071644b489a86ef075e3acc22c848301fa3f3a007c00b226e003c8948185014644c48998029225e021401c8f57003200fc6e7803b01ba432c07f86c704b61c4471e802303323acc814817309e6005201fc00b226e003c89480a3226600e400c812502d600fc12d80991c7905ae051913300ce44b40318fcf090644c401c8f57273a48a48958fa7087a2382092d133014600e406c80e11d664464043800d013306740a8403f801e44a40c28029225e021400c877d0e16008c35c8eb28047061401c83688017003c8948185005244bc04280391eae098c005912b0132) (ReplayFast.packedGroup 6 0xd7a035d3a3179a0624781400d82e6021c7ed8405004a54840088e550816029427f814f09ce024c00684250c7614649b195e106260b840c082410a4a03142ef87df0fc61cfc3c7806b1f4216d48bf406ba61a4c1c08681cb123a50e42af806b2b821ff2120cc6f19be300c5208ab302be16d474340c58a4a09445e889f11f4229b42da80971df900360128087080a05cc00880931fb6102c052814f09ce395421280c505c2004c0208313126e0bec00686a1048a204c29287dd0bbe17741288fa0818b168c3198025080a139c0a78173010e3f6c2128e552a420044049840b014a140427f80d30a32091429280c5048209461168a81137e2a640af87b4848b31bc66f8c0314822acc04b815f1d11031629285df0fbe1f9439f87cb0eae0314120c9f11f4229b4a688efe818b07fc983930d273215c40e5810d05f60784a1c956104f1004627f85010b8a14bc33a92010c36004431d4087804a1014a9080c502e6021c00d802b03aa01744a589051326225c41f8ea310e1031606280c10a1d053e0a780c1018a143c0a7801b00561dbc0b9801b00561014012824103aa0172120c989134e180c4c941c384ce070a0a7c14f050a476c115c519033a0c449a441b3850a101402e938323b6146418895b8829f17e411580178c76101402e92d90aaa009420181cb0b8a06f428c85a304820c4c1708017019a06742809479278a053c08682450d4606cc94c831f16e22bc46188c4d179a4b0c60641b3962206cc151873b0e8a1d34403868709422a5c6618cab287e2f920d9cb4103662c5a122d035265e25a40d989d5143e0bfc4f440178c76100c20280250b8a01742aa92d90482581428c850f240209e400b8d7e848314640cf830b0a1e200438b8156845700942fc863b0b96171404982390a3206f4115855525b2162c9b881eb058607fc185869b12d108e600981eb0082180c118c2e3177101060098040845717e431d85c5081610142e580a51caa024c012821fa6e207ac0ff860318de337c5208ab302be025c0e68e7283ff339c5248abb2b86057cae641eb8d1e180c5a641dba47252a20dec17f252e4f4a0d9c4a106ca390471441a9926a2b420d1c6a306ad06065e58c4b14fa2bbc29288c882ff4f4c919817e82671494099856e82ff0cb42ae417d8cc619a466440ab8a661572012c40503661324055817d1e4206a458885310302068c02d855704da168c064804d00ae014c00e801f2cc60dec2ec862d0a2218cc49c9431283e05fc0de84950a320c4c17081430d0e35cc3ff88050ef2597411b84210cf60a5c066824f0cae05a420c8fa3206a076c6be8db1004a1c3495e8d952086365c102903283b73e8c0ed81eb0ad20d944ea86db13d107ae8158399229a42047e980dd0d61076e0ed856d0732081484541db804a1c4c3df81db0c1615b41cc894303ca20820edc3e907ce46841028398837b146c0a7815709fa0bac09b41b38a6206040d1805b0aae0084b3183bd2c3906a629881810346016c2ab8633030209b40be8f21012614c40d1805b0aae168c026805300420074055966306f650c41de94b9006210840d2ca0f143a280c0338ee883470604298855d00aa0164027826d02fa3c8402e8093003e4f5c2ac801d0156598c1bd8633127206860cd8f392a8205a2018cc0b14fa27fc04b8c190062238c577419b80ce21a20c0c1810c66060429896632862066c85583bd252e15720cdc9392652066c29895db09824b920cdc1810c6624e4a18840b0a3602ac2989663271e066c1dd84fd01a608d40d0809106a5068629893290ab9066e31989390a6242ac287855d019a49820c0d41d030222b20c4c1891dee0e1c69e4189870a0e4469a418182fa18ec9c7840b03d614c44958557041a223caff8889257d05f631c817d283a0834a0f8637127105f631b943080630074018940925c902ae29880ab0aba155c319893928621684b12926128123e3a055c531015615646c690aa815714c42aa817d09f2372421780aa82fb1554298892b24c222ba0b9c5cb2ca505ae10f893882cb583479040478ac6011a0b1c1b901fd049620494d682433c3c55581cd167104561b090e2820719d433885d281ff08e4a778fb081fb025c478817d0e0e1cd2071c01315a1036e009914a81af1a945c140d580261a9c05bc6ad177902bea919616815713742ab83d31109028e45a869f05c902763d9875105f1026633e8e5a81170bac56c4077a33202848d48e1480d717646d5805d00d6172c38a864b294101ae4e589bf144a08b41d281cd2185019e50e836513fd01967a68f5f03fe356a022c6a5159d00fe7068205232100b60168a86807b406485c403b874a47f2016d1531f1200b457f803b16fa004c95c85c917ae3224ae48e65296900ee0168c87182216f457f81cf054a52cc805874119161f34294895b191100b657f8f89005a3e24a398b7d05c6172caf9901900730bc4005402da8e6172c939852f23e6213494b89811b22171a014c1cf149d008e116829106d5006659682e31751005e1758212802b47e478383c9241d004605e826b2445002e005907c801f1164282400d87fa5782005c015001a003c895800b030e00a489780391eae005c00c8eb301b20f2442a80890d9e1b2c27492cd0022595413e4019802a0034007800b030e00a489780391eae008c89682450a5a))) (q (ReplayFast.packedGroup 6 0x4401d85c500821e643c687e1201a010c35194e7144d010e19c8a0113ee54644fe40418082403419c932e80831a8c72495be802300ec00a85c50b9610140128093008200445208a0313fe283c512801706724fa43f1878f29cd004600a85cb008200ec20285c501260094021835d0b46004400680a3019e034c66f8c4b19362ee41b283391982354455980dd2c66079c24a8387092205c49a640dd8f3a1d14a59868e81a7034c6418e3b1709034e069892306720e940d58b6e81a7034c24f8b9f0ae21f5439e820f1641034e3018525074a4fa4aa180d30fc605dc98440cf802a172c2e2804306ba00ec00680cf0f7a4cf2067c0a3004a00542e585c50076024c0208405019e180c29280dd185e3844aa1815f1795037601280150b96171401d80430126028c202800d002236ac009835d06ca0ce43de82eb05be32a41c38e0481a70e94b19945d27d1033e0098cdf1896326c347833902263e1c60140a38076101400a85cb18aa317420e85c5012601040128c6f0c06149433185a315ee028c5ba81e5051a4d42051c0150b96101402185c5181633ac1ae800d0f79010600a85cb080a31dc051803b002a172c6518339002a172c01d8ca319ce107452480430b8a361c1ae800d169a010455f87bd177d028e00a85cb18a501ae33186030265010e02180150b8a06f2021c015001a1014012804307ba0f0431981048087005431980150b96171403580930076168c008800d080a0094a5386390146010c03080d3233a46848d280851c2204040679485223a0f5c10481e504c215548c492e1232e050c96681491fc614ec7b840cfa34a46848b185db18de337c64d84cb067224cc79380cf2079034e02180610022005431c80a3004a529c2e2800d0c5a034c84f90a1214a021408082570422081436f907521021efc94d94852136421c34f860c81a7010c00a85c5001a034c1088205043643e48a680dd2389034e0218011002a18e40518025294e1714288810101a6037c102914881bf52148bc8d210e22167a069c0610a220844102821b01a643f48a891c901bb0bac6bf40438022005431c80a3004a529c035803b0b8a172c2d1800d080a14446d38e2b1c5e389c70880dd0bb63794a4288690aaa010c70d40dd9c5631bc66f8c9b09960ce44998d8f1e4e033e6548171092a1242051c0dd1b4e03846fa406b802a003403580a30c6618e408280cf01bb037c06e908a820b04141f083e923fd04168fd83e3240d033e202805d014605cc00a863900d601842e2800d0a2205bc08290a1229a468494d91e5030a42fc067416f880a0174051817300d6144400680150c6618e40b78101040a46820b9c07f010a49d477a416f840a05bc13091a48203061c0c681930322404484d8fb70202580a0b7c0610efa0814385859f21150416288840500ba005403580a30c6618e42e28105029f35fc94d965c820b01848a49081223a45440c380d384ae502c067c70b0b3d028e01294a680d70094a5380150c7200446fa840500ba00447138da701c2003471580150aaa386c01d85110087061c93a8d35008602242688d551b1e015c7c6403b801a592a00bca41144a0e945014015802e005426084050c96155ca8480c5007500562028017098200542ac8557018a014e94b8352802b14d400b80150077130420281d52c75005600b86530a6a0074067855f00ae14bc9e4801b00a605bc06995e70a6a009407f852f2792005c25d8947080a09dc28e84c5002200342888403020a0c4431b801522f627fc4e7883313f90056792801500d600ec049406b860240d46f680a31485005642c806b0e320c0400a410584ee14d407f90650a5e4f244a3851d0c760c4c2fc862b0286093c6b98fa3020a3c9403589a9000a081c81a83631bc504162978947028635cc18f88f31352001410389fd06ce378a069c01106160c340a6840b270218ea067c017098a14bc202805b00ba024c02a85330982593c00e84bb128e14d4008802501a605bc06740d380ba14bc4a382770a6a05340b893c91e7200ee5208a25140627fc03385b50075033e17593c90b390316b038558802f003428d4011801a101400880170ab2157c329864b009e592c9ea406b948228744e58a25140650b44f040118022005e20592d68023172c319800d0b22192c2e2817f0ca2425494a922f0096575400e801f0c721bbc2d180110296146a008c40500ba024c00880130dca07d418981a52c060412008c40500ba024c012800d02de087c17e906f23b100360068011033e4d02008c06b0b9600442e28093029e0094202800d1aa2005c06282e109ce395421282450a4a033c0ff88c915022a545ea8a98819f2f8c5f4856b17a1031603580878c720c4a035c017001a18ec1159340802f00347da956f004a31a42e291f32982016c20280a5019a18dc94a929702da3694a8183528023101402e800d010e0094008956f26820334067927525ae005c63481b30c75005e202805d252e14bca60816d00b636941a994ff0c6e540a008c5c5001a021c0128639002e31a47da400d810e3f6c00680170c66021c2028025001a053c1808fdb09fe004400b95e10d46017494b83770a02102c06982752c0a4b5c72a80a50a3201ac8c18189018a05cc624418998e2290ca998ab482e70c4c1708525018a2bc44648a7e818b1d7c25381892a06) (q (ReplayFast.packedGroup 6 0x213a0d1c6a716e106860cf801316d20b8c573419f978e2b9c8a082f113f645040cf93070e76310c14781a116d21d1c17f82d928d6234461e41a1988630cc942849505da3c244548c131b760c7a0cfd27d14ed0656352873082d705aca0e418dab262ea20c0c32f005903de2e28ade807344fc0c0803901ee55ac9dd8b2d0072172c59288a115ca168c325819e81ef06549dd8b2d00721c242e581d7114206345728b2705e23b4c86e8365161500e60c081a1283a4eec59685311256065495c80f7158e2c9c0c6803883434eec59692b9032a2c9c56381e5164a22840eb85ab007906560ca93bb165a51ac89f419f9da63bac60d4195a7760bc45964181a27e06040c6c013158e0b849dd8b2d14a251ac5938ed316162b941b28027164a172c80c81ad0fcd06060c08b27031a4eeca328b2c831b060459393bb165a49cc0c68193898600b20c6c0cf12b22b1c3478181164e294411693bb165a0634585841b0cda040459285210fae1d446bd8b2e820317248f99297020106360c08b2727762cb425e9272831316f4a6141818ac24eec5968181164a172ca398ac7203200e60f280388303150434793bb165a2944597860303022b1c95c80cf1142168c3ed41818d1e29440bec5ab1b46245ca454177851e074c98387410e761f843a691730d3658220b9c2e30de105be35680ce82a7004c1718bba82670a040e68e7929c5048e2db81d10a9a399414f40d3822600b2067cad7015302a400982e316ad02a67eb80d3015200b45e28ad71da6033c5ef810d0932106c7bb40d395ae073453540a99fae02a406985cb124258fca398101026502a60918bc517e62b5c054928516ae0b8c3f88ed305e253ac5f78bdf17ee0d942ff91c3075e4752091cf3717ea11ac56b8f3717ea12543f88b5705c62fbc0998bf30b5e29aa069cfd701a602a437940d397da034c3398122829f0cec2de81d1106a1902099c13301a62fb2099cbef16ae172c4908bc5035a2f7c1b290190fcd034e56b80d30b7a2f12069cb5720162fc41608bf50a52034c5f74123815220da080c5c72805037e0e887c881a72d5c56b8a6b1d521902054ced317be0bc424a84c302022f14016868901a6037c5f787990cd20d943ec80cf02462fb42e58bf301522fc4298823a82470cf41cb410197be130c016841b15ae125495c8b57019e0b8c08691ac81bf1254016841b0882043406740d395ae2f1406f802c819f0bc476980cf01a62f7c2618bc5005a2b5c06f8bef02022d5c49d810585c6079400541019da6034c183961701a62fdc183867300263b4c5ef80cf178a0bc4261802d15ae037c5ef8bc517de0d944f681131efa3e0cabf830f09de25c41998be681a73b4c5ef80cf178a0bc4261802d15ae037c5f7836501a6004c95c89ed02263df41d792cf1ef22fda06fd4e510b62fb42d18c8081a72b5c5ab82e305e22fbc0f2800b0dae0c4a067c2f1250a1fc45ab8bef03ca2b5c035c2e300cf002c02cc6d712760c4a021c5a71e0d0106aa58a1c807750dc02e4031878e02e2012d68b2989005624887bb0afe35b2006c00d1b1a00c401280150b9600ec2e280930b46003420280410022016499e952900ce010c1b28ceb162a044c6a88a95012e054c00140438c06010a033cc4b06ca330202cc0150b96171401d809300b20094202800d0b4601041d880311aa2019c62a8af7045e247462c942b17a1019e0be8067002619ec9608259067208e40358525026615bcaf587d502261cf43ca95132502073454a406b802608c4347406782fa01ac03394cd03d64dc430183392c7a048a035cc9b182a1a3c6cd8c0280cf1494099856f0a7a57ac3ea833902261cf43ca916680b300542e5803b004a1714049858b00871b940c0404180ce290452489bf00d608b44f84031802a171401d85cb0126168c0068405085e10a401881a513fd00c6021800d019e19442ae9295086a10a420292e500aa01640208f391d824f7c006842f002a171401d85cb0126195432690570086194421a8429080a05f406792e50aba01540129295086e58b402c8f391d8218e40d0851b092a0cd420c85a3032a065c0a6898b04b20b8417a87750062485416b40cf801a10a42028faf24ea1014006803b002a172c06785550caa10bc32690570852171404985a30c6618e496c81a501a6037c3fe80dd1dda3bcc2b68eb481bf3dbc6a982051eb1034e06980df1ee23d6c1028d5481bf1ff406e8ed51d6e081469a40ddab1a025c83640d3a67a0ce467540cf885219440184043801a101400a85c50852070c021962d03ea578cb2e4043880a00542e2800d0852070c0a74015802a428c0204015880a0034021802509ba4e8400e9409002a58ea021c429064900ee01d94c10022101402e81cb004a19f40069409252e01049f093a108322c440d180a306021a8c34387ff0f2a1cf4ad4861d087e110419c8e171e622be2020c405004a39aa01dc40500ba154c2aa8011004a00349318325110a161442b4011801a10a4472800d0022101401280158a320ada008c00d004a4bfa006c025002a168c01d8011001a1a3c17493690d1e1a8c64e832f189900360068405002201740e5803b002a17142d180410086028e00983d080871a8c0218af915e22b745918b0702be4092021c781193226b45ee400d801a125428d4041802200ec8608015080a) (ReplayFast.packedGroup 6 0xa4579817d004e1f1c3e8868f0fa61cdc81385f90be208a490e8247216a09ec1bf852704fa42c2035c06b0066034a035c697008a172c0198133250a2bc45698b3906ca009c52c40678d5a00e2022c033291e04dc89f4033826648fc942806b291e067c0199285172201145c189df0d7e29940e68dbb09321cc2022c0870d26193422740338d2e172c0eb80330342019c099948f250a01144508327039a09bc24e8a90808b1a5c2e580330342019c0438133008a168c91f948f250a08bc14681e505c609bc7bf838d21b508be0d08b8d176209045d140338d26193404380670d2e172c09980450b4648fca47928503ae074411780330d4e368c3e787d10f361d149ad8b71172a3fdc13c403383a200cc52d8a5d14d209061b284ed093a43dc967910280670744171803305663d22117c22f1b46297c0198a74845f07443e787d10f361d149ad8b67045e2e2c7fb802c8067074414681e505c609740058f7f00663762043c241291e4a1434b827d200e021a144c2ad114109061208133247e4a14035c1e500d50906144819f247e1a5ca479285175a2e4453285550c5255fc12081cd21ee12741614289833e0a2494282b7177a1a9c161c1b3174d0adea47923f0d2e55fc942827d051204cc28f8541066a01142d186930cb2075c19385490f8e1f443e987450dfa168c5a78b5506ca18e42b988f91b7d0ab6353812085130b8c14681330a3e0cd402286970b4646ba13ed3e704f90a169518312833f067c14293e7250a09f2142c62d291e4a148038fff280a0c4a13ec31325464f9213cc44f170d067e0cf92850d4a06cca7b42679e5a513a0fcc49927f9067e9428697247e1a4c32581330c5a067a019c37906f600cc0fc419f83ca0b8c2e8800b1afe1572099c697247e523c942826700ce067c13c85cb04fa2e94679828d05c604cc61a89c9058504ce2d1807102662a7a13ed285291e48fc022826700ce067c3538cbf176e33dc624849d05c63e044e48e21058509e60338267008a48fc34b948f250a075c13c8cbf176e33dc09082e321be1274624427983ae168c3538ba5231e09e417190df186a0dfc1c690dd1bce36e20cfc06704ce011434b85a3247e523c9428335050a172c13c81d7033e2a9c5498a6314f2074424e9574833f099c34b82850b96075c942923f0b460114033833504f2523c0e6819f05c609f20cfcdfb033e437c24e8cb4850b019c13386970b4648fca4792852afe17442aa8289174a33cc61a8285153d0a2634b923f0ba21554133948f250a1ab465d8bb3155a1cc424e82e3039a437a142c28d05c6073409990dd070e437a13ec6a7176d09e65d28ce9153e0a340e9968884ef32fc5db8c991892106c24c82e3235909d61df93a084d70a044784267a47e2d04069c26500cf523c09b4045808a48fc0698b4100ce099a131c15102ae50441354067808a48fc13180d31606019c34b85a30b962ba4598833d24ce1e643e688a714a5034e1318045247e09cc0d98263008a48fc35380d284e728f40898c9881a7034c51542678d4a2cf2033c0450d260434326923f291e32fc0338c7b0ff2035e3538cac80cf523c91f8045161e044c50c4045808a035c033826304ce06cc12f426785c62c1a033c045247e4a140f2806684c7043413140d781ae099c0898275036609ca13ad48f143d09ce133811301ae09cc24b8a3084e7099c022826fa47e4a140f282e3001635fc0fa86d7003e48bc703426781ae011434b948f162e06cc01c826704db106c2e58af1167223aca6d94b084cf06cc89f40d78366099408980d7291e0c7c13384a31429099e0228697291e4a141338a1703ca0b8c2e5800b1436179ca2a4267a47e4a1412ec1e505c607440058d7f21bd035e35282650226011420d869701ae172c35391271451035e3538a2c808b099c12e9285008a035c0898ee681af09b412e8267250a035a136c6930c9a043494287f904ba099c3539558808b4a14133825d008909ae37785c084bb1a4c0868659247e1a5ca4792850b9609745618acb157a2b241b2826304d62b0212ec10d04ba098e349864d08a10976133825d04c6101412f42638d2e172c942825d16fe2d84a47810d16e60d4419d89d304c650440ab88611071097634b85cb0d26196491f948f250a044c4ed89d504ba273c1b2826b893209a619e8c7884cf1a4c086864d250a2b4c2288b870226278a132c6a70071098e086815084bf1a9c016425d9592044c4ec412b8d523e4a008c4950e9e497412c84950e9e49740d784a102560bac12e964b07de004212ec2110cfd004605d81d7002201dc208412ba4ba1d3c24a812b24ba1d3cb25849504b752a494a8457023248ba0d7c1af05821d3c65c800d0b6106be92e874f092a0bac095c2590256391418381af252a113a12cd64b2682209c8e682b680ef069c2f483490232251403b4251801a3fba127d30d019d09162748a2680bf017c7868d4684832ecc1b28b9084731ab45d642338d5a2e42118cdb50f3108be5b385bd09863bac3f8864d174a114428f810d0eba033a115c01312222e4a0b5c5cb02d5087e35380ce824f07441518233024e1d0a108ce5d00b903be0c280ee841f179c13941ff8b5224ba003c0e7000d070e432937c836722a409bc4c510ea146ca54922f269200740ce813682c330940b041aba8be003498841a5801a))))) (q (q (q (ReplayFast.packedGroup 6 0x4e0c3cf408983f64622031cc3100c6022467385c3013607643ff873d01e6336459181d101b103ce04d808919ce170c0318b2301e601745138781295a3212079cb230112339c2e18063013607643ff873d039603669838bea81370224673801305ce2e82044c09b29460224672409b80c6337404d8cd901b22e84009887505de334ca438cab03fe0d9462f80df0986069c14a40df86ca19a403182691909036604d8cd919ba2c8c06f87d511d63b4c655409b99ba022467285cb2572520480c8ba1195606b4aa240898d5a01e4669406380fa339c25385c3095212846428cd319563a3c4008b230146043419a80631bf62a6a03ec495004d018e66c800d26bd00deb00857b0486432200dc0eb003500c60c193172ca9006e3778ee524724f9402591bd1f0a006c8eb8031238e01f4387803723a6050478b90971a660b1a01bc317087a0dfc28390968063006c8eb923900964f9496b86ef006e46f47c291d3087a3b9484b81870a26078c04483c70062473c91a869728864ee201bd23900963e1401086ef1dca05047f890972452116425d96550dd61b3422e885480371bbc91c804b003634cc7c2401b800e48e40258f8527ca46f496b90e3006e008400d801f07de026c8e38375090611c4aef88bd1fe2474ca87810b00c603c421e9389141a002c4fa86e303620cdc357409ba4724f948de8037003a1bbc7728317212e036404d905103324a4443384c9239e0f7c1e4889d074d026e00386ef1dca48e400f93e5237a012c7c2909701b20c5c96b90e3006e03cc13a91d30282254c7f883c7023e026c15286cb031651dc8d889dd001509d624a843d06fe1a5c3b9803113fd01f696f92cd183a474c0a0807d1fe1011e27a804684934a5ca04827484571afc0be41f791160a8a0c9d1d70ace47120b7c49d0dc905ae0098b9f05c62c820a9c287062503360098af705c62dd2056c1531f250286480822a810b16ac8f7408395ee272c04b8a5681030034a9586a91f26561cb0f82a280ff2c140f38b20800f02140038081010601fc16080130d4623647fd889a810b001c351807f03a2226a03fc0070d4625f4042800d000e1a8c03f4085800e1a8c354899e80ff1aac4b6407b89d2486c211866906ca1274a6c40438f1e1d52003c007008601e626280268087001c41e8043132201e44bc800d133221bc03d891b112a020403f808328421c1439987e10c62092203dc83d10de010c4c8807912f20204042807f0106225446a90410ea61ccc3c687e104fa092c84685e280f3010c4c8886f282a1f9439b87908087225441e886f010201fc04188d51cce1d4c3aa87330f1a1c1c6d4942112f2246c13e94bd0165001e0038043053e01e4353894e80f3009c26182f11da601e43dc875700f6399c050407b80f21ecc3d1879710fe21e443e842309d252c41be807b110d028603c87b30f461e5c45f88c11172107427494b106fa231c03dd4e506b501e60408085281e486c4844043800e0204042896712823b4c49484230072134c3dc80cf0eae399a003c29f000e05bc003804300f20acc01c4079810201fc73387550e0e508435288408087009c0c986ad000f0ab44b08007257216e403c80cd28d61a4403d835b0cce192c49581f701420ee41ad808100fe020c02180ad1cea3abc9829346819b16e403c92b9004e020403f80830d162b7c80c835b0cce35440508043015a39d475784db02d5010e1ad80a100fe020c7678eb1008502b603f85650ace3be42f58e908143021403f93971d7101e6a17864d2941001e05680270d1a1724344835b0cce001c1db80cd0c661024a4680a10ca2007403c40cd810a01fc0418ec91d3e18cc9f98eb8800f075c040807f000e01ec0668e9f02d60aa473a8e7303fa39ea154c651260a136c2f78635062505ae9de902c819b075c040808500fe020c73b8ec31d923a749f784db064e39a4a1e82ab1d5d01ee07282850149001e040807f0106004c0038ec31dae40da003ce9f000e033418389eb2059001e74f8013010201fc0b5959700f627ac0b482a9000e39ea0b5c08100fe350c20b8437003e05a40538e7a815b05aca3985cb2896185c2dc85310aae124caee80ad041a223c95f8308855b2584040808500fe020c156803912da033c4ae88311cce1d4c3aa87e10e0e1794a0a942106b6255401695390f060402156c2ad0d4e2362159c6a711350ab6013808100fe1a9c44d88411cce1d5438384c32842247a14fc9a50d4e259a13ec335010a01fc0418da912f24f8c1a4890284f31604ad941cf9eda1aac35182c10592073c67e8f330fa21d1400980392b92033a0e7c6ab0d46073c1608013019e09e467b8da30fa21d14983803884f31aac33e80cf039e451c16082c9002615045258537045200e40eb86091ff602e419a815f113e54c2137c2c900261a1ca3a863d1f4909761608cf0849f0c147184247849e00e2122c321298909062488e23091908be7ce8ada833f1a9c5a6417d85363e4a046c08d076905762f88e4d0be9013e22b804f250504deab9863f199104ce75e8d3b040a3b62069c4591e5213b4122408783ca4532013c2f1004d01ae3538af0808b19ac16e403383a20cfc14f87410e861f340ae40298a6e15fc91a85ee804f04cc34b80450066172ca47806b161a147c9428ac303ca0c7c58b85a30d26192c91f81d7149e) (q (ReplayFast.packedGroup 6 0x28607a8ada8097004c80c802500ce026c17382e103ae012c37283610126525ca4d404b83ae26d415e82872472012c3778973007206c40f280a10b5616d40d040a183ae42e475f8f61218a421204dc00f05c2026c03d80b6813700941738067169a019c0068264804b00940338013157901ae00693ba804b009403c809b002601ac3518ad08137004c56980678146026a012c013004a19f404d8ad3004a19f404d806700260b840138039159e12f4261800f28d62b0c56080b715963b7c564402580d60094071406780ce1ab40cc406b85d201aa033c67d00ce026e03582e300260b8404d8ed300f6003c05b80a117622e1c5b88b9503a2062205bc5cb0d22193432587150aae031494b940903aa4ca41a982af1d024e8204dc09b05c6004c05b80a18d4e026e01382e300263b4c03d84c5005a297c0e682e300262e2c01384952b2a36ec4eb406b85c6004c533801305c6067c171801301362eec0e6800d175e003c0358b850dca0cf4ab389352569026e1718013299501fe0e6826a80f7130c013406b80260b842dd81a6801f01ac013807b0142003c171809b05ce01fc582849901b2272c00982e104c6043493f87930f5e2d34277822f24d101fe03d806b00260b8406a807e80f701ac013800f05ce0b8c03d8fed23e901fe0358027001e0b8c173807f169901ee0358027001e0b9c1718b4d001e0b9c0358027019a0b8c04d8103160a0ce417080db00f60d44041811103ae0d84752410380d6009c00782e705c6004c1708b4d01b601ecb25880126364d24242968a81b7003c03fc2e304c9003e0358027002601fc007819e80ff01ac013800f004b1aac0cc400f80d6146c0358027001e028403d83fb00260b845df80e313c22ebc0e886e50b7a00940ab81510dde05c4241807f02ce214c202955e804b01ec1fd802700262efc07189e10dca2ebc03f84051fca2dd40eb8a67067628145588103004901fe00986a5110101ee1708027001a146c28084ff00f6055c5ad807f08224db46b48d3728c101fe00982e1017a03b47a0407b801a009c075929525ae5182007c06b001e146c03d800f001a01ac170807f08b2004c013884313c2098ca54804b2ade48e2007c06b004e066435580d900d6009c0cc84e900f601fc00980e3001e036c71c821b042a08248d39103253a456206dc0eb24724b5c025910305323e6a03fc027002601fc90b816f003101fe22c802700260b8400687490942126406a8b8480f701ac01383fb01c6004c22c82e100f62e1403f80d584b6592a03fc06b004e05aa03dc06b004e0fec0718013175e07440c486e480d70364009849500fe168c06d8ed30986131406a806b00f62e8c01c802d16ce2e2c0e8833d1fee1e644eb87cd031501ee2d1801300f61d24119812b047252240e886ad067a3fdc3cc87cd13be062e2a486451b7501ee00982e128d601ec274818b15822b2c55e902f1591062e00981a300260b84a35807b03162e045bf851f0f4e0a3c5a9418b80260b84a35807b19021a9c5d8407b863e2e345c78ac316f2074419e851f083a4bb42a4406b81aa036c26284c300fe3b4c2d1849501b20b84171818b28d601ac18f8b0d161e2bec19e851f0cd610743e2829115a901ae170946b05c600e4035866d09d2108c17181ad036a2cc40f2836500f64a1c1ce87a50fb215d42b985f90a3a14942f7868e836b19b4171833d1b020d940d8c6a7168106b65808b0311d655c4943418b81b60b8c262913e81ab036c262807f1da6168c24a80d90b961d2406a82e30072062c3568b1283170b8c17094e503161ab459e418b8cda13a421181e506ca01ec943839d0f4a1f642ba85730bf214943c240d580fe036c2e584c501a904ae3568ace81ab004c06a955a81b7036c095816b85d206b2095c0db0b5a0ba4171807f0b46004c26084bb170a02840958c81175d04ae06d82e300260ba400694cb0159036ea5580db07f6003442140dba95612ec05084c1013601fc58280db001a3f8206dc5a3166e0d84a61409b80262af417386e480ff125406d83fb01361b941b0816b166e295c2de812b031612dc582833d2ace444c03f412b898212ec0958b0482d7036c1fd809b06c21b9400982e3175e16f40b580db07f6026c0d6c013034f0b8c0cfd1150031062e00983fb00320d840eb80d9014213a428291088137036400982e11da6131442d88cd01362c64171818a8137004c1708059013505ae26084bb170a04aea6180a081b7004c06d84bd09762d2c00c812b05c6004c88a412b81b612f425d8b4b0026067a06dc16b01b60ba45a5800d0255036e0d3816b00262efc06d800d08d9069e0b5801305c60b9c0d3819f833e00620d3c16b001a0b8c7f041998026043c5d4416b81b2004c17084c510b623340b5809b036a2c64082818ba9a613ac2778b8a8137062c10581fd013644220c5d15f042e088410e90b71bb64e0c891416b85c21a44325885b002635fc2ac40d981b20b8c173816b004e131401c81878d4e018a085c6ad163d03ce352806281b3004c0798b9f01b2004c0138b9d098a1ab45cb40f3802603ca06cc01301b22e7c079c2e91589036600982e1004e51ac5cd806301b22e645b28ed3098a130c5c48b971dbe2dea06cc06300260b84a358b9b0b96003434894eb172e192c3388b7b0aae2e245b283351cdd026e1708dc322be) (ReplayFast.packedGroup 6 0x1714a7c85a3001a028c0b9815b069217a408694d707b6473424a80d30d0d056e06181fd010a01742aa815b092a12846ef81ae82b707f4051800d0186168c2e294f900ba072c0ad417383fa030c2e294f90b4600340518085081206f402e81cb0aaa03ec92d817302b612542508489035d05ce326815b092a113a061c1fd001a4ebc06180f723e60c040e594710cb600440cc40c383fa030c3a5940902e61944a5b924882e707f406181ff04120c040e594f9001a028c042941923d209ec0ad84a9019e00e43518bab154a05cc67e4209850e3a120ffc00d0a6256dca0c820d061a4a8c8f441fd8582300412e8187880a3d520b0c5a302c105de2e1808480134984004410b841e07f206fc33b010900a606f81ff005103ce9c793d90a62109c469853e81bf042c176817700f63b4c04280f301be00e2079c17700f602140858027092a004c0798187144200b466780cf004227bc665417790ea042a031c5bd010900a60798ce317d200a41048cd6805300a40498a991642042c00981d30e5900a60798ce315322c84085801300c62fa4a67800d19ae00a40bb8cde821703cc08582130416338c1608cd4841707fc109820b0216335c0858b9f042a02140a7840518b9085608594ce8427042c0ff8ce302160822105c10b03fe2c82085c027098a082a06fcb0902162bf4010946b16362c7419e8e6f01bd082e0c3807b1da6021401c8a21172e00b4652828d022607e43ce8745001e0a72104c00d299d07fe351806283fb5a0c81841e3acaa4ffc42a41d98ada024a095c0f1025506c61c3808483570e3404241a5867a02120d0c5bf147d06260c48360832b051c37782fc810b065403c8195010a0bc4a358dd6810b02140d88c48810b0654042802103561cc2042c195004e06943538085098a00e2042c1a1034a1a9c0078a4d010a1f443a29307032a009c26280ce834b003c57881a1010a1f443a281a483ab003cae4873b0e9a03d20d8c6a7186906ae3528195004e1ab42628c3a834b2bd430e4195834a06840ca82c1034a065494c81670ffe0b2400981a10c5e4de20d2c1ab032b314c0d28194805310146b08677005244820d2caef034a27fc3db801314fa06840e98c53109e2f2c98381770e82312c3e687331b4610140498c0b0606292a0b7c4a702dd006e0a5801a835b342c52295791b7500deb008037047e3b4208ac1d70229068e330865d2a0e408c4ed832f16d5064e078815083231aac3ff8039103e3cda080c73d0d5219f4080417d80724c1c067410f8d5205f205bc10d016d0406115931c81531aac9dd802d021e02a44ac8781136e27e480f8a1481f710a494b9409049254fca3f40e9a9224c1c5a840d38ffe1cf405bc6ab048d008617885cb004216e400686910c9a192c33883ef01f6155a010c00f004e03a4a3985cb29025044a7582f10d22192c38a94090aae00846b4819125d2072c05b810106f2406424a800d00160bf4069819301ae271c0d681b113b503a62e594eb05e21a4432587152812155c6b4819103460532069c0d31e5203a450f41918b9618ec95c820f05e21a443258557252a348a010c021252e58fca12963a81f73a0407d412b832204aa0dfc1e515a106d6a5684c6836750a48a540d7997e035c03c80930d4632fa0d8c28d04be36ec70c41ad84e609da077c18504aa03bc38880b4834f0d1c05541a3a7064f9c2af419f8ab200349c18a5483332d2c0add3bb1e62056a0c5d4fb00b90626351812082e306240b881670ffe1e5439e82c90026062c02e81cb260e126c0cc829b0546191c0cf86a909160034a1a419f8f0210fc19c89e483332f3c3c089e6831706240b8818b03320734542419982e206240c581cb23e6066435481cd15110666297818b039615741a6833523e61e240b881670ffe1e5416480130f0214bc21f9265083220b4925418b831205c400981670ffe1cf4983816d05461aa4245418982e214bc01d816d0026059c3ff873d03964c1c354958e82e34eec0068fea82df12a401641678cfa05bc8a3808b02de059c35486a30cfa4c741478f2b198e407c96d416f82e205bc25d816f02e20bac202967325b202e20b8c16f0d561a8c33e896f154a073c98f8171092a567c1758213042105c633e86ab0592004c3518aa5039e4c7c0b386870cba33dc2e291f302ca124c909822d05d645ba0b7c6ab0592004c351816f1966197c3a7868682df0034009816b880a06fa0b3c6a315ba1a8c35580cf0d52301c0068bfd02ce05ac5f284a1179905ae355808b019d059e0e8826e82b71aac0674007800e35c20abc007091d05460038e008257001c3b540b5800e02d2081c0070dbd038e00386b681b7001c39c40d998de2a041168bd081ab15b48c440a18ba600342ea409ba37a382c8e34033867e074400780330c8a191c2a5911317a5019e3a687af02be056ca0d404b839a55f2012cba9172612745b7400f804a019c00782e103663f82012c067227e003e025802500ce026c00785d3004e3b4c03d84c5007209945a08b1704da2c1a007c02505ce0b84a3586e50136019c59b800f14ae02843098a611cbe0e74066833b2ad21f3c3c793e313950286033802505ce295c04d8361169a2cdc02585a30d1e3a4c3e3874d0141012e012806701360b9c00982e1009651ac59b836114ae2b7c372868f0b7a3a4c3e3874d169a))) (q (ReplayFast.packedGroup 6 0x566401a828b1bf6048c435402b803e00ac017857703824a7a008c085252a16f40e8806f2466371c00790e30a82004401883508023125404292950b7a074403792331b8e003c8718541002200c62028031062218ea018c4f50b2620aa008c6bd246619d43764007810a16f40e8833b000e004487892951b8d004600780850b7a074419d854d0fa21c840038227044a094c0f087cf0ef60e6c24a827b072a0f1c00b80310e8a1e3c2a080550ba6175c319805f252a0d4403e801108b60b2c6e2819d268101f69819444802300a491594e714c20044660405fa1b636f48798145027e0f9c7a58fc520e6117c0c94055810a16f40e8833b0a9a1f3c3bd800700fa0e6a003c1d1010a16f41e3833b0a9a1f3c3bd801700621f3440287d10e8a1c84007854100aa0e1ca3a80b5018e088c07080070d1a214486d863901b60d42003c54103a202142de83c70676005c2a687cf0ef600c402a87d10e8a1f34402800f070e51d405a80c70e42088c07081e100ea01c42eb86390c66435c864826107ce05240a1805f054e3f040c1814f000d03860f090f121aa0d4426184c109ea442c2cd81d8818f02d40e880850b7a0cec2a6800f00aa01d403883c70f9e1dec00b80310a8209ec06390e321e223ec1a88fe9088e113415d8f4f2216095c1f38143098241e47e593bd030607c41528006818f081405a81d1010a16f419d800f00aa01d40308541018e436c858868d0ba6175c2b085810c5a05240a190f31e9641cc7e2825707ce060c07881510206001c23084670f7e0a342a2860a818f09ec05a8071078e15041a88fe9018e174c34684bf037a149a063c541078e0d4405a80c70b92036e25f840c818f02d42a083c706a2111c10281d1010a16f419d854d0fa21d14007805500ea175c31982a30536053c145839f2176095c1f3800b028641ac7de8183000d02d60428055070e01d4030807103a216f41e3833b0a9a1f3c3bd801700621e3c00785410302441405a88cf21a6437c7f48279258a441c8ba90e907ce031c07085d70c5a41dc0c280ef105e036a070c351010a0e1c03092732d42103444687f50a2243fc7e4818f28161c2c2cf9076818f15040704055810a01c40e885bd078e0cec2a687cf0ef6005c018800f0a8243ac86e90fb07263fa424a80b5219e21a4063805501c3174c17781f4818f431c04240b58c72009c2eb40558ac23fa41a8800f21ba021403a806100e209ec4348581258a43f487380550bae18b40ab90f920ea0004057405584ae0d4424a92732d42103444687f50a2243d47e383e3031e02d43888f9120e900c6042835d13921af40d78394802f074404285bd067615343e7878f0ef6150400b845903a202142de833b0a9a1f4439083c7001e015486d803100e2052c0a2813f0dde03ac1138f4b09223f148398ea52b6a060c0708511018d015694a8030802f0f1c042835d036e0e541c98495035e0d44b469253048a139402a9445081a548c915929101720f2c53088532a72005a0d7d0f11e2a161c0d790cc806311640e880850b7a0cec2a081d7001e06ec86d8dbd030201d40a481431e9641cc7e2889102f200c20ddc54103a2075c04285bd078e0cec0dd81dd06a2074404285bd067615343e7878f0a82075c61680c3029e27844178a6683bb07fc20685c903b907fe042892509720d440c041bb83a202142de833b0a9a1f3c3bd83c70a82075c0db80850376174c878806f220a079e25b83508377003c0ee81bb251e0d4486d41dd9242173a0ddc0850d1a06ec0c041bda77a07ca0ddc92506a106de042800f06ba4f4c9198395065a436c87885d30ba218e421890cd1b3a06be10290b0830306046de41a3a37646dc26590468333074c1514181a1d60e1c8764173867a1264a92416f969a0a3c604410185d6093c18940d38d461422040c0c325b2030c0e5805b014607f4042808106924e3472b865b01a604043ff40d38d461a1c35495c68123392c1f694f08103016c30884c103fa030c040855501a6016c93a951103ba104404880ed036e540a040c0d30186072c05181fd0cfa056caea84c11002043422789450ca210ac0b78011010105be9c7815d037202420adc05b0c21034e061805b03fa19f41a780572baa451a061c1fd00ba566c02d80a30cfa030c10886d50fe6125408694f90d0e1ffc39e86a30d523f8478f8bbc818707f4acd805b0153028c042809f8cfa25fc281405b814607f4042800d018600e418080538cfa1aaca5581811ed900e60fe805b0b8a014c05980c303960214006816f0146168c0d186870ffe1cf43558039280e06044eb4053810a07f400680c302de028c02d85c50cfa168c0d186870ffe1e5419a80d303fa016c02985a301860034042816f013e02a2069c02903ce3e2202dc1fd00a64f0ca0e83d32bb9014e0fe80c300ba034c02d805281a7034c0fe805d001a4ef493040d383fa187c9e140c383fa19f406185c501a614c401d92970aaa056c0b988db0fd24ca40dd815d264e251425b867a82e7155494b94430c6657f4a18415b83fa034c06185c50a6200ec94b8f3b0aaa072ca7c85a30cfa003405180850bda4b6472b867b02b6115c22a849508321a1c3ff873d0f62187c99583db073a05cc3558039280e275a0b9c02909a60564792415ba8124a5c298938f11b6267499484492aa224e2069c1fd0186) (q (ReplayFast.packedGroup 6 0x5ba0c6c0151ac5062e00a81be822b005408a4187802a06b206cc01501b1020e00a8082819b00540664185802a4ee20c1c0150351009600a8024815b00540564137802a04da0c0c0150319010600a804081bb005406e417d802a07aa00cc015003105de00a87fc82e700540cd4171802a24d2049c015012505ae00a82cc82cf00546c34131802a04c20aec0151655056e00a957882af00549444151802a22620a7c01526e1050e00a8726827f0054ae14135802a12b2095c0151725048e00a8be28243005462c411f802a31ca087c0151405040e00a8ada8203005456840fb802a2e12079c015151503c600a8ab681df005455d40e3802a347a069c01518ed031e00a8c088173005466440b7802a340a05ac015177d02ae00a8ca2815300545e840a3802a29b204fc0151809027600a8b5c813700545ed4099802a2d32046c01514cd020600a8bba80eb00544f84073802a2922037c015152901b600a8a5680d7005450e4069802a278202ed213002a01a468c868f1566017401881d31806003c98387410f9a10146379569010901a600a914480bb005402e825119f5017600a86a71a39016e00a8eda80a70d14055403b885200a201cc0850292006c9e9809a802b02d401c8015275100e6354801500d64c72015c00d2955005600a803903ae00ac3ff873d0d46017200ac039002a02d493640158072075c05c802b0ffe1cf40fe867d002a174c45280b500d2028c0e695c929c60a8c145810d240a02148f18bf921f60d9403a8be080731aa401d81cd0072014c04080a302ce1ffc39e93072b1d014e00a80690072026401d81cd0d52028c38b80530e8a1cfc40381670d7e016c3519275148e32849d88c7480b701a429886a9002a19f4ad780290d464554603875b0139014e983848b054500e6006803b039a01a40518053007100ee795803b0172072c036805b0146059c3ff873d01a501b6006803b0172072c051808100a706440b3403b80d214c40518f2b001a016c0b387ff05721cf43d8805300760d2407995dd0bda446c039839d099a00a2029cf2b010a00340bb80a300a5017605180b51672261409082a2802b00546008015016a061c071801580d214dc054817100de005402e806d2a3e22dc0ae81b926521fa4026812f12ed01b6054817100d201bc9c7806d0caa02349218371097637c2046c0850592028c5a1809e802b02a40b8806900de059c3ff873d00da14dc046801f0316072c00a828b014619f40874015818e19dc9c785370cae02dc25d8014816f101c33b813508fe4b247124015880e4e3c33b801520aa07bc2c3821907fd00569c78417127247c400a408d80d202a40b8806f018e4e3c9ec806d016e0234059878917822d7c01a81c9271e08d4077813507fd03be4a6830b0c4d023606393d9271e14dc2aa80ef0526490c046945281df4e3c06386770a6e195c43681b911ce24e42bf84bb07fe04d493b8626818f4f0c1e995b6816f16040f682b0815302142e1808100da028c04f406f8c2201b60b2806980de02a408081670ffe1cf403680ef0146031c05b8068818f01bc43b810101de502494b94b901f652fc07840a98d4601b408081670ffe1cf407780a3018e01740e580a8818f01b4014810102ce1ffc3d8873d00de03bc05185e9295a4db408681cb048e0a8c063410180da056a037c06d0602028c03740a98d5605f2036c10101de003433e80a900da0d2421985e910ca02040b880572812028441140a981de003418080a882031a8c077805d0396003433e810102ce1ffc35490031e563fbc3978a47012e092c1168c06820303bc006830101460214040809e81e3020443b867d02e2070c2ea84010c72102408040ef83fa059c3ff873d016a028c3518aab167257245fe40e38cfa02d498f406d8cfa01b405c40e18d0a00a2036c3491ea601b206dd4430051031e4e68add121e2c5a05ac6a30582059c3ff873d0026150405a8a6f02424c1c52c40b5839e0b0400980b50a8205aa05ac0b51e55030e26e8028816b0b04164801302ce1ffc3178fea80fb200c0144075a2c2394a039c0292b5a13ac547406f80a60212030cce9004233ca027c339010900c659b8bfb1a1e28cc0278c9302260184014815f083a003c018869d24f5018698f80611b1a32da030c00f14662cdc0278c9302262fecb28805f8e861e6c0fc8084809f343c82e8bfb1466017c014815f15524c7c260964b1ce225ec202840b010a319c6a880971d06013c19a838d2baa349408c9238809f025c26089871cfe04347f4804f2d3d017e97e931e80ab12640424031822615f2015c167018500460e880850b7a41e401581d1010a16f40089105252a371c0398061001e438c003854100620d4421d844d1e9e050c7e580f10ee6204475640318d7a43ec04283d307b24404756831b0292050c7a78fcb10aa03c40f1811f0d9e1dcc0718467051a148c0b9402b83a202142de8011220a003c87180070a8211640f383d91d5a05240a18f4f20f2078c7e54011a52a02142de81d10a8201bc35e8321002200ac1a8931b081900ae04285bd03a2003c8718311010a16f40e883d32202004494a806f0d7a48cc22c8321092a371c03a800f21c6150486a882b0b26163488583e304ae00ac01882cf11763d3c422900508f611fc884812b1f9500c633a8335001e50e41a5890b021a) (ReplayFast.packedGroup 6 0x18c00081d70022026c00080310116008c4008335008e01b400b966a808f05dc01881890a9a1f3c3e8878f0e8a011c448882f01064d6c0344047a6ce4d6ca4f40239b160b44011920301be3d42008c09b000200c40458e5702520cd408680471fc2175c0084047880a362ca558023268a02749694035a95602744144023a956074c6c54005811a01a2000c4b72872000402b922f0002395c2aa842701364db41a38005275e49d425b86fb012607640fc8d3d1e0606c49e98ef6800b00340008e570aa615549b684b700ae022c21393db033e00148f48d232a4602fc951813b0f1608349ba8240800b026c0068e570002003c2aa855300ae4f6c1a381fd0622024c9e98046800300048f9817f0002008c25b94ad001a069c8f9808b092239c4ada800d017602fc9ba81bd000a5452000d4ad081a008c04d84b7000200d40a28e57084e0e847f28f65082203b437d89130142540a000c035028a395c08b84b70046022c213843b08b2193c3dd816f0a22066c2808fe51eca4f747d6898f119e0a9c09a800106121eac1e78fa31bf900d604d8023096e451c1d088ff02a9008ea56813b0232008c04582b501f2069c01a84270cea4a3492485590b8a04e49ee85268047026c0458139034e0ad407c9249006a15642ea8023038204ec20f40238136022c15a80f9249215642ea93ef0aba50ec242807d090e3f9422681a7006a024c09c8459027604b40118071039208d4184815306264efc00781e680471564050809300ba06ec2928023009603041079226809701740498603029e03bc039815f009503060608ef91e0a06c469f40c18182003c84c8175240507f604584270cea51c4acc924f052d05f610f80c680470174080806d0132040c0be802283f7003c151416f8136451a060d0631b2e41a42379060813712d4013408b9cae12dc04d808b1ba230b41fc8e7126da0d3c1a3816f2a2a23bc060937482df026c33c842729be0fd2098cf69038a08f204dc46b0136022c8a3409b8252395c25b8c2d066a091420281312956362c018801303a61a9c0b780c70c1223a42d1809b1149044e820805c8137358402e407580ea044c04d40d9874a03620f0c19108d106861fb9170830f4a5c0294159834228da04ac1770062024c28f80950312003c0ac8fdf0a3e16940acc0f103323e4a07acfe105fe1a9401d911f02ee02b40ea94b30afa01743a081590f1a06bc1ce81ad03de0f340b5404982ee057414882ff0092139c28d81e1092a07343528dbb1f75012609b805b0d4a3f8402a841b0d7e027c22081870f26203c3a686a11af603d42fc8229009107e60f7805081fb07e4a4f806d1f260a0407e41f985461d0c0f78c64811b023404b93668333074c7d2819883e74bec05192af00dd07c604e829c83df447c04b816a83db06941a141eb9a9e07747be418d8132044c0394177831a01e40f581ed022605dc8aa41ed80f205dc7f041eb80f205dc02841e98d4a02aa0c1c19b0db905de0c68079001e0034018818902ee075c031840506a205442a690db0f9e1f44175878f0e8a060ca489401105e527a0c6c10d02e35a8caea4107818606bc083969681f706346ba40f3858a03ba074c03b08a103760ec8092803b445c05b84e9017100162988195009a22ac010809300e2003433380050876434400e80dd01e602cc994861e81bb391c38b92e4800b14c40ca804d004200349018d8b05a23e2404b81950a62395c010809303b2199c02688ab00e204a40748145000a0372074c00f1dca03a4a4c4005896e0c440028d390aaa06c41eb40dd801e01c469e8d310aaa0c441e7404d835a237c0d780c3005e5a5a00ec8ab0a6200747d5807101e602cc0e5804d2956037407d927126ce043c0f281131a9207747ad40fb809e3e2206ec00f01f607947ac80dd1d6903ce00783350aaa05c40f492fb00da03cc78d8b33051a02320f4c1cd295505c600780fb03ca3d0c74d80dd82ee037490140fb820205c4a7e8fb901f5079e07490e483c7527c00680df006107867f0800d00623fb4041949f0132354406f964b06a23bbc34c8ef30c66018c7784085872602120eec383010907662da808483a30e2c04241cf872202120dfc4a3010906f6264850a837713241e1402989be00a20dbc4e1005106be2718028835b0edc01441a9877600a20cec4fd0051066e27c8028832b10bc0144193801e07a2025c00f009500660098018808b003c0224141801e1bc2085c00f0e39035e00787768113003c112407182165522030c00f29c5012649c805c80374a5402481411bce006c3198639245e4b6400f802703ea02142d1802100e2125434684c3097a1314007800b00c2035c87281e503f62de45c6833d230d0186007800b00c243941b2808880c3008431681931a1201820c9c81d1fee0cf4118419186ca02120a0d273029651aa00dc049252a03ac013814b010a48e496b946b003e379c0fa800f0036002c78e820107024372024d2b9245e00842d185c90c6618e41778a8305de19cc34981410406125443a846b057e0214024801d003e075c00981f305b6253481685f1006e2d1c0b48ced032a281c4d889bb116626e204ec28f051a0272074c00f01d2062c00540e9839a041404640cda93e0334074418f8d4e35d200ac6a7002902a69b38d7b0151005600a905a80630054018416f802a)))) (q (q (ReplayFast.packedGroup 6 0x1b540498873001e00cc17580058126000c000945b000a3c0475e81e5004900160018001008200140c880868033000c0008007002a003440c801d002e069c1bc86d5012600644398447001e00cc0a582eb0cf650f4188806502e604cc0bc82a68067000c00091c51dc600b60c880408033000c0038015001a005c0d386d5016606ec6a88018802f00b40018001000e005400680170aaa036c40c801d252e154404995dd073a00cca2084570832125426687b30e7e1e8c023803d0c6617c201ec007002a1544064800300024a5c1bc8093037218ccb0584172cba47ac01e80f2808f000c000919503c20262022c0030002007426687b30e7e00f604e8060806706848b895f51bf100b60018007002a003400b855501b64a5c2f481bb24ea0062015c05300ba3b3406c8efa8033017400180011032007402984fb05a1005e0158007002a000c06e8019069e1564a0e8535041203fc91c801680570054003800301ba00641a788472c7e00340009409194e4ca40cf80172b6e24e430a820d034202c4a34807c802f0054003800301ba211c006820923d2000c423963f001a005c01d804706224bba00bc05d0006000400b40198006211cb1f800d0002157c9e180db02c6017400bc1bb003a206490680d9230900560038093000600042ea81d9002a507406581432216005c4a3957f0ab5005e04981d90baa000c0009209032246540e6806e802b024c0ec85d5000e000c000929706f2005420680190322465400b8fba8033003c0bb8f95238e4c8c0a293dd040d005e0018001252e0de400385d50126076400a840d02ee072c00b809300060004077806f0bfe06441339208802f003c14082a30e821ccc0fc824c802b070c0014007800e02548a34007914a003c00380930062147c0c485470fa21d140eb85d30126000c00089c9007a43ec0c58191292204aa003c01305d6174c45281148007001c7ef8002800f001c001862d02b900460e6954700fd001e00780030d4a18b4003914700a2004402f80b90dba139c70f819a800f07a4001c02b000e00b4001810d05d6052438b80151b163e2400b8fe505a2014c0e68e8b1d5600cc28b80312c5a47cc0fa81811d35005601594aa800700ac6e58003002a005e016800705c200aca55801703e21d0c3cd873b0e9a1d1c04e92031f12362c0e68019088211146dd8643066a069401880912982017402480930c0a053c30186070282410405a827f27ee011200cc02b005a53f40df959f019e035c0ea80a0802f00b401594ab1f1206cc00c8016802b0bac0034003805600540158d8b1f120b44029800310e6039405380a524ea007c05e8237009e36b200ad4ab00560052029cd8b2406025c168402b805a1014016800d000e075c0c4803102ee0b840a883511e963f940a281491d4a36f487681850106073c0934007800e00ac0eb404980ba1d043f085df0092362a015c007005a1c5c006802b039601d439d8d8b1f1236bc901800f00a6577402a80cf00ce06b445585f705a10156016800d0056001c0e580750e2e3e246d7800f00a6059429880c9012604149018d8b0e764a5c04686a70172031c05a867900ce04bc16a894d1a860a0c04589b3275a012a029cd8b00ba58140248f66805700b401581d7000f001ca55800700a607346c54053805a014c003800f1f12480c6d78f49024a3a84838817520361e2c3fb819721c2436428a869d016d014e003800f1b163e2416892031b5e025c47e4007805a00340c4800700a60154016800d0312003c25d84050222020c7504055800e003c016800d031205dc7a48031011e465404d805d1c8e500402a815706b2436a02ac02d001a0624018810300aa028c042409b800e00b4006818902ee023c8ca841b006234b4202949e811f00b4006818900a70034018817700c607b2003c02d1f6600340188007080a49c2024c13f045a087a016d1470176026c04f80f11f2605dc8aa8f99005a004c024815f00ce1c0439d879328421bf493f9633011e072c24a833507b6014c0599511023901260408f9901e245540718183009100b604f80f102ee4c3439d874d00be3eec033802d032a066c02e94170051019e3a6841d02be019c089405f82ee017c986409ba2aa026c04f8fbb00623e4c056841b02ee4c343a1879b034a110a04dcf9322aa027c14780311f3202fc0cd81a50136056c24a84d4817f455404f841d017e139c36e40bf9f323e4c0bb80ad24f502ee05d86450c8603c47c9914702ee455408f80610e861e6c0278442817703c47c981cd1f2602ec147809e8177047c8aa80f11f26451c0bb80e305421cec3a1870701763eec0c1809f11ea014205dc41b0cca1aea055c05d02163f82051ca61073a06b40af940f0f661f0c0d280630a9902866bd80931c860172042c031034a49943cc8779012622940c88084811714c4045409b832a00a406193ef1bb900b629881ad01c24e9446f8949038a00b2048c1ad286214c42fa827124c21572046c1f7124e07340514075801e4c1c03a82a28117065402640898b0a06ba038d1c52092132c8e0406981221032025c1eb1ef5011e0d79515005100b60ca86fa803306fc007904a802f3dd40168019083a3c7c8258abf0e821c7c00b4015802a004200bc335034a3c6c0df81d1035600c40e6808929820602008c18d0155000604d80010062) (q (ReplayFast.packedGroup 5 0x68c25981dd00e1000e03d8001800600540038019000a14dc0078003002a00ec0038001001a19dc57586570a72268408381a906e5003600a800702ee0014008800d149629840c4816104520e740d6801703f6033404c810300da0404a0081e31af6010c9f14017801a00c43a0873b0f9a1d342a680df0152034a008c00f0006005400380e3013e020407a8f98801f18b47f08005002e017429b8003002a00ec0038177009a003c316911f00a200440b5401980021304b25819d04b1005e2ec862d223e02ac0ae4015802a001c00b80ef09de01b400181770002003c0f94017800e005c0068015084605dc002800300020064530853903120e7433b801d03f61cec3d7919b09a601cc0af80c6803b108c04c81032802040427782f68033001c00b800d00620054211817700ba062400c809902065004277815f24d21ecc3e180631d25006600680310a42000c0008019002604dc04e933880330034018852100c6066200bc0170026006200bc003000e000400b801905c21304b2581710232101c0ed40199fc2014400180150846001c0bb964b09ce49ec0ae4017802e527c087811f26ce07bc0bd4017801e001c0bb83c71fc207340ae805102be03f200ac00700060004037801500060004091800300024654006803103a605dc37e87430e0e01ac47a840502410056001800100b5001e8a380050006000400a87a9000e19dc29c805d0062018ca55819302f9001e6c58005002a005c02e8a61073a06b40038423008a52aa00bc003000a00543d481890062003c0318034802b005401880630045005600285c5000647cc000816d01ee058ca6088730a5e03149ed94091fce1a04326861929da022400e88190055001e001800101f5001604980030002005406e801700324a5c9918379005a49d40078005089a052401c81470016009431c8633007e081406a4005800e005400680030032005c016800f24ea000494b83790126548cb0b878b00fa007400282eb006500b600c80170fd206e400380570e9650249248003002a5064016861f00ed00b6001801500321d2c00b940900024a5c9918149089204f44ce867b278a31b416a4019800e00540068003000200640da8e5c8033005400380030002069c1bc8017001a024c7f280fb0322362ca5581cd00a63a9a002c0030002007440c8004802f000c0038015001a024c00080170daa069c1bc801901b603a41a7802d0622052c175945b10d2059c0c8818e805b000c016807d27de48bc0a6402d80060004057402580060004698802d1c05006600b80070006006401284530ab9009600c80030002001c00a800d1032007400b81a706f2) (ReplayFast.packedGroup 3 0x188c17e803700190016206800501d6105406891be800b46d4000800529ca0c4c0eb80071c6a004c1448010800f00047698068800b00141f68709000d00160008005001219cc50580ed0509002600080051eba103401386910ba20f6c50583eb017a03b47968313030e0c24009800902620474005855d0ca2080c9f7802908ea585a005c31300061c5ca04929b009605a400583a30029002629880090165005600a800d801a26f200ac5430eb205642b685fb147100167ae886301ce001c92083ed27be06dc002801325d63252007c003001d004686e90db03ba36e2007c01f005e046a006c6a51381001ea79840c800b))) (q (ReplayFast.packedGroup 2 0x38d464a4003800210340028f8b07a60f647ae80130ce64ae40058e950626000ca72854f17821c6c32b81df001204240b440038626000c167885f02d2105c003400b8002103400292b90ce6004c1e983d91eba03441f783f1038e4f7c8da80098006001c2aa854f006e08ec17e800c800f000c167885f1ad2) (q (ReplayFast.packedGroup 1 0xbc40008003004251ac00281d7000e18e418985272bc63b14007814c800f00040018021000a075ca3592b900b20af2002c0010036000e00080790006) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39420 : (runProg 6 (evenMask 217) (s39420,get4 s39420 0) p39420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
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
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h94 h96 h100 h104 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s39420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,Z7277,(R u1 Z3 1)⟩,⟨(R u20 Z974 20),(R (R (R Z5001 u78 78) u100 100) u127 127),Z7827,(R u20 Z974 20)⟩,⟨(R u104 Z2059 104),(R (R Z5580 u93 93) u127 127),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2832,Z6840,Z2832,Z2832⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4284 u90 90),(R Z7416 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1195 20),(R Z5266 u86 86),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2232,(R Z5760 u127 127),Z2232,Z2232⟩,⟨(R u64 Z3089 64),Z6925,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4535,Z7555,(R u65 Z424 65)⟩,⟨(R Z1574 u32 32),(R Z5376 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2434,(R Z5851 u127 127),Z2434,Z2434⟩,⟨Z3451,Z7031,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z707 7),Z4696,Z7682,(R u7 Z707 7)⟩,⟨Z1821,Z5468,Z1821,Z1821⟩,⟨Z2646,Z6765,Z2646,Z2646⟩,⟨Z3665,Z7133,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4063 u78 78),Z7317,(R u65 Z23 65)⟩,⟨(R u20 Z990 20),(R Z5029 u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u57 Z2093 57),(R Z5674 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2872 u127 127),Z6860,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4328,(R Z7471 u80 80),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5295 u86 86),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2250,(R Z5787 u127 127),Z2250,Z2250⟩,⟨(R Z3237 u61 61),Z6949,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4588 u127 127),Z7584,(R Z515 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5395 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6713,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3515,Z7058,Z3515,Z3515⟩⟩,⟨⟨Z773,(R Z4728 u127 127),Z7715,Z773⟩,⟨Z1876,(R Z5487 u127 127),Z1876,Z1876⟩,⟨Z2665,(R Z6783 u80 80),Z2665,Z2665⟩,⟨Z3718,Z7172,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4119 u78 78) u127 127),Z7351,(R u1 Z41 1)⟩,⟨Z1079,(R Z5052 u78 78),Z1079,Z1079⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5696 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2941 57),Z6883,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4387 u93 93),Z7505,(R u71 Z324 71)⟩,⟨Z1373,(R Z5317 u90 90),Z1373,Z1373⟩,⟨(R u76 Z2281 76),Z5812,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3351,Z6970,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z581 76),Z4623,Z7608,(R u76 Z581 76)⟩,⟨Z1734,(R (R Z5411 u90 90) u127 127),Z1734,Z1734⟩,⟨Z2560,Z6731,Z2560,Z2560⟩,⟨Z3568,(R Z7081 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4936 u78 78) u86 86) u127 127),Z7748,(R u65 Z851 65)⟩,⟨Z1921,(R (R Z5522 u93 93) u100 100),Z1921,Z1921⟩,⟨(R u20 Z2685 20),Z6800,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3757,Z7204,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4234 u86 86),Z7382,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5216 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,Z5732,Z2204,Z2204⟩,⟨(R u57 Z3022 57),Z6900,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4473 u100 100),Z7528,(R u7 Z342 7)⟩,⟨Z1394,(R (R Z5353 u90 90) u100 100),Z1394,Z1394⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5834 u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3390,Z6997,Z3390,Z3390⟩⟩,⟨⟨Z620,Z4663,Z7633,Z620⟩,⟨Z1770,(R Z5444 u100 100),Z1770,Z1770⟩,⟨Z2613,Z6748,Z2613,Z2613⟩,⟨Z3620,Z7105,Z3620,Z3620⟩⟩,⟨⟨Z917,(R Z4964 u78 78),Z7773,Z917⟩,⟨(R u7 Z1992 7),(R Z5553 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6818,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3806,Z7240,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R Z7295 u80 80),(R u1 Z7 1)⟩,⟨(R u20 Z978 20),(R Z5013 u78 78),Z7832,(R u20 Z978 20)⟩,⟨(R u104 Z2072 104),(R (R Z5586 u93 93) u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2839,Z6845,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4292 u90 90),(R Z7436 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5274 u86 86),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2236,Z5769,Z2236,Z2236⟩,⟨Z3105,Z6931,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z431 65),Z4555,Z7564,(R u65 Z431 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5382 u90 90),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2450 u127 127),(R Z5856 u127 127),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3458,Z7037,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z716 7),Z4704,Z7690,(R u7 Z716 7)⟩,⟨Z1828,Z5473,Z1828,Z1828⟩,⟨Z2651,Z6769,Z2651,Z2651⟩,⟨Z3672,Z7145,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4080 u78 78),Z7322,(R u65 Z28 65)⟩,⟨Z1023,(R Z5036 u78 78),Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R Z5678 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2876 u127 127),Z6865,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4340,Z7489,(R u7 Z304 7)⟩,⟨Z1347,(R Z5301 u86 86),Z1347,Z1347⟩,⟨Z2259,Z5794,Z2259,Z2259⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6953,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u76 Z523 76),Z4595,Z7588,(R u76 Z523 76)⟩,⟨(R u65 Z1698 65),(R Z5399 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2522 57),Z6717,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3524,Z7064,Z3524,Z3524⟩⟩,⟨⟨(R Z782 u32 32),(R (R (R Z4921 u78 78) u86 86) u90 90),Z7728,(R Z782 u32 32)⟩,⟨Z1894,Z5492,Z1894,Z1894⟩,⟨Z2669,(R Z6787 u80 80),Z2669,Z2669⟩,⟨Z3725,Z7179,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4200 u86 86) u93 93),Z7355,(R u65 Z62 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5056 u78 78) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2166,(R (R Z5701 u100 100) u127 127),Z2166,Z2166⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6887,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4400 u93 93),Z7512,(R u71 Z328 71)⟩,⟨Z1378,(R Z5321 u90 90),Z1378,Z1378⟩,⟨Z2295,(R Z5816 u127 127),Z2295,Z2295⟩,⟨Z3359,Z6976,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z588 76),Z4640,Z7612,(R u76 Z588 76)⟩,⟨Z1755,(R Z5415 u90 90),Z1755,Z1755⟩,⟨(R Z2584 u58 58),Z6735,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3574,Z7085,Z3574,Z3574⟩⟩,⟨⟨Z859,(R (R Z4948 u78 78) u90 90),Z7753,Z859⟩,⟨Z1931,(R (R Z5529 u93 93) u100 100),Z1931,Z1931⟩,⟨Z2697,Z6805,Z2697,Z2697⟩,⟨Z3776,Z7211,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4240 u86 86),Z7394,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5221 u86 86) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,(R Z5742 u127 127),Z2210,Z2210⟩,⟨(R u57 Z3032 57),Z6905,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4490 u100 100),Z7535,(R u71 Z366 71)⟩,⟨(R u20 Z1409 20),(R (R Z5358 u90 90) u100 100),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2402,Z5838,Z2402,Z2402⟩,⟨Z3422,Z7001,Z3422,Z3422⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4668,Z7643,(R (R Z646 u78 78) u93 93)⟩,⟨Z1787,(R Z5448 u100 100),Z1787,Z1787⟩,⟨Z2625,Z6752,Z2625,Z2625⟩,⟨Z3644,Z7110,Z3644,Z3644⟩⟩,⟨⟨Z943,(R (R Z4970 u78 78) u93 93),Z7792,Z943⟩,⟨(R u7 Z1997 7),(R Z5564 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2758,Z6825,Z2758,Z2758⟩,⟨Z3823,Z7246,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R Z7300 u80 80),(R u1 Z14 1)⟩,⟨(R u20 Z982 20),(R (R Z5020 u78 78) u127 127),Z7849,(R u20 Z982 20)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5665 u100 100),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z2851,Z6849,Z2851,Z2851⟩⟩,⟨⟨Z261,(R Z4304 u90 90),(R Z7446 u80 80),Z261⟩,⟨(R u57 Z1248 57),(R Z5279 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2240,(R Z5773 u127 127),Z2240,Z2240⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z6936 u80 80),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z457,Z4564,Z7569,Z457⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5386 u90 90),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2454,Z5864,Z2454,Z2454⟩,⟨Z3472,Z7045,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),Z4715,Z7696,(R u7 Z723 7)⟩,⟨Z1838,Z5478,Z1838,Z1838⟩,⟨Z2657,Z6773,Z2657,Z2657⟩,⟨Z3679,Z7154,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4095 u78 78),Z7330,(R u65 Z32 65)⟩,⟨Z1046,(R (R Z5041 u78 78) u127 127),Z1046,Z1046⟩,⟨(R u121 Z2123 121),(R (R Z5686 u100 100) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2887 64),Z6870,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4362,Z7493,(R u7 Z315 7)⟩,⟨Z1361,(R (R Z5306 u86 86) u127 127),Z1361,Z1361⟩,⟨(R Z2268 u12 12),Z5800,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3318,Z6960,Z3318,Z3318⟩⟩,⟨⟨Z531,Z4608,Z7593,Z531⟩,⟨(R u65 Z1704 65),(R Z5403 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),Z6721,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3530,(R Z7069 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4927 u78 78) u86 86),Z7739,(R u1 Z814 1)⟩,⟨Z1900,(R Z5498 u127 127),Z1900,Z1900⟩,⟨Z2674,(R Z6792 u80 80),Z2674,Z2674⟩,⟨Z3735,(R Z7189 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4214 u86 86),Z7360,(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R (R Z5201 u86 86) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5706 u100 100) u127 127),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z2961 121),Z6891,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4412 u93 93),Z7516,(R u71 Z332 71)⟩,⟨Z1385,(R Z5325 u90 90),Z1385,Z1385⟩,⟨(R (R Z2319 u46 46) u61 61),Z5821,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3376,Z6982,Z3376,Z3376⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4648 u127 127),Z7617,(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1759 u100 100),(R Z5420 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2590,Z6739,Z2590,Z2590⟩,⟨Z3593,Z7094,Z3593,Z3593⟩⟩,⟨⟨(R u20 Z879 20),(R Z4955 u78 78),Z7763,(R u20 Z879 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5540 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2715 u84 84) u100 100),Z6809,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3783,Z7219,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z141,(R Z4248 u86 86),(R Z7401 u80 80),Z141⟩,⟨(R u71 Z1171 71),(R (R Z5248 u86 86) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2220,(R Z5749 u127 127),Z2220,Z2220⟩,⟨(R u121 Z3047 121),Z6915,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4506 u100 100),Z7544,(R u1 Z389 1)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2423,(R Z5842 u127 127),Z2423,Z2423⟩,⟨Z3428,Z7014,Z3428,Z3428⟩⟩,⟨⟨(R Z651 u93 93),Z4674,Z7651,(R Z651 u93 93)⟩,⟨Z1805,(R (R Z5453 u100 100) u127 127),Z1805,Z1805⟩,⟨Z2635,Z6756,Z2635,Z2635⟩,⟨Z3651,Z7121,Z3651,Z3651⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4977 u78 78) u93 93),Z7806,(R Z964 u84 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5568 u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6830,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3833,Z7255,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3939,Z7309,(R u65 Z19 65)⟩,⟨(R u20 Z986 20),(R Z5024 u78 78),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2083,(R Z5670 u100 100),Z2083,Z2083⟩,⟨Z2857,Z6854,Z2857,Z2857⟩⟩,⟨⟨Z268,(R (R Z4310 u90 90) u127 127),(R Z7452 u80 80),Z268⟩,⟨Z1302,(R Z5290 u86 86),Z1302,Z1302⟩,⟨Z2244,(R Z5782 u127 127),Z2244,Z2244⟩,⟨(R u64 Z3219 64),(R Z6942 u80 80),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4582,Z7578,(R u76 Z481 76)⟩,⟨(R u1 Z1666 1),(R Z5390 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2485 104),Z5869,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3503,(R Z7053 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),Z4723,Z7708,(R u71 Z746 71)⟩,⟨(R Z1843 u40 40),Z5482,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2661,(R Z6779 u80 80),Z2661,Z2661⟩,⟨Z3712,Z7161,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4105 u78 78),Z7334,(R u1 Z36 1)⟩,⟨(R Z1072 u86 86),(R Z5048 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2131,(R Z5691 u100 100),Z2131,Z2131⟩,⟨(R u104 Z2923 104),Z6878,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4375 u93 93) u100 100),Z7499,(R u71 Z319 71)⟩,⟨Z1367,(R (R Z5311 u86 86) u127 127),Z1367,Z1367⟩,⟨Z2274,(R Z5806 u127 127),Z2274,Z2274⟩,⟨Z3322,Z6965,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z574 76),(R Z4618 u127 127),Z7602,(R u76 Z574 76)⟩,⟨Z1723,(R (R Z5407 u90 90) u127 127),Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z6727,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,(R Z7074 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4931 u78 78) u86 86),Z7744,(R u65 Z843 65)⟩,⟨Z1911,Z5504,Z1911,Z1911⟩,⟨Z2680,Z6796,Z2680,Z2680⟩,⟨Z3741,(R Z7199 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4224 u86 86),Z7368,(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5207 u86 86) u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨Z3018,Z6895,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4419 u93 93) u127 127),Z7522,(R u7 Z336 7)⟩,⟨Z1390,(R (R Z5337 u90 90) u93 93),Z1390,Z1390⟩,⟨Z2336,(R Z5827 u127 127),Z2336,Z2336⟩,⟨Z3384,Z6989,Z3384,Z3384⟩⟩,⟨⟨Z599,Z4654,Z7627,Z599⟩,⟨Z1763,(R Z5427 u93 93),Z1763,Z1763⟩,⟨(R (R Z2608 u118 118) u122 122),Z6744,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3606,Z7099,Z3606,Z3606⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4960 u78 78),Z7767,(R (R Z913 u84 84) u86 86)⟩,⟨(R u104 Z1963 104),(R Z5548 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2719,Z6814,Z2719,Z2719⟩,⟨Z3789,Z7226,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4267 u90 90) u100 100),(R Z7409 u80 80),(R u76 Z178 76)⟩,⟨Z1177,(R (R Z5253 u86 86) u100 100),Z1177,Z1177⟩,⟨Z2224,Z5754,Z2224,Z2224⟩,⟨(R u121 Z3060 121),Z6921,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4514,Z7549,(R u65 Z415 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5372 u90 90) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2428,Z5847,Z2428,Z2428⟩,⟨Z3445,Z7021,Z3445,Z3445⟩⟩,⟨⟨Z663,Z4687,Z7667,Z663⟩,⟨(R Z1815 u100 100),Z5464,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2642,Z6761,Z2642,Z2642⟩,⟨Z3656,Z7128,Z3656,Z3656⟩⟩,⟨⟨Z969,(R (R Z4995 u78 78) u100 100),Z7817,Z969⟩,⟨(R u71 Z2021 71),(R Z5572 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,Z6835,Z2825,Z2825⟩,⟨Z3841,Z7264,Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,Z7288,(R u1 Z4 1)⟩,⟨(R u20 Z975 20),(R Z5010 u78 78),Z7828,(R u20 Z975 20)⟩,⟨(R u104 Z2064 104),(R Z5582 u93 93),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2836,Z6841,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4286 u90 90),(R Z7419 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1206 u32 32),(R (R Z5267 u86 86) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2233,Z5766,Z2233,Z2233⟩,⟨(R u64 Z3090 64),Z6928,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4547,Z7561,(R u65 Z427 65)⟩,⟨Z1579,(R Z5377 u90 90),Z1579,Z1579⟩,⟨Z2440,(R Z5852 u127 127),Z2440,Z2440⟩,⟨Z3454,Z7032,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z710 7),Z4699,Z7683,(R u7 Z710 7)⟩,⟨Z1822,Z5470,Z1822,Z1822⟩,⟨Z2647,Z6766,Z2647,Z2647⟩,⟨Z3666,Z7134,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4064 u78 78),Z7318,(R u65 Z25 65)⟩,⟨(R u20 Z992 20),(R Z5032 u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u57 Z2095 57),(R Z5675 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2873 u127 127),Z6861,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z295 u78 78),Z4332,(R Z7472 u80 80),(R Z295 u78 78)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5296 u86 86),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2253,(R Z5788 u127 127),Z2253,Z2253⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6950,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4590,Z7585,(R Z518 u12 12)⟩,⟨(R u65 Z1692 65),(R (R Z5396 u90 90) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2516 57),Z6714,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3517,Z7059,Z3517,Z3517⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4730 u127 127),Z7716,(R (R Z779 u12 12) u32 32)⟩,⟨Z1877,Z5488,Z1877,Z1877⟩,⟨Z2666,(R Z6784 u80 80),Z2666,Z2666⟩,⟨Z3719,(R Z7173 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4120 u78 78) u127 127),Z7352,(R u1 Z42 1)⟩,⟨Z1082,(R (R Z5053 u78 78) u127 127),Z1082,Z1082⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5697 u100 100) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z6884,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4388 u93 93),Z7506,(R u71 Z325 71)⟩,⟨Z1375,(R Z5318 u90 90),Z1375,Z1375⟩,⟨(R u76 Z2284 76),(R Z5813 u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3352,Z6972,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z582 76),Z4624,Z7609,(R u76 Z582 76)⟩,⟨Z1743,(R Z5412 u90 90),Z1743,Z1743⟩,⟨Z2576,Z6732,Z2576,Z2576⟩,⟨Z3569,Z7082,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4940 u78 78) u90 90) u100 100),Z7750,(R u65 Z853 65)⟩,⟨Z1922,(R (R Z5523 u93 93) u100 100),Z1922,Z1922⟩,⟨(R u20 Z2686 20),Z6802,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3763,Z7205,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4235 u86 86),Z7387,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5217 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2206,Z5736,Z2206,Z2206⟩,⟨(R u57 Z3029 57),Z6901,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4478 u100 100),Z7529,(R u71 Z361 71)⟩,⟨(R u20 Z1396 20),(R (R Z5354 u90 90) u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5835,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3412,Z6998,Z3412,Z3412⟩⟩,⟨⟨Z621,Z4665,Z7636,Z621⟩,⟨Z1771,(R Z5445 u100 100),Z1771,Z1771⟩,⟨Z2619,(R Z6749 u80 80),Z2619,Z2619⟩,⟨Z3633,Z7106,Z3633,Z3633⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z4965 u78 78) u127 127),Z7778,(R u20 Z922 20)⟩,⟨(R u7 Z1993 7),(R Z5557 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6819,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3808,Z7241,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R Z7297 u80 80),(R u1 Z9 1)⟩,⟨(R u20 Z979 20),(R Z5014 u78 78),Z7838,(R u20 Z979 20)⟩,⟨(R u104 Z2076 104),(R Z5661 u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2848,Z6846,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4294 u90 90),(R Z7437 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R Z5275 u86 86),Z1235,Z1235⟩,⟨Z2237,Z5770,Z2237,Z2237⟩,⟨Z3107,(R Z6932 u80 80),Z3107,Z3107⟩⟩,⟨⟨Z436,Z4556,Z7566,Z436⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5383 u90 90),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R Z2451 u127 127),Z5860,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3469,(R Z7038 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z719 7),(R Z4706 u127 127),Z7691,(R u7 Z719 7)⟩,⟨Z1832,Z5474,Z1832,Z1832⟩,⟨Z2652,Z6770,Z2652,Z2652⟩,⟨Z3674,Z7149,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4084 u78 78),Z7325,(R u65 Z29 65)⟩,⟨Z1025,(R Z5037 u78 78),Z1025,Z1025⟩,⟨(R u121 Z2117 121),(R (R Z5679 u100 100) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2877 u127 127),Z6866,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4342,Z7490,(R u7 Z305 7)⟩,⟨Z1349,(R (R Z5302 u86 86) u127 127),Z1349,Z1349⟩,⟨(R Z2264 u12 12),(R Z5795 u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6955,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4596,Z7589,(R u76 Z525 76)⟩,⟨(R u65 Z1700 65),(R Z5400 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2525 57),Z6718,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3525,Z7065,Z3525,Z3525⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z4922 u78 78) u86 86),Z7730,(R (R Z783 u12 12) u32 32)⟩,⟨Z1895,(R Z5493 u127 127),Z1895,Z1895⟩,⟨(R u20 Z2670 20),(R Z6789 u80 80),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3727,Z7181,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4205 u86 86) u100 100),Z7356,(R u65 Z63 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5193 u86 86) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2171,(R Z5703 u100 100),Z2171,Z2171⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4403 u93 93),Z7513,(R u71 Z329 71)⟩,⟨Z1379,(R Z5322 u90 90),Z1379,Z1379⟩,⟨Z2310,Z5817,Z2310,Z2310⟩,⟨Z3372,Z6978,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z592 76),Z4644,Z7614,(R u76 Z592 76)⟩,⟨Z1756,(R (R Z5416 u90 90) u127 127),Z1756,Z1756⟩,⟨(R (R Z2585 u54 54) u58 58),Z6736,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3575,Z7087,Z3575,Z3575⟩⟩,⟨⟨Z864,(R (R Z4950 u78 78) u90 90),Z7755,Z864⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5530 u93 93) u100 100),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2703,Z6806,Z2703,Z2703⟩,⟨Z3778,Z7213,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4244 u86 86),(R Z7398 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5228 u86 86) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,Z5745,Z2212,Z2212⟩,⟨(R u57 Z3033 57),Z6906,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4494 u100 100),Z7539,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z5359 u90 90) u100 100),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2404,Z5839,Z2404,Z2404⟩,⟨Z3424,Z7006,Z3424,Z3424⟩⟩,⟨⟨(R Z647 u78 78),(R Z4670 u127 127),Z7645,(R Z647 u78 78)⟩,⟨Z1788,(R Z5449 u100 100),Z1788,Z1788⟩,⟨Z2630,Z6753,Z2630,Z2630⟩,⟨Z3645,Z7111,Z3645,Z3645⟩⟩,⟨⟨Z956,(R (R Z4971 u78 78) u93 93),Z7795,Z956⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5565 u93 93) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2761,Z6826,Z2761,Z2761⟩,⟨Z3824,Z7249,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R Z7303 u80 80),(R u1 Z15 1)⟩,⟨(R u20 Z983 20),(R Z5021 u78 78),Z7852,(R u20 Z983 20)⟩,⟨(R u104 Z2080 104),(R Z5666 u100 100),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2852,Z6850,Z2852,Z2852⟩⟩,⟨⟨Z264,(R Z4306 u90 90),(R Z7449 u80 80),Z264⟩,⟨(R u121 Z1276 121),(R Z5280 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2241,Z5777,Z2241,Z2241⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6937 u80 80),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z459,Z4566,Z7572,Z459⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5387 u90 90),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2461,Z5866,Z2461,Z2461⟩,⟨Z3473,Z7046,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z725 7),Z4716,Z7701,(R u7 Z725 7)⟩,⟨(R Z1839 u40 40),Z5479,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2658,Z6775,Z2658,Z2658⟩,⟨Z3707,Z7155,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4096 u78 78),Z7331,(R u65 Z33 65)⟩,⟨Z1049,(R Z5045 u78 78),Z1049,Z1049⟩,⟨(R u121 Z2125 121),(R Z5687 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2910 104),Z6871,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u7 Z316 7),Z4364,Z7494,(R u7 Z316 7)⟩,⟨Z1363,(R Z5308 u86 86),Z1363,Z1363⟩,⟨Z2269,(R Z5801 u127 127),Z2269,Z2269⟩,⟨Z3319,Z6961,Z3319,Z3319⟩⟩,⟨⟨Z535,Z4610,Z7594,Z535⟩,⟨Z1706,(R Z5404 u90 90),Z1706,Z1706⟩,⟨(R u121 Z2541 121),Z6723,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,(R Z7070 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4928 u78 78) u86 86),Z7740,(R u1 Z817 1)⟩,⟨Z1902,Z5500,Z1902,Z1902⟩,⟨(R u20 Z2675 20),Z6793,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3737,(R Z7191 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4216 u86 86),Z7361,(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R (R Z5203 u86 86) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2186 u122 122),(R (R Z5707 u100 100) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2962 121),Z6892,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4414 u93 93),Z7518,(R u71 Z333 71)⟩,⟨Z1386,(R (R Z5326 u90 90) u127 127),Z1386,Z1386⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5822 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3378,Z6983,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z596 76),Z4650,Z7619,(R u76 Z596 76)⟩,⟨(R Z1760 u100 100),(R Z5421 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2596,Z6740,Z2596,Z2596⟩,⟨Z3594,Z7095,Z3594,Z3594⟩⟩,⟨⟨Z882,(R Z4956 u78 78),Z7764,Z882⟩,⟨(R u104 Z1951 104),(R (R Z5541 u93 93) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6810,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3784,Z7220,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4252 u86 86) u127 127),(R Z7403 u80 80),(R u20 Z157 20)⟩,⟨(R u71 Z1172 71),(R (R Z5249 u86 86) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2221,Z5750,Z2221,Z2221⟩,⟨(R u121 Z3048 121),Z6918,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4508 u100 100),Z7545,(R u1 Z392 1)⟩,⟨Z1461,(R Z5363 u90 90),Z1461,Z1461⟩,⟨Z2425,Z5844,Z2425,Z2425⟩,⟨Z3430,Z7015,Z3430,Z3430⟩⟩,⟨⟨Z653,Z4675,Z7654,Z653⟩,⟨Z1808,Z5454,Z1808,Z1808⟩,⟨Z2637,Z6757,Z2637,Z2637⟩,⟨Z3652,Z7122,Z3652,Z3652⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z4978 u78 78) u93 93) u127 127),Z7813,(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5569 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6831,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3835,Z7256,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3967,Z7310,(R u65 Z20 65)⟩,⟨(R u20 Z987 20),(R Z5026 u78 78),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u57 Z2086 57),(R (R Z5671 u100 100) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2858,Z6856,Z2858,Z2858⟩⟩,⟨⟨Z269,(R (R Z4311 u90 90) u127 127),(R Z7454 u80 80),Z269⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5291 u86 86) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2245,Z5784,Z2245,Z2245⟩,⟨(R u64 Z3220 64),Z6946,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4583,Z7580,(R (R Z491 u78 78) u90 90)⟩,⟨(R u1 Z1672 1),(R Z5391 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z5870 u127 127),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3505,Z7054,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),Z4724,Z7709,(R u71 Z748 71)⟩,⟨(R Z1844 u40 40),Z5483,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2662,(R Z6780 u80 80),Z2662,Z2662⟩,⟨Z3713,Z7167,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4108 u78 78),Z7340,(R u1 Z37 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5049 u78 78),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2136,(R (R Z5692 u100 100) u127 127),Z2136,Z2136⟩,⟨(R (R Z2926 u118 118) u128 128),Z6879,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4376 u93 93) u100 100),Z7500,(R u71 Z320 71)⟩,⟨Z1369,(R (R Z5312 u86 86) u127 127),Z1369,Z1369⟩,⟨(R u76 Z2275 76),Z5808,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3323,Z6967,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z575 76),(R Z4619 u127 127),Z7603,(R u76 Z575 76)⟩,⟨Z1724,(R Z5408 u90 90),Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z6728,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,(R Z7075 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4933 u78 78) u86 86),Z7745,(R u65 Z845 65)⟩,⟨Z1914,Z5506,Z1914,Z1914⟩,⟨(R u20 Z2681 20),Z6797,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3752,(R Z7200 u80 80),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4228 u86 86),Z7379,(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R (R Z5210 u86 86) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,(R Z5724 u127 127),Z2194,Z2194⟩,⟨(R u57 Z3019 57),Z6897,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4420 u93 93) u127 127),Z7523,(R u7 Z337 7)⟩,⟨Z1391,(R (R Z5338 u90 90) u93 93),Z1391,Z1391⟩,⟨Z2339,Z5830,Z2339,Z2339⟩,⟨Z3385,Z6990,Z3385,Z3385⟩⟩,⟨⟨Z602,Z4655,Z7628,Z602⟩,⟨(R Z1764 u100 100),(R Z5428 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2610 u122 122),Z6745,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3610,Z7100,Z3610,Z3610⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4961 u78 78),Z7768,(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5549 u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2735,Z6815,Z2735,Z2735⟩,⟨Z3801,Z7229,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4272 u90 90),(R Z7412 u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨Z1182,(R (R Z5255 u86 86) u100 100),Z1182,Z1182⟩,⟨Z2226,Z5756,Z2226,Z2226⟩,⟨(R Z3069 u127 127),Z6922,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4524,Z7550,(R u65 Z418 65)⟩,⟨Z1553,(R Z5373 u90 90),Z1553,Z1553⟩,⟨Z2429,Z5848,Z2429,Z2429⟩,⟨Z3446,Z7024,Z3446,Z3446⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4688,Z7671,(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1816 u100 100),Z5465,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2643,Z6762,Z2643,Z2643⟩,⟨Z3658,Z7129,Z3658,Z3658⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z4996 u78 78) u100 100),Z7820,(R u20 Z971 20)⟩,⟨(R u71 Z2022 71),(R Z5575 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2826,Z6837,Z2826,Z2826⟩,⟨Z3854,Z7270,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R Z7293 u80 80),(R u1 Z5 1)⟩,⟨(R u20 Z976 20),(R (R Z5011 u78 78) u127 127),Z7830,(R u20 Z976 20)⟩,⟨(R u104 Z2070 104),(R Z5584 u93 93),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2837,Z6842,Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4288 u90 90),(R Z7421 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 Z1217 96),(R Z5268 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2234,(R Z5767 u127 127),Z2234,Z2234⟩,⟨Z3091,Z6929,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z428 65),Z4548,Z7562,(R u65 Z428 65)⟩,⟨(R u96 Z1584 96),(R Z5380 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2448 u127 127),Z5854,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3455,Z7033,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z713 7),Z4702,Z7685,(R u7 Z713 7)⟩,⟨Z1826,Z5471,Z1826,Z1826⟩,⟨Z2648,Z6767,Z2648,Z2648⟩,⟨Z3668,Z7135,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4068 u78 78) u93 93),Z7320,(R u65 Z26 65)⟩,⟨(R u20 Z994 20),(R Z5034 u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u57 Z2102 57),(R Z5676 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2874,Z6862,Z2874,Z2874⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4334,(R Z7473 u80 80),(R (R Z297 u78 78) u86 86)⟩,⟨Z1341,(R (R Z5297 u86 86) u127 127),Z1341,Z1341⟩,⟨Z2254,Z5789,Z2254,Z2254⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6951,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z519,Z4592,Z7586,Z519⟩,⟨(R u65 Z1694 65),(R Z5397 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6715,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3519,Z7060,Z3519,Z3519⟩⟩,⟨⟨(R Z780 u12 12),(R Z4731 u127 127),Z7717,(R Z780 u12 12)⟩,⟨Z1879,Z5489,Z1879,Z1879⟩,⟨Z2667,(R Z6785 u80 80),Z2667,Z2667⟩,⟨Z3721,Z7174,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4192 u86 86) u90 90),Z7353,(R u1 Z44 1)⟩,⟨Z1088,(R Z5054 u78 78),Z1088,Z1088⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5699 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z6885,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4396 u93 93),Z7508,(R u71 Z326 71)⟩,⟨Z1376,(R Z5319 u90 90),Z1376,Z1376⟩,⟨(R u76 Z2287 76),Z5814,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3353,Z6973,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z586 76),Z4631,Z7610,(R u76 Z586 76)⟩,⟨Z1744,(R Z5413 u90 90),Z1744,Z1744⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6733 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3570,Z7083,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4946 u78 78) u90 90),Z7751,(R u65 Z854 65)⟩,⟨Z1923,(R (R Z5525 u93 93) u100 100),Z1923,Z1923⟩,⟨Z2693,Z6803,Z2693,Z2693⟩,⟨Z3765,Z7207,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4236 u86 86),Z7392,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5219 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R Z5737 u127 127),Z2207,Z2207⟩,⟨(R u57 Z3030 57),(R Z6902 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4484 u100 100),Z7530,(R u71 Z363 71)⟩,⟨Z1398,(R (R Z5356 u90 90) u100 100),Z1398,Z1398⟩,⟨(R Z2347 u125 125),(R Z5836 u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3413,Z6999,Z3413,Z3413⟩⟩,⟨⟨Z623,Z4666,Z7639,Z623⟩,⟨Z1773,(R Z5446 u100 100),Z1773,Z1773⟩,⟨Z2620,Z6750,Z2620,Z2620⟩,⟨Z3635,Z7107,Z3635,Z3635⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z4967 u78 78) u93 93) u100 100),Z7779,(R u20 Z926 20)⟩,⟨(R u7 Z1995 7),(R (R Z5558 u93 93) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2745 u61 61),Z6822,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3809,Z7244,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R Z7298 u80 80),(R u1 Z12 1)⟩,⟨(R u20 Z980 20),(R Z5015 u78 78),Z7840,(R u20 Z980 20)⟩,⟨(R u104 (R Z2077 u100 100) 104),(R (R Z5662 u100 100) u127 127),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z2849,Z6847,Z2849,Z2849⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4295 u90 90),(R Z7442 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5276 u86 86) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2238,Z5771,Z2238,Z2238⟩,⟨Z3117,(R Z6933 u80 80),Z3117,Z3117⟩⟩,⟨⟨Z440,Z4560,Z7567,Z440⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5384 u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R Z2452 u127 127),(R Z5861 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3470,Z7040,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z720 7),(R Z4707 u127 127),Z7693,(R u7 Z720 7)⟩,⟨Z1833,Z5475,Z1833,Z1833⟩,⟨Z2655,Z6771,Z2655,Z2655⟩,⟨Z3675,Z7150,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4088 u78 78),Z7328,(R u65 Z30 65)⟩,⟨Z1032,(R Z5039 u78 78),Z1032,Z1032⟩,⟨(R u121 Z2119 121),(R Z5680 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2878,Z6867,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z306 7),Z4344,Z7491,(R u7 Z306 7)⟩,⟨Z1355,(R Z5304 u86 86),Z1355,Z1355⟩,⟨(R Z2265 u12 12),Z5797,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6957,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u76 Z526 76),Z4602,Z7590,(R u76 Z526 76)⟩,⟨(R u65 Z1701 65),(R Z5401 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2530,Z6719,Z2530,Z2530⟩,⟨Z3527,Z7067,Z3527,Z3527⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R (R (R Z4925 u78 78) u86 86) u100 100),Z7737,(R (R Z784 u12 12) u32 32)⟩,⟨Z1897,Z5496,Z1897,Z1897⟩,⟨Z2672,(R Z6790 u80 80),Z2672,Z2672⟩,⟨Z3729,Z7184,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4207 u86 86) u100 100),Z7358,(R u65 Z64 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5196 u86 86) u90 90) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2177,(R (R Z5704 u100 100) u127 127),Z2177,Z2177⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4404 u93 93),Z7514,(R u71 Z330 71)⟩,⟨Z1381,(R Z5323 u90 90),Z1381,Z1381⟩,⟨(R (R Z2316 u46 46) u61 61),Z5818,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3373,Z6979,Z3373,Z3373⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4646 u127 127),Z7615,(R (R u76 Z593 76) u80 80)⟩,⟨Z1757,(R (R Z5417 u90 90) u127 127),Z1757,Z1757⟩,⟨(R (R Z2586 u54 54) u58 58),Z6737,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3589,Z7092,Z3589,Z3589⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z4951 u78 78) u90 90) u127 127),Z7756,(R u20 Z875 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z5531 u93 93) u100 100) u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R Z2713 u100 100),Z6807,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3780,Z7216,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4246 u86 86),(R Z7399 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5233 u86 86) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2215,(R Z5746 u127 127),Z2215,Z2215⟩,⟨(R u57 Z3034 57),Z6907,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4495 u100 100),Z7542,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u96 Z1427 96),(R (R Z5360 u90 90) u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2407,Z5840,Z2407,Z2407⟩,⟨Z3425,Z7009,Z3425,Z3425⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4671 u127 127),Z7648,(R (R Z649 u78 78) u93 93)⟩,⟨Z1790,(R Z5451 u100 100),Z1790,Z1790⟩,⟨Z2632,Z6754,Z2632,Z2632⟩,⟨Z3647,Z7116,Z3647,Z3647⟩⟩,⟨⟨Z958,(R (R Z4972 u78 78) u93 93),Z7799,Z958⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5566 u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2764,Z6827,Z2764,Z2764⟩,⟨Z3825,Z7250,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3898 u78 78),Z7307,(R u1 Z16 1)⟩,⟨(R u20 Z984 20),(R Z5022 u78 78),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5668 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2854,Z6852,Z2854,Z2854⟩⟩,⟨⟨Z266,(R Z4307 u90 90),(R Z7450 u80 80),Z266⟩,⟨(R u121 Z1277 121),(R Z5283 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R Z5778 u127 127),Z2242,Z2242⟩,⟨(R Z3121 u122 122),(R Z6938 u80 80),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z462 u12 12),Z4570,Z7576,(R Z462 u12 12)⟩,⟨Z1659,(R Z5388 u90 90),Z1659,Z1659⟩,⟨(R u64 Z2464 64),(R Z5867 u127 127),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3500,Z7050,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R Z4720 u127 127),Z7703,(R u71 Z742 71)⟩,⟨(R Z1841 u40 40),(R Z5480 u127 127),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2659,Z6777,Z2659,Z2659⟩,⟨Z3708,Z7156,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4102 u78 78),Z7332,(R u65 Z34 65)⟩,⟨Z1062,(R (R Z5046 u78 78) u127 127),Z1062,Z1062⟩,⟨(R u121 Z2126 121),(R Z5688 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2911,Z6872,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z317 7),(R Z4366 u127 127),Z7497,(R u7 Z317 7)⟩,⟨Z1364,(R (R Z5309 u86 86) u127 127),Z1364,Z1364⟩,⟨Z2271,Z5802,Z2271,Z2271⟩,⟨Z3320,Z6963,Z3320,Z3320⟩⟩,⟨⟨Z538,Z4614,Z7595,Z538⟩,⟨Z1712,(R Z5405 u90 90),Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z6724,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3533,(R Z7072 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4929 u78 78) u86 86),Z7741,(R u1 Z823 1)⟩,⟨Z1903,Z5501,Z1903,Z1903⟩,⟨(R u20 Z2676 20),Z6794,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3738,(R Z7193 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4218 u86 86),Z7366,(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R (R Z5204 u86 86) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5715,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R Z4415 u93 93),Z7520,Z334⟩,⟨Z1388,(R (R Z5331 u90 90) u93 93),Z1388,Z1388⟩,⟨Z2332,Z5825,Z2332,Z2332⟩,⟨Z3380,Z6985,Z3380,Z3380⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4651,Z7621,(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1761 u100 100),(R Z5422 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2602,Z6741,Z2602,Z2602⟩,⟨Z3595,Z7096,Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4957 u78 78),Z7765,(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u104 Z1954 104),(R Z5542 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6811,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3786,Z7223,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4256 u90 90),(R Z7404 u80 80),(R u20 Z160 20)⟩,⟨(R u71 Z1174 71),(R (R Z5251 u86 86) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,(R Z5751 u127 127),Z2222,Z2222⟩,⟨(R u121 Z3058 121),Z6919,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4510 u100 100) u127 127),Z7546,(R u1 Z398 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5369 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2426,Z5845,Z2426,Z2426⟩,⟨Z3441,Z7016,Z3441,Z3441⟩⟩,⟨⟨Z654,Z4684,Z7659,Z654⟩,⟨(R Z1813 u100 100),Z5462,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2638,Z6758,Z2638,Z2638⟩,⟨Z3653,Z7126,Z3653,Z3653⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4992 u78 78) u100 100),Z7814,(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5570 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6832,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3837,Z7258,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4056 u78 78) u86 86),Z7313,(R u65 Z21 65)⟩,⟨(R u20 Z988 20),(R Z5027 u78 78),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u57 Z2089 57),(R Z5672 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2863,Z6857,Z2863,Z2863⟩⟩,⟨⟨Z270,(R (R Z4312 u90 90) u127 127),(R Z7467 u80 80),Z270⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5292 u86 86),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2247,(R Z5785 u127 127),Z2247,Z2247⟩,⟨(R u64 Z3221 64),Z6947,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z493,Z4584,Z7581,Z493⟩,⟨(R u1 Z1674 1),(R Z5392 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,(R Z5871 u127 127),Z2507,Z2507⟩,⟨Z3506,Z7055,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),(R Z4726 u127 127),Z7712,(R u71 Z749 71)⟩,⟨Z1871,Z5485,Z1871,Z1871⟩,⟨Z2663,(R Z6781 u80 80),Z2663,Z2663⟩,⟨Z3715,Z7168,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4115 u78 78),Z7346,(R u1 Z39 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5050 u78 78) u127 127),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2151,(R Z5693 u100 100),Z2151,Z2151⟩,⟨(R u57 Z2939 57),Z6880,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4380 u93 93),Z7502,(R u71 Z321 71)⟩,⟨Z1370,(R (R Z5315 u90 90) u100 100),Z1370,Z1370⟩,⟨(R u76 Z2278 76),Z5809,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3324,Z6968,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z576 76),(R Z4620 u127 127),Z7604,(R u76 Z576 76)⟩,⟨Z1726,(R Z5409 u90 90),Z1726,Z1726⟩,⟨(R u121 Z2550 121),Z6729,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3564,(R Z7078 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4934 u78 78) u86 86),Z7746,(R u65 Z847 65)⟩,⟨Z1919,(R Z5507 u127 127),Z1919,Z1919⟩,⟨(R u20 Z2682 20),Z6798,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3754,Z7202,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z87,(R Z4230 u86 86),Z7380,Z87⟩,⟨(R u7 Z1145 7),(R Z5213 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,Z5730,Z2196,Z2196⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4470 u100 100),Z7524,(R u7 Z339 7)⟩,⟨Z1392,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1392,Z1392⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5831 u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3386,Z6992,Z3386,Z3386⟩⟩,⟨⟨Z605,Z4659,Z7629,Z605⟩,⟨Z1765,(R Z5429 u93 93),Z1765,Z1765⟩,⟨(R (R Z2611 u118 118) u122 122),Z6746,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3611,Z7101,Z3611,Z3611⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4962 u78 78),Z7769,(R (R Z915 u86 86) u90 90)⟩,⟨Z1977,(R (R Z5550 u93 93) u127 127),Z1977,Z1977⟩,⟨(R (R Z2740 u54 54) u61 61),Z6816,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3803,Z7232,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z194,(R Z4275 u90 90),(R Z7413 u80 80),Z194⟩,⟨(R u20 Z1183 20),(R (R Z5256 u86 86) u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2228,Z5757,Z2228,Z2228⟩,⟨Z3071,Z6923,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),Z4530,Z7551,(R u65 Z421 65)⟩,⟨Z1565,(R Z5374 u90 90),Z1565,Z1565⟩,⟨Z2431,(R Z5849 u127 127),Z2431,Z2431⟩,⟨Z3447,Z7025,Z3447,Z3447⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4691 u127 127),Z7672,(R (R Z677 u30 30) u46 46)⟩,⟨Z1817,Z5466,Z1817,Z1817⟩,⟨Z2644,Z6763,Z2644,Z2644⟩,⟨Z3661,Z7130,Z3661,Z3661⟩⟩,⟨⟨(R u20 Z972 20),(R (R Z4997 u78 78) u100 100),Z7821,(R u20 Z972 20)⟩,⟨(R u71 Z2023 71),(R (R Z5576 u93 93) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2827,Z6838,Z2827,Z2827⟩,⟨Z3858,Z7271,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R Z7294 u80 80),(R u1 Z6 1)⟩,⟨(R u20 Z977 20),(R Z5012 u78 78),Z7831,(R u20 Z977 20)⟩,⟨(R u104 Z2071 104),(R (R Z5585 u93 93) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2838,Z6844,Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4291 u90 90),(R Z7427 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 Z1228 96),(R Z5270 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2235,Z5768,Z2235,Z2235⟩,⟨(R Z3095 u58 58),Z6930,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4552 u127 127),Z7563,(R u65 Z430 65)⟩,⟨(R u96 Z1585 96),(R (R Z5381 u90 90) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2449,Z5855,Z2449,Z2449⟩,⟨Z3456,Z7036,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z714 7),Z4703,Z7689,(R u7 Z714 7)⟩,⟨Z1827,(R Z5472 u127 127),Z1827,Z1827⟩,⟨Z2649,Z6768,Z2649,Z2649⟩,⟨Z3670,Z7136,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4076 u78 78) u100 100),Z7321,(R u65 Z27 65)⟩,⟨(R u20 Z996 20),(R (R Z5035 u78 78) u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u121 Z2112 121),(R Z5677 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2875 u127 127),Z6863,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4336,(R Z7484 u80 80),(R (R Z298 u78 78) u86 86)⟩,⟨Z1346,(R Z5298 u86 86),Z1346,Z1346⟩,⟨Z2256,Z5791,Z2256,Z2256⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6952,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4594,Z7587,(R u76 Z522 76)⟩,⟨(R u65 Z1695 65),(R Z5398 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),(R Z6716 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3522,Z7061,Z3522,Z3522⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z4732 u127 127),Z7727,(R (R Z781 u12 12) u32 32)⟩,⟨Z1893,Z5491,Z1893,Z1893⟩,⟨Z2668,(R Z6786 u80 80),Z2668,Z2668⟩,⟨Z3722,Z7176,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4196 u86 86),Z7354,(R u1 Z45 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5055 u78 78) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2164,(R Z5700 u100 100),Z2164,Z2164⟩,⟨(R u57 Z2947 57),(R Z6886 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4399 u93 93),Z7510,(R u71 Z327 71)⟩,⟨Z1377,(R Z5320 u90 90),Z1377,Z1377⟩,⟨(R Z2289 u100 100),(R Z5815 u127 127),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3355,Z6975,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z587 76),Z4636,Z7611,(R u76 Z587 76)⟩,⟨Z1746,(R (R Z5414 u90 90) u127 127),Z1746,Z1746⟩,⟨(R (R Z2582 u54 54) u58 58),Z6734,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3572,Z7084,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4947 u78 78) u90 90),Z7752,(R u65 Z856 65)⟩,⟨Z1924,(R (R Z5526 u93 93) u100 100),Z1924,Z1924⟩,⟨Z2694,Z6804,Z2694,Z2694⟩,⟨Z3775,Z7208,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4238 u86 86),Z7393,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5220 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2209,Z5741,Z2209,Z2209⟩,⟨(R u57 Z3031 57),Z6904,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4486 u100 100),Z7532,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u20 Z1403 20),(R (R Z5357 u90 90) u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2401,(R Z5837 u127 127),Z2401,Z2401⟩,⟨Z3415,Z7000,Z3415,Z3415⟩⟩,⟨⟨Z625,Z4667,Z7641,Z625⟩,⟨Z1782,(R Z5447 u100 100),Z1782,Z1782⟩,⟨Z2623,Z6751,Z2623,Z2623⟩,⟨Z3642,Z7108,Z3642,Z3642⟩⟩,⟨⟨Z928,(R (R Z4968 u78 78) u93 93),Z7780,Z928⟩,⟨(R u7 Z1996 7),(R Z5559 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2757,Z6823,Z2757,Z2757⟩,⟨Z3822,Z7245,Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R Z7299 u80 80),(R u1 Z13 1)⟩,⟨(R u20 Z981 20),(R Z5019 u78 78),Z7842,(R u20 Z981 20)⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z5663 u100 100),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z2850,Z6848,Z2850,Z2850⟩⟩,⟨⟨Z247,(R Z4296 u90 90),(R Z7444 u80 80),Z247⟩,⟨(R u57 Z1242 57),(R Z5278 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z5772,Z2239,Z2239⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z6934 u80 80),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z446,Z4562,Z7568,Z446⟩,⟨(R u96 Z1637 96),(R Z5385 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2453 u127 127),(R Z5862 u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3471,Z7042,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),Z4712,Z7695,(R u7 Z722 7)⟩,⟨Z1834,Z5476,Z1834,Z1834⟩,⟨Z2656,Z6772,Z2656,Z2656⟩,⟨Z3677,Z7152,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4092 u78 78),Z7329,(R u65 Z31 65)⟩,⟨Z1044,(R Z5040 u78 78),Z1044,Z1044⟩,⟨(R u121 Z2121 121),(R Z5685 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2885,Z6868,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z312 7),Z4356,Z7492,(R u7 Z312 7)⟩,⟨Z1358,(R Z5305 u86 86),Z1358,Z1358⟩,⟨(R Z2267 u12 12),Z5799,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3317,Z6959,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z529 76),Z4603,Z7591,(R u76 Z529 76)⟩,⟨(R u65 Z1703 65),(R (R Z5402 u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6720,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,(R Z7068 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z811,(R (R Z4926 u78 78) u86 86),Z7738,Z811⟩,⟨Z1899,Z5497,Z1899,Z1899⟩,⟨(R u20 Z2673 20),(R Z6791 u80 80),(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3733,Z7185,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4208 u86 86) u100 100),Z7359,(R u65 Z65 65)⟩,⟨Z1129,(R (R Z5199 u86 86) u90 90),Z1129,Z1129⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5705 u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z2957 121),Z6890,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4408 u93 93),Z7515,(R u71 Z331 71)⟩,⟨Z1384,(R Z5324 u90 90),Z1384,Z1384⟩,⟨(R (R Z2318 u46 46) u61 61),Z5820,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3375,Z6980,Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4647 u127 127),Z7616,(R (R u76 Z594 76) u80 80)⟩,⟨Z1758,(R (R Z5419 u93 93) u100 100),Z1758,Z1758⟩,⟨Z2589,Z6738,Z2589,Z2589⟩,⟨Z3591,Z7093,Z3591,Z3591⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4954 u78 78) u100 100),Z7757,(R u20 Z877 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5532 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2714 u84 84),Z6808,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3782,Z7217,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4247 u86 86),(R Z7400 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5234 u86 86) u93 93) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2217,Z5748,Z2217,Z2217⟩,⟨(R u121 Z3046 121),Z6914,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R Z4500 u100 100),Z7543,Z387⟩,⟨(R u76 Z1430 76),(R (R Z5361 u90 90) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2413,Z5841,Z2413,Z2413⟩,⟨Z3427,Z7013,Z3427,Z3427⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4672 u127 127),Z7650,(R (R Z650 u78 78) u93 93)⟩,⟨Z1791,(R Z5452 u100 100),Z1791,Z1791⟩,⟨Z2634,Z6755,Z2634,Z2634⟩,⟨Z3649,Z7120,Z3649,Z3649⟩⟩,⟨⟨Z961,(R (R Z4976 u78 78) u93 93),Z7801,Z961⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5567 u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6829,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3830,Z7254,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3907 u86 86),Z7308,(R u1 Z18 1)⟩,⟨(R u20 Z985 20),(R Z5023 u78 78),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z5669 u100 100),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z2855,Z6853,Z2855,Z2855⟩⟩,⟨⟨Z267,(R Z4308 u90 90),(R Z7451 u80 80),Z267⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5284 u86 86) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2243,Z5781,Z2243,Z2243⟩,⟨(R (R Z3123 u122 122) u128 128),(R Z6939 u80 80),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),Z4571,Z7577,(R u76 Z470 76)⟩,⟨(R u1 Z1663 1),(R (R Z5389 u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2473 64),(R Z5868 u127 127),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3501,Z7051,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),Z4722,Z7705,(R u71 Z745 71)⟩,⟨Z1842,Z5481,Z1842,Z1842⟩,⟨Z2660,Z6778,Z2660,Z2660⟩,⟨Z3710,Z7160,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,(R Z4103 u78 78),Z7333,Z35⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5047 u78 78),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2128 121),(R Z5690 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u104 Z2914 104),Z6873,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4368 u127 127),Z7498,(R u71 Z318 71)⟩,⟨Z1365,(R Z5310 u86 86),Z1365,Z1365⟩,⟨(R u76 Z2272 76),Z5805,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3321,Z6964,Z3321,Z3321⟩⟩,⟨⟨Z545,Z4616,Z7596,Z545⟩,⟨Z1715,(R Z5406 u90 90),Z1715,Z1715⟩,⟨(R u121 Z2544 121),Z6725,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,(R Z7073 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4930 u78 78) u86 86),Z7742,(R u65 Z840 65)⟩,⟨Z1905,(R Z5502 u127 127),Z1905,Z1905⟩,⟨(R u20 Z2679 20),Z6795,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3739,(R Z7195 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4221 u86 86),Z7367,(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R (R Z5206 u86 86) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5716 u127 127),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6894,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4416 u93 93),Z7521,(R u7 Z335 7)⟩,⟨Z1389,(R (R Z5333 u90 90) u93 93),Z1389,Z1389⟩,⟨Z2334,Z5826,Z2334,Z2334⟩,⟨Z3382,Z6988,Z3382,Z3382⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4652,Z7622,(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1762 u100 100),(R Z5424 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6742,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3596,Z7097,Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z4959 u78 78),Z7766,(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1957,(R Z5544 u93 93),Z1957,Z1957⟩,⟨(R (R Z2718 u84 84) u100 100),Z6812,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3787,Z7225,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4260 u90 90) u93 93),(R Z7407 u80 80),(R Z163 u12 12)⟩,⟨(R u71 Z1175 71),(R (R Z5252 u86 86) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2223,(R Z5752 u127 127),Z2223,Z2223⟩,⟨(R u121 Z3059 121),Z6920,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4512 u100 100) u127 127),Z7548,(R u1 Z402 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5371 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2427,(R Z5846 u127 127),Z2427,Z2427⟩,⟨Z3443,Z7020,Z3443,Z3443⟩⟩,⟨⟨Z657,Z4686,Z7665,Z657⟩,⟨(R Z1814 u100 100),(R Z5463 u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2640,Z6760,Z2640,Z2640⟩,⟨Z3654,Z7127,Z3654,Z3654⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4994 u78 78) u100 100),Z7815,(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),(R (R Z5571 u93 93) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2771 u125 125),Z6833,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3840,Z7262,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4060 u78 78) u90 90),Z7316,(R u65 Z22 65)⟩,⟨(R u20 Z989 20),(R (R Z5028 u78 78) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u57 Z2091 57),(R Z5673 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2864,Z6859,Z2864,Z2864⟩⟩,⟨⟨Z271,(R Z4316 u93 93),(R Z7468 u80 80),Z271⟩,⟨(R Z1312 u58 58),(R Z5293 u86 86),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2248,Z5786,Z2248,Z2248⟩,⟨Z3231,Z6948,Z3231,Z3231⟩⟩,⟨⟨(R Z514 u12 12),(R Z4587 u127 127),Z7582,(R Z514 u12 12)⟩,⟨(R u1 Z1675 1),(R Z5394 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),(R Z5872 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3512,Z7056,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z751 71),(R Z4727 u127 127),Z7714,(R u71 Z751 71)⟩,⟨Z1874,Z5486,Z1874,Z1874⟩,⟨Z2664,(R Z6782 u80 80),Z2664,Z2664⟩,⟨Z3716,Z7170,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4116 u78 78),Z7349,(R u1 Z40 1)⟩,⟨Z1077,(R Z5051 u78 78),Z1077,Z1077⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5695 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2940 57),Z6881,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4383 u93 93),Z7503,(R u71 Z322 71)⟩,⟨Z1372,(R Z5316 u90 90),Z1372,Z1372⟩,⟨Z2280,(R Z5810 u127 127),Z2280,Z2280⟩,⟨Z3326,Z6969,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z580 76),Z4622,Z7605,(R u76 Z580 76)⟩,⟨Z1729,(R Z5410 u90 90),Z1729,Z1729⟩,⟨(R u121 Z2551 121),Z6730,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3566,(R Z7079 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4935 u78 78) u86 86),Z7747,(R u65 Z849 65)⟩,⟨Z1920,(R Z5508 u127 127),Z1920,Z1920⟩,⟨(R u20 Z2684 20),Z6799,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3756,Z7203,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,(R Z4232 u86 86),Z7381,Z88⟩,⟨(R u7 Z1146 7),(R Z5215 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,(R Z5731 u127 127),Z2198,Z2198⟩,⟨(R u57 Z3021 57),Z6899,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4472 u100 100),Z7527,(R u7 Z340 7)⟩,⟨Z1393,(R (R Z5352 u90 90) u100 100),Z1393,Z1393⟩,⟨(R (R Z2344 u110 110) u125 125),Z5833,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3388,Z6994,Z3388,Z3388⟩⟩,⟨⟨Z609,Z4662,Z7630,Z609⟩,⟨Z1767,(R (R Z5430 u93 93) u127 127),Z1767,Z1767⟩,⟨(R (R Z2612 u118 118) u122 122),Z6747,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3613,Z7104,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z4963 u78 78),Z7772,(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u7 Z1990 7),(R Z5552 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6817,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3805,Z7235,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4279 u90 90),(R Z7415 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1194 20),(R (R (R Z5257 u86 86) u100 100) u127 127),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2230,Z5759,Z2230,Z2230⟩,⟨(R u64 Z3088 64),Z6924,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4534,Z7553,(R u65 Z422 65)⟩,⟨Z1566,(R Z5375 u90 90),Z1566,Z1566⟩,⟨Z2432,Z5850,Z2432,Z2432⟩,⟨Z3449,Z7026,Z3449,Z3449⟩⟩,⟨⟨Z705,(R Z4692 u127 127),Z7676,Z705⟩,⟨Z1820,Z5467,Z1820,Z1820⟩,⟨Z2645,(R Z6764 u80 80),Z2645,Z2645⟩,⟨Z3663,Z7131,Z3663,Z3663⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z5000 u78 78) u100 100),Z7822,(R u20 Z973 20)⟩,⟨(R u104 Z2058 104),(R Z5579 u93 93),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2830,Z6839,Z2830,Z2830⟩,⟨Z3859,Z7275,Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39420 ok39420)
