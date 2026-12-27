import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s29571 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342691) (lf 7969903270327254335548) (lf 90117)) (node (lf 8486322024707362447522) (lf 105557411430416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5973270597) (lf 8043735274921919152174) (lf 5973270597) (lf 5973270597)) (node (lf 16980484325) (lf 7231790286609372577804) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 119859854393360) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1134992876326060056) (lf 1433647) (lf 1433647)) (node (lf 6241853525) (lf 990866691188293640) (lf 6241853525) (lf 6241853525)) (node (lf 136905775456441) (lf 118757188632596) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5704458261) (lf 92364211552291) (lf 5704458261) (lf 5704458261)) (node (lf 3825655849) (lf 6862963500321660567580) (lf 3825655849) (lf 3825655849)) (node (lf 1126020867820241050) (lf 12617244732) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8658067577) (lf 972878680487821348) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572181645) (lf 954870335869190202) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311901) (lf 92366493564968) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 945830694041714696) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 115461069619256) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3252619) (lf 8117540277710028996676) (lf 1597579)) (node (lf 101716168335497) (lf 783718697226534928) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328513094792527882) (lf 9150539923744552026166) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657386792662171752) (lf 6936741460621285212172) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 24740152582149) (lf 107214866432024) (lf 24740152582149) (lf 24740152582149)) (node (lf 3959840787) (lf 94565516541976) (lf 3959840787) (lf 3959840787)) (node (lf 990910679573217476) (lf 990868890211549196) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16980599027) (lf 7969840197942238478356) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 878301994438541356) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023593) (lf 7822257242551085383708) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853149) (lf 990895278490615868) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 1044943972181000228) (lf 3285391) (lf 3285391))) (node (node (lf 778255) (lf 105564055928896) (lf 778255) (lf 778255)) (node (lf 1135012671898730668) (lf 9297942734051098345516) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15638257863) (lf 101164197019656) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 129755526299716) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 837765192095219728) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832672909) (lf 9298113881832055013440) (lf 14832672909) (lf 14832672909)) (node (lf 1024115) (lf 7969840193544191967244) (lf 1024115) (lf 1024115))) (node (node (lf 5301739535) (lf 756694358065217564) (lf 5301739535) (lf 5301739535)) (node (lf 3422855189) (lf 954865381221548056) (lf 3422855189) (lf 3422855189)) (node (lf 119311441649815) (lf 105014769303588) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672121417788) (lf 11140382756) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144219) (lf 819750800632234030) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 9298275991627431346204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 990907373118521426) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 101166478721066) (lf 3375385) (lf 3375385))) (node (node (lf 2214797329) (lf 963886879429279828) (lf 2214797329) (lf 2214797329)) (node (lf 11806492703664705601568) (lf 7896161321232462676012) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117020816129425576) (lf 7305739390291907379208) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162443) (lf 127558113624156) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355835527) (lf 107213658325008) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723179) (lf 116553870327824) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206034056162730178) (lf 963886876006727764) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 945837291111481364) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 981874339434151964) (lf 10403094675) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 136347495825432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526426865689) (lf 120959097602084) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007735) (lf 14496235556) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 100066497511478) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 7084387486198430908456) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 6789068426640514777096) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 7305793452179133595690) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 119859854573658) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 837765193437495342) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 7748524298456525225992) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 8560172056890246201400) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 8560262131081817030716) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 119852807421968) (lf 1384489) (lf 1384489)) (node (lf 5973270537) (lf 9298122879135705120814) (lf 5973270537) (lf 5973270537)) (node (lf 1135037413930598572) (lf 8117234002149041668108) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9597722763) (lf 136352529055760) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 864783491727163416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973385237) (lf 76972189581324) (lf 5973385237) (lf 5973385237)) (node (lf 141303956054201) (lf 6936777493816350752788) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117108525670533) (lf 954870334661230632) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558553) (lf 7895981168451274506268) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 13557555274) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034753) (lf 891816085010481188) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117288054694580748428) (lf 102265521045562) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570745373) (lf 9150539916047970631720) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906709733) (lf 1062924286098178056) (lf 15906709733) (lf 15906709733)) (node (lf 3506479) (lf 129754720993336) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3449251) (lf 8117513257211776352326) (lf 1089541)) (node (lf 101166412513416) (lf 954855485616750608) (lf 101166412513416) (lf 101166412513416)) (node (lf 1663173) (lf 9150449853951027707962) (lf 1663173) (lf 1663173)) (node (lf 974963) (lf 107761535320076) (lf 974963) (lf 974963))) (node (node (lf 95118293049483) (lf 13086867480) (lf 95118293049483) (lf 95118293049483)) (node (lf 133602945163411) (lf 864786790262095896) (lf 133602945163411) (lf 133602945163411)) (node (lf 990909030104334484) (lf 81370236092436) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846315739) (lf 7969876226739257507860) (lf 16846315739) (lf 16846315739))) (node (node (lf 963870385950048390) (lf 107213927071788) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 7822284264148849655836) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 945863680263340100) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 6936741474914936373286) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 1135012670153392192) (lf 1319055) (lf 1319055)) (node (lf 532543) (lf 9297978762848117375020) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 111059801817096) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 120959567364166) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 94568939282476) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 963865983540641808) (lf 129205167038635) (lf 129205167038635)) (node (lf 12322920488879339945998) (lf 1116998268758130752) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1024101) (lf 8560172032700990390284) (lf 1024101) (lf 1024101))) (node (node (lf 95667109314694) (lf 783715955829489692) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825508373) (lf 963875879145439256) (lf 3825508373) (lf 3825508373)) (node (lf 1108004270019068054) (lf 105015708942372) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224522429) (lf 846770192460890148) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537361547) (lf 954858789453594670) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 774711500119310376) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777825) (lf 5460866824533992112136) (lf 1777825) (lf 1777825)) (node (lf 3490073) (lf 111062083518506) (lf 3490073) (lf 3490073))) (node (node (lf 1319069) (lf 116561319690324) (lf 1319069) (lf 1319069)) (node (lf 141300197728417) (lf 9298113870836938735660) (lf 141300197728417) (lf 141300197728417)) (node (lf 136355080077480) (lf 8560117987306438590472) (lf 136355080077480) (lf 136355080077480)) (node (lf 3342667) (lf 7231952437086679138354) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7305658333200028598407) (lf 100066497314832) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 1135023662652096528) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206034056095482002) (lf 1117009263874408532) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 6936723450620822208532) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 1116982328255512604) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 6420223628153316507676) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885015) (lf 860285396503117862) (lf 16711885015) (lf 16711885015)) (node (lf 115457138689183988937637950) (lf 828760191729549348) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 963877534855512118) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 8043618178033072422952) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 7969660047360073564168) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 103366038880306) (lf 3260709) (lf 3260709))) (node (node (lf 88858040197222780681601030) (lf 136350381572208) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940565910645915652) (lf 9297996778346138517550) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 8707754990291166740488) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 8117459206319666413624) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 7453376426261984362564) (lf 1335429)) (node (lf 31338833174537) (lf 756690501989793808) (lf 31338833174537) (lf 31338833174537)) (node (lf 7046995977) (lf 864791189248278582) (lf 7046995977) (lf 7046995977)) (node (lf 7584211023) (lf 828739301008506892) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 107212852920344) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 92366493253656) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704818709) (lf 9396019212) (lf 5704818709) (lf 5704818709)) (node (lf 1153058410315055288) (lf 8560090972305744085012) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 116558232961156) (lf 981891932425502760) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136281) (lf 6862972507520915324956) (lf 66524279136281) (lf 66524279136281)) (node (lf 1567320846287716436) (lf 15570821224) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 17249050817) (lf 891820483057057828) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615890572) (lf 1135009371618508858) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399599773) (lf 9298122875837170237480) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892455) (lf 7453232278088559411208) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 120958896275516) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 8560280150977884684358) (lf 4630585349)) (node (lf 1044936279962468488) (lf 1116985074618007568) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13624713357) (lf 954865383100809274) (lf 13624713357) (lf 13624713357)) (node (lf 7718199347) (lf 118756651761676) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 117660831105048) (lf 10537246853) (lf 10537246853)) (node (lf 1089973376418857106) (lf 1116988373152940056) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 65426781003799) (lf 882810540257738772) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846119099) (lf 7969885233938512265236) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054144109948558278664) (lf 981879287706239020) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 136352328261814) (lf 9298023790048298139676) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 909835982755938374) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 111061815083046) (lf 3326221) (lf 3326221))) (node (node (lf 1564827) (lf 117660831105102) (lf 1564827) (lf 1564827)) (node (lf 1581247) (lf 7822284272944942678060) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 129755928952906) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 10939662403) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 1135002771930857488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020456222141603906) (lf 981901273039798350) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 765693303332306964) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784716) (lf 878304192388087836) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 499733) (lf 116553870327832) (lf 499733) (lf 499733)) (node (lf 5973401685) (lf 108864469516324) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609606779068) (lf 990885382684229668) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698111123) (lf 1116988373152940067) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 9297933724652820332584) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 6789032397843495747592) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 6936777505910978658346) (lf 3440925) (lf 3440925))) (node (node (lf 319523) (lf 981902377450422358) (lf 319523) (lf 319523)) (node (lf 1153027620231151776) (lf 1116987273641852972) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742795) (lf 7969840191345168711688) (lf 7315742795) (lf 7315742795)) (node (lf 3457359) (lf 7305793456577180106802) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2751602697) (lf 105564055535632) (lf 2751602697) (lf 2751602697)) (node (lf 130304812884139) (lf 756690501989793816) (lf 130304812884139) (lf 130304812884139)) (node (lf 5973385299) (lf 1135024762163953750) (lf 5973385299) (lf 5973385299)) (node (lf 2039929) (lf 6789167512429386874900) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 774711505823563816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 7822176177757792567324) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 882798991828877354) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 972875381952888868) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186389) (lf 107214598438966) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064438813) (lf 7896071247040891846696) (lf 33539064438813) (lf 33539064438813)) (node (lf 1597603) (lf 765686706262540296) (lf 1597603) (lf 1597603)) (node (lf 3211559) (lf 118759201898546) (lf 3211559) (lf 3211559))) (node (node (lf 96218610196615) (lf 1135043456478969976) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026937276495052932) (lf 8043645202929371578414) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788193594314408036) (lf 8117540244724680163336) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277149) (lf 8707854095871248138296) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 8560181070686570725444) (lf 1335431)) (node (lf 57727112224777) (lf 864776894657298448) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 972854491231846412) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 95668450738200) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 819749693805658136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 891789698409218060) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 7969822183543728963604) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 1134999476013858856) (lf 3691192343) (lf 3691192343)) (node (lf 3825541145) (lf 783712104586002460) (lf 3825541145) (lf 3825541145)) (node (lf 1567320846287667228) (lf 882803389875388466) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3162371) (lf 1044942872669356068) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 954870336271843392) (lf 778273) (lf 778273)) (node (lf 139101174472877) (lf 1134999473396514856) (lf 139101174472877) (lf 139101174472877)) (node (lf 7986798631) (lf 7305676339897124077576) (lf 7986798631) (lf 7986798631)) (node (lf 3473723) (lf 115461874925636) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 32438613270539) (lf 954857684640038928) (lf 32438613270539) (lf 32438613270539)) (node (lf 1613965) (lf 1135012667535769664) (lf 1613965) (lf 1613965)) (node (lf 16846315699) (lf 7231952416195958210572) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 136350381572120) (lf 1171471) (lf 1171471)) (node (lf 3825623061) (lf 100063074762776) (lf 3825623061) (lf 3825623061)) (node (lf 103367511432038389123694614) (lf 990873288258060308) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727732019293) (lf 8117513229723985657876) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 84628054252200188107194376) (lf 1116987276527599660) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 32439015923739) (lf 9150539909450900865052) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353237) (lf 972888576562495562) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 6936804525309719674918) (lf 3457297) (lf 3457297))) (node (node (lf 855771900466610318) (lf 13087146062) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1581121) (lf 954857684640317484) (lf 1581121) (lf 1581121)) (node (lf 8121032745) (lf 7231925392399170682888) (lf 8121032745) (lf 8121032745)) (node (lf 3293511) (lf 129756465823826) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 13086425104) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 954868679756480528) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092925651) (lf 1117010363385823310) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986667575) (lf 846758097832935444) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 954852741669879836) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 1117009263874179096) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 115461539381284) (lf 5973401625) (lf 5973401625)) (node (lf 1056891) (lf 13153894436) (lf 1056891) (lf 1056891))) (node (node (lf 1286173) (lf 1135014320159031342) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 9297942731852075089960) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 8707493781512778776584) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 6936804527508742930474) (lf 3359007) (lf 3359007))) (node (node (lf 1400995) (lf 1117010368419266646) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 7822239238048180518958) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 7969876220142187741192) (lf 16846266603) (lf 16846266603)) (node (lf 3227987) (lf 7305793459875714990136) (lf 3227987) (lf 3227987)))) (node (node (node (lf 92368171745412) (lf 116561319460880) (lf 92368171745412) (lf 92368171745412)) (node (lf 129754989961386) (lf 864776894657298456) (lf 129754989961386) (lf 129754989961386)) (node (lf 5704933445) (lf 12818907144) (lf 5704933445) (lf 5704933445)) (node (lf 8121032761) (lf 107762072190996) (lf 8121032761) (lf 8121032761))) (node (node (lf 1946361877) (lf 878301994170105896) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651826838) (lf 9150341751067296202780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 12819251250) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 882806686598234148) (lf 2023663) (lf 2023663))) (node (node (lf 103914654638229) (lf 864793393975787578) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362575901) (lf 9298023796645367906344) (lf 4362575901) (lf 4362575901)) (node (lf 860261) (lf 846751500763168776) (lf 860261) (lf 860261)) (node (lf 3506473) (lf 103366441533496) (lf 3506473) (lf 3506473))) (node (node (lf 100617059360903) (lf 94560952975376) (lf 100617059360903) (lf 100617059360903)) (node (lf 126458200121538) (lf 95665028448302) (lf 126458200121538) (lf 126458200121538)) (node (lf 13429788193594314358828) (lf 666609713080860684) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3162467) (lf 8560172059089269456956) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 8560199080687033729084) (lf 286725)) (node (lf 8486285992611741450374) (lf 5234688016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047012421) (lf 954858786031042606) (lf 7047012421) (lf 7047012421)) (node (lf 139104127590573) (lf 7305577262904345001996) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2885787659) (lf 10939662352) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 774711497837576216) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076821) (lf 1062924286098661384) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775325369) (lf 120956211920916) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5704491029) (lf 92369916117032) (lf 5704491029) (lf 5704491029)) (node (lf 3825655833) (lf 7084324429206577840156) (lf 3825655833) (lf 3825655833)) (node (lf 1126020867820175514) (lf 13154902084) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8658067569) (lf 990893079265738788) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730837) (lf 963872585778118714) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094009373) (lf 1116985074618318888) (lf 4094009373) (lf 4094009373)) (node (lf 827461) (lf 972852292208590856) (lf 827461) (lf 827461)) (node (lf 3359023) (lf 118759604551736) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3309943) (lf 8560262135479863541828) (lf 1335443)) (node (lf 128105521160359) (lf 837761893560287248) (lf 128105521160359) (lf 128105521160359)) (node (lf 12175328519691862294538) (lf 9298113876334496874550) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200723052) (lf 97865930522636) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 24740957921293) (lf 105564055535640) (lf 24740957921293) (lf 24740957921293)) (node (lf 7718002739) (lf 1116987273641295896) (lf 7718002739) (lf 7718002739)) (node (lf 8117540287063797563540) (lf 1044912086343999500) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980599019) (lf 8117414150532183326740) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 837764099630121004) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 9150422815860589019164) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766869) (lf 1062952873400983612) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293443) (lf 990907372917112868) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 107215269527616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1135012671898730652) (lf 7084369473998944649260) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638257831) (lf 103363220307976) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 111063962566726) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 96218878664843) (lf 864786790262095888) (lf 96218878664843) (lf 96218878664843)) (node (lf 15906611341) (lf 963875880890449984) (lf 15906611341) (lf 15906611341)) (node (lf 8389599317) (lf 8560136003903971360780) (lf 8389599317) (lf 8389599317))) (node (node (lf 5301985295) (lf 878294296783290396) (lf 5301985295) (lf 5301985295)) (node (lf 417829) (lf 1135009369000722456) (lf 417829) (lf 417829)) (node (lf 135804250415255) (lf 1564708) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067180221) (lf 891803990382395428) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3959644179) (lf 837765199141748782) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648939) (lf 6420241649148895789096) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810649) (lf 990910671653404760) (lf 1810649) (lf 1810649)) (node (lf 3408153) (lf 103365502009386) (lf 3408153) (lf 3408153))) (node (node (lf 4362346521) (lf 963886881576763476) (lf 4362346521) (lf 4362346521)) (node (lf 11806492703664705568800) (lf 8043735273822407524396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 128108541542568) (lf 7748461248061741924360) (lf 128108541542568) (lf 128108541542568)) (node (lf 3244363) (lf 129757136912476) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208417415) (lf 94568939094032) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 981901273039798288) (lf 59926403964941) (lf 59926403964941)) (node (lf 8043744303020015894674) (lf 9150548947436481200212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 972858889278357524) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 981891931620196380) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 138546787516440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 120952655151140) (lf 8120901657) (lf 8120901657)) (node (lf 1007727) (lf 14764703780) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569869) (lf 107214598160438) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362575931) (lf 837761894902612008) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 7231790284410349322248) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 8560172049193664806954) (lf 3522847) (lf 3522847))) (node (node (lf 30239724216359) (lf 1117012567442522202) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 7896044228741662457902) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 7969885227341442498568) (lf 16846250155) (lf 16846250155)) (node (lf 3490135) (lf 8707746009480191049784) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 8707836083671761879100) (lf 1106053)) (node (lf 31338833174565) (lf 7516389392) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047012361) (lf 1116988373153480750) (lf 7047012361) (lf 7047012361)) (node (lf 1957999) (lf 8559955859918876213260) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 138549404860432) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 92364211552280) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820741) (lf 765688908842614796) (lf 6241820741) (lf 6241820741)) (node (lf 136904835801273) (lf 7231925398996240449556) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85771907383428) (lf 963862690173468712) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023607) (lf 774704905331245084) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 14765514844) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969217) (lf 972880879511109668) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615939732) (lf 107214866874426) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557187757) (lf 9298113868637915480104) (lf 106115557187757) (lf 106115557187757)) (node (lf 15638241477) (lf 91268592222216) (lf 15638241477) (lf 15638241477)) (node (lf 3522863) (lf 107764756545596) (lf 3522863) (lf 3522863)))) (node (node (node (lf 872488965) (lf 3506553) (lf 8560235114981610897478) (lf 872488965)) (node (lf 127555698237606) (lf 963862685005709328) (lf 127555698237606) (lf 127555698237606)) (node (lf 1810635) (lf 9298023806540972556346) (lf 1810635) (lf 1810635)) (node (lf 942163) (lf 108861046964236) (lf 942163) (lf 942163))) (node (node (lf 10537246859) (lf 116553870237720) (lf 10537246859) (lf 10537246859)) (node (lf 837769598262853778) (lf 95662746484760) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 990910679573102740) (lf 860278798225293332) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16846315707) (lf 8117450179329202356244) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 954857689941966892) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297257) (lf 7896071240443822080028) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766813) (lf 972885278027612228) (lf 139103053766813) (lf 139103053766813)) (node (lf 3244301) (lf 101166210285606) (lf 3244301) (lf 3244301))) (node (node (lf 1564833) (lf 116559171977294) (lf 1564833) (lf 1564833)) (node (lf 516155) (lf 7084387488397454164012) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 115457848393736) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 127556637229126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 882786900221427845) (lf 105564055560256) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 102816082649227) (lf 981880382318559248) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339913230) (lf 1135012667536048192) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1024085) (lf 8560181039900245147660) (lf 1024085) (lf 1024085))) (node (node (lf 10035172900632860393480) (lf 819744752848519196) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 466981) (lf 105560632983576) (lf 466981) (lf 466981)) (node (lf 1108004270018969750) (lf 105015977410596) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139104127525053) (lf 909820588183601188) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550643867) (lf 954870335063883822) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 7895981175048344272936) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752254075040) (lf 630578717038575624) (lf 140752254075040) (lf 140752254075040)) (node (lf 3522841) (lf 115460130095146) (lf 3522841) (lf 3522841))) (node (node (lf 1581217) (lf 1117009268907638868) (lf 1581217) (lf 1581217)) (node (lf 869299194305118368) (lf 963864885774172204) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925227) (lf 8707691939896383438856) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 8707691962986127622194) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1122313) (lf 107214597963792) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 1135024762163740688) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 1135023662652325972) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 8707610881700160389140) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 1116999920441557020) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 6862945485923151052828) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 909818390569893926) (lf 16711885013) (lf 16711885013)) (node (lf 2105595) (lf 846774590507466788) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663780156267462668) (lf 981884785264377910) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094124077) (lf 9150422822457658785832) (lf 4094124077) (lf 4094124077)) (node (lf 1925283) (lf 8117233999950018412552) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 107764085456946) (lf 3309861) (lf 3309861))) (node (node (lf 88859811084653856798556166) (lf 136352529055856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369674949) (lf 864786791201767470) (lf 15369674949) (lf 15369674949)) (node (lf 68727060930667) (lf 8560199052099731406856) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539291) (lf 8560181064089500958776) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 7748524331441874059332) (lf 1597573)) (node (lf 57727112241161) (lf 774704900767711248) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047159817) (lf 7822284278442500816950) (lf 7047159817) (lf 7047159817)) (node (lf 7584210991) (lf 846753699786424332) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 92369915805720) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 1116985074618007576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530437) (lf 801717705861644300) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531562716496056) (lf 6936804515414115024916) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 954848892909928580) (lf 107213658914856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543145) (lf 7084333436405832597532) (lf 4362543145) (lf 4362543145)) (node (lf 1567303803656110108) (lf 15839256684) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2105593) (lf 945863679390810148) (lf 2105593) (lf 2105593))) (node (node (lf 270363) (lf 1135014320964337722) (lf 270363) (lf 270363)) (node (lf 139100906021037) (lf 981877085260431400) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047274567) (lf 8117315064743311228936) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 127555966140476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 8117540285406610391122) (lf 1409392645)) (node (lf 127555698237576) (lf 1134999473395925008) (lf 127555698237576) (lf 127555698237576)) (node (lf 15906463885) (lf 9298276008120105762874) (lf 15906463885) (lf 15906463885)) (node (lf 16577880275) (lf 120955675049996) (lf 16577880275) (lf 16577880275))) (node (node (lf 11610988677) (lf 119859854393368) (lf 11610988677) (lf 11610988677)) (node (lf 8929061901273685835922) (lf 1135002771930857496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426780905495) (lf 882786897200971796) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298289549712696230074) (lf 8117459186528457113620) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210772) (lf 981891932693938220) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136351858475176) (lf 954848888547295260) (lf 136351858475176) (lf 136351858475176)) (node (lf 2072797) (lf 990900776048754758) (lf 2072797) (lf 2072797)) (node (lf 3375377) (lf 118758396592166) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 119857706909774) (lf 1237135) (lf 1237135)) (node (lf 1564859) (lf 864785693971841068) (lf 1564859) (lf 1564859)) (node (lf 8121098345) (lf 129751499767816) (lf 8121098345) (lf 8121098345)) (node (lf 3293509) (lf 118761349382226) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 2349006864) (lf 2617434119) (lf 2617434119)) (node (lf 8633913990596238000266) (lf 864791188308672528) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438002440724053245970) (lf 116555749425230) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 9932406804) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784712) (lf 864780749122306076) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 303125) (lf 138546787237912) (lf 303125) (lf 303125)) (node (lf 66526426882133) (lf 108858027065380) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445872513899808129212) (lf 11945787428) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550627467) (lf 1116988376039227438) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109979) (lf 6862972514117985091624) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 7231754255613330292744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 7453286339975785627690) (lf 3473693) (lf 3473693))) (node (node (lf 352291) (lf 981902379597906006) (lf 352291) (lf 352291)) (node (lf 1153027620231119008) (lf 1135001672419770412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742763) (lf 8560136001704948105224) (lf 7315742763) (lf 7315742763)) (node (lf 3490127) (lf 7969876243231931924530) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2751668233) (lf 107215269134352) (lf 2751668233) (lf 2751668233)) (node (lf 130303739125901) (lf 774704900767711256) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995625029) (lf 9298276023513268551766) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147481) (lf 97866467393556) (lf 8121147481) (lf 8121147481))) (node (node (lf 1220629) (lf 878296496611885096) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 7895963154052764991516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 909820589593149482) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056439) (lf 1044932977064558628) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 1116999922186387510) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860077) (lf 8043645199630836695080) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 9127100424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 120958225186866) (lf 3326247) (lf 3326247))) (node (node (lf 127005338443943) (lf 1135043458626453624) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 9150449847353957941294) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 8560262102494514708488) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293533) (lf 7305793462074738245692) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 7969939303522319876164) (lf 1597575)) (node (lf 57728185999369) (lf 954848888546885648) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033081278475) (lf 9298023804341949300790) (lf 50033081278475) (lf 50033081278475)) (node (lf 131407344877742) (lf 1044912086343516172) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1155085) (lf 100066497314840) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 864785690750451736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510599237781) (lf 909804096918732812) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389615707) (lf 8117396136133673811988) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 1135014319756378152) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 9150368772665060474908) (lf 8120639529) (lf 8120639529)) (node (lf 14832853205) (lf 972882534818578482) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 1062957271447273508) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 963875884313002048) (lf 221207) (lf 221207)) (node (lf 139101174472861) (lf 9298275998224501112872) (lf 139101174472861) (lf 139101174472861)) (node (lf 6912794663) (lf 8560054936911655288840) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 118760409858116) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 94565516541968) (lf 58827831877675) (lf 58827831877675)) (node (lf 1941725) (lf 8043735284817523802176) (lf 1941725) (lf 1941725)) (node (lf 16309182643) (lf 7305739392490930634764) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 136352529055768) (lf 1140973579) (lf 1140973579)) (node (lf 466995) (lf 1116992771199516696) (lf 466995) (lf 466995)) (node (lf 119311441748167) (lf 1062930883168428052) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389501021) (lf 8117540251321749930004) (lf 8389501021) (lf 8389501021))) (node (node (lf 1269787) (lf 1116999921515298860) (lf 1269787) (lf 1269787)) (node (lf 67623924949035) (lf 9298113862040845713436) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832803997) (lf 990902975072010314) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 7231970444888118886438) (lf 3490065) (lf 3490065))) (node (node (lf 2214830105) (lf 136352529055822) (lf 2214830105) (lf 2214830105)) (node (lf 11806208975238779568160) (lf 94565516820524) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136904835915945) (lf 7305712368694143107080) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375433) (lf 120960775323736) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208302727) (lf 89620666875920) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 981890277923356688) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211795902611) (lf 1135024762163740750) (lf 118211795902611) (lf 118211795902611)) (node (lf 113038991888536552793096246) (lf 882786895388770324) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5570207763) (lf 954870333855924252) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258023) (lf 1135023662652096536) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882073) (lf 115455096930340) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056887) (lf 13288128548) (lf 1056887) (lf 1056887))) (node (node (lf 51129237069837) (lf 837769597188259894) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 7084369471799921393704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 666607514057605128) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 7231952432688632627242) (lf 3408159) (lf 3408159))) (node (node (lf 1466531) (lf 1135024764781297750) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 9150404811357684154414) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 8117450172732132589576) (lf 15906726059) (lf 15906726059)) (node (lf 3277139) (lf 7748515317645549535288) (lf 3277139) (lf 3277139)))) (node (node (node (lf 92368171745412) (lf 117658683621392) (lf 92368171745412) (lf 92368171745412)) (node (lf 129753983303820) (lf 954848888546885656) (lf 129753983303820) (lf 129753983303820)) (node (lf 46734814781461) (lf 860290892048072712) (lf 46734814781461) (lf 46734814781461)) (node (lf 8120901689) (lf 108861583835156) (lf 8120901689) (lf 8120901689))) (node (node (lf 46731190542357) (lf 837761900606865448) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 9297915703657241051164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 12819300408) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023615) (lf 891813885987192868) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682645) (lf 102265520767034) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389140541) (lf 954855485617061928) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 882780298319003656) (lf 7047258149) (lf 7047258149)) (node (lf 3162411) (lf 107764488110136) (lf 3162411) (lf 3162411))) (node (node (lf 127005875364007) (lf 95660598820880) (lf 127005875364007) (lf 127005875364007)) (node (lf 117661100425350) (lf 1116988373153202222) (lf 117661100425350) (lf 117661100425350)) (node (lf 16980484331) (lf 81373255860236) (lf 16980484331) (lf 16980484331)) (node (lf 3228003) (lf 7969885255928744820796) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 7969939299124273365052) (lf 90119)) (node (lf 8486322021408760414342) (lf 116553869885456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4765294601) (lf 9150539919346505515054) (lf 4765294601) (lf 4765294601)) (node (lf 15906676909) (lf 7748299120674179547148) (lf 15906676909) (lf 15906676909))) (node (node (lf 5033271307) (lf 13087146000) (lf 5033271307) (lf 5033271307)) (node (lf 61026049810471) (lf 819747494782369816) (lf 61026049810471) (lf 61026049810471)) (node (lf 5973385285) (lf 666609717040283660) (lf 5973385285) (lf 5973385285)) (node (lf 141303956185305) (lf 127553281785876) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 83418980732527781374738436) (lf 92364211773480) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639543) (lf 774704903049543708) (lf 8120639543) (lf 8120639543)) (node (lf 1126020317460381850) (lf 13154115652) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658067521) (lf 1044936275599491108) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730829) (lf 981886984287633466) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107757) (lf 1134999473396236328) (lf 8389107757) (lf 8389107757)) (node (lf 827429) (lf 990866690986508296) (lf 827429) (lf 827429)) (node (lf 3408175) (lf 120958627840056) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3375481) (lf 8560280149878373056580) (lf 1597587)) (node (lf 128104447402121) (lf 864783491727163408) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291233317385788735498) (lf 9298276005921082507318) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723048) (lf 101164465455116) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887652990688889487364) (lf 107215269134360) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816619585683) (lf 1135001672419213336) (lf 102816619585683) (lf 102816619585683)) (node (lf 990910679573217428) (lf 1062926485121916940) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16980599003) (lf 7305793440084505690132) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 864785697394393132) (lf 14429642887) (lf 14429642887)) (node (lf 66524279021593) (lf 9297996768450533867548) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733455517) (lf 891820484734795844) (lf 121510733455517) (lf 121510733455517)) (node (lf 3318163) (lf 1044953867785797668) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 1116998271643877440) (lf 1319067) (lf 1319067)) (node (lf 1135011022429847708) (lf 7822239236948668891180) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040911047) (lf 107761266884616) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 115462009143366) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 95662746484752) (lf 129204361732267) (lf 129204361732267)) (node (lf 1062970471896088716) (lf 9298122889031309770816) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1024121) (lf 8707709956493916209164) (lf 1024121) (lf 1024121))) (node (node (lf 11745222795) (lf 774708756574732316) (lf 11745222795) (lf 11745222795)) (node (lf 417813) (lf 105558351282200) (lf 417813) (lf 417813)) (node (lf 1108004270019068102) (lf 778276) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139105067049149) (lf 990883183660941348) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107389979) (lf 864786796906020910) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 6715389554328785485864) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810593) (lf 1062970465587028060) (lf 1810593) (lf 1810593)) (node (lf 3424537) (lf 107763548586026) (lf 3424537) (lf 3424537))) (node (node (lf 4362346513) (lf 981901280086278228) (lf 4362346513) (lf 4362346513)) (node (lf 106115557171361) (lf 954857686519414828) (lf 106115557171361) (lf 106115557171361)) (node (lf 1117020816129425576) (lf 7969822176946659196936) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260747) (lf 129757942218856) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355901063) (lf 107213926793232) (lf 13355901063) (lf 13355901063)) (node (lf 33538124849165) (lf 116555749425168) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929188018558074372242) (lf 9298122900026426048596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 990873288056274964) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 89620667564060) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1135043453861691416) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 129755190755364) (lf 14564384981) (lf 14564384981)) (node (lf 974959) (lf 15570108452) (lf 974959) (lf 974959))) (node (node (lf 85835946946058649289785356) (lf 954863187500105782) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222026797) (lf 7822257249148155150376) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 7305577260705321746440) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 8560181056392919564330) (lf 3178789) (lf 3178789))) (node (node (lf 30239321546759) (lf 1135026963804553306) (lf 30239321546759) (lf 30239321546759)) (node (lf 1728707) (lf 837765195719196718) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 8117459179931387346952) (lf 15772246187) (lf 15772246187)) (node (lf 3359067) (lf 7748524324844804292664) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 8560280145480326545468) (lf 1138821)) (node (lf 22542605918217) (lf 136347495104528) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047159877) (lf 1135002771931398190) (lf 7047159877) (lf 7047159877)) (node (lf 7584211051) (lf 9395535884) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476770955) (lf 138551552344080) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 954855485616750616) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995510293) (lf 9395757068) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315186392) (lf 7305712375291212873748) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 954848892909928580) (lf 963877533915988008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772715033) (lf 9150359765465805717532) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 14764728412) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050873) (lf 1044938474622779428) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939724) (lf 1116994973108994106) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187741) (lf 963862686750916648) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676933) (lf 6936723444023752441864) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 108864268189756) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 8117540278809540624454) (lf 1409359877)) (node (lf 127554691580040) (lf 981877083783626768) (lf 127554691580040) (lf 127554691580040)) (node (lf 1941707) (lf 954865381221711930) (lf 1941707) (lf 1941707)) (node (lf 942131) (lf 111060070252556) (lf 942131) (lf 942131))) (node (node (lf 11610988683) (lf 116561319460888) (lf 11610988683) (lf 11610988683)) (node (lf 1089973376620322978) (lf 954858784151683096) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1761367) (lf 12819005460) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 8560172037099036901396) (lf 16846250203) (lf 16846250203))) (node (node (lf 48932092846101) (lf 954870334929666092) (lf 48932092846101) (lf 48932092846101)) (node (lf 136902151184553) (lf 864776897878818844) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810645) (lf 990899676537126980) (lf 1810645) (lf 1810645)) (node (lf 3260685) (lf 103365233573926) (lf 3260685) (lf 3260685))) (node (node (lf 1269911) (lf 116561319460942) (lf 1269911) (lf 1269911)) (node (lf 516151) (lf 7822257251347178405932) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 118756383326216) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 129755660517446) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 10939383875) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 95665028186128) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 9298276011418640646208) (lf 1728595) (lf 1728595)) (node (lf 13724936103172049240148) (lf 8117513225325939146764) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 10035172900632860393480) (lf 878301993364799516) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 466965) (lf 1116998268757737496) (lf 466965) (lf 466965)) (node (lf 1108003719927611542) (lf 107764957872164) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609606910172) (lf 945849385739436068) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698127515) (lf 981880387217866798) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393243) (lf 774711502401011752) (lf 138001394393243) (lf 138001394393243)) (node (lf 876645) (lf 6272523563778688778248) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 120957688315946) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 1135023665269669972) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151800) (lf 9150548925446248644652) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449976939) (lf 7231970428395444469768) (lf 7449976939) (lf 7449976939)) (node (lf 3408207) (lf 7231970451485188653106) (lf 3408207) (lf 3408207)))) (node (node (node (lf 22541666230281) (lf 102265520603152) (lf 22541666230281) (lf 22541666230281)) (node (lf 11068532865973856059428) (lf 138546787516432) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 51133264076883) (lf 9298276022413756923988) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577650871) (lf 93468420816916) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 1134996726765027356) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 7084306414808068325404) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354006221012) (lf 1062940778773078054) (lf 136354006221012) (lf 136354006221012)) (node (lf 2105591) (lf 882803388063301668) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736230924) (lf 981891933365026870) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 864783492666884136) (lf 4094124061) (lf 4094124061)) (node (lf 1990851) (lf 8559955857719852957704) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 111062620389426) (lf 3326245) (lf 3326245))) (node (node (lf 88859811120682653817520134) (lf 138549404860528) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295801989) (lf 7822284274044454305838) (lf 14295801989) (lf 14295801989)) (node (lf 68727060930661) (lf 8117513223126915891208) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178845) (lf 8707755016679445807160) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 7969885260326791331908) (lf 1138823)) (node (lf 31338833158153) (lf 783712100156669968) (lf 31338833158153) (lf 31338833158153)) (node (lf 1477237858288320520) (lf 7896071254737473241142) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 7449731119) (lf 882782497342259212) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 94568939094040) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260774) (lf 1134999473395925016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530389) (lf 846753702135431180) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445854497302006923448) (lf 7231952420594004721684) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 116558702747780) (lf 1116985077504344104) (lf 116558702747780) (lf 116558702747780)) (node (lf 4362543129) (lf 783712102304301084) (lf 4362543129) (lf 4362543129)) (node (lf 1567320846287716380) (lf 15838576735) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249018049) (lf 972885277557686308) (lf 17249018049) (lf 17249018049))) (node (node (lf 270359) (lf 105564055650368) (lf 270359) (lf 270359)) (node (lf 139100906021021) (lf 9298140890235679752232) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 93467615510536) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 129754989428796) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 8560280157574954451026) (lf 2483134469)) (node (lf 1400875) (lf 783720896249823248) (lf 1400875) (lf 1400875)) (node (lf 1810629) (lf 954868679756595264) (lf 1810629) (lf 1810629)) (node (lf 16577880243) (lf 127552744914956) (lf 16577880243) (lf 16577880243))) (node (node (lf 11611119757) (lf 10939662360) (lf 11611119757) (lf 11611119757)) (node (lf 4094107699) (lf 864791188308672536) (lf 4094107699) (lf 4094107699)) (node (lf 103367511432038939215151126) (lf 909808494965243924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 8560181044298291658772) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252196339615170568) (lf 94568939651116) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136352328261800) (lf 1134992876326469660) (lf 136352328261800) (lf 136352328261800)) (node (lf 1810589) (lf 1062958370959122502) (lf 1810589) (lf 1810589)) (node (lf 3408145) (lf 120957419880486) (lf 3408145) (lf 3408145))) (node (node (lf 1564823) (lf 119859854393422) (lf 1564823) (lf 1564823)) (node (lf 1564855) (lf 9150449846254446313516) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 6789203534629336137736) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 120960372670546) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 10938941456) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 1135007169977434128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 1117009263874179150) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896951) (lf 801722100888141844) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224996691971768328) (lf 89620667285532) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1499191) (lf 963886874261880856) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 111063492804644) (lf 48934106603545) (lf 48934106603545)) (node (lf 1139548160517701820) (lf 12348489764) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14698373275) (lf 1116988373153112110) (lf 14698373275) (lf 14698373275)) (node (lf 138001260044443) (lf 783718699374067752) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 7305541231908302716936) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 7748434245155675324458) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 117658683834454) (lf 417827) (lf 417827)) (node (lf 1597507) (lf 9298276000423524368428) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 7305793433487435923464) (lf 7181262891) (lf 7181262891)) (node (lf 3539279) (lf 7969885250431186681906) (lf 3539279) (lf 3539279)))) (node (node (node (lf 92368171745412) (lf 10939383824) (lf 92368171745412) (lf 92368171745412)) (node (lf 130304812884109) (lf 783712100156669976) (lf 130304812884109) (lf 130304812884109)) (node (lf 6241820755) (lf 1135043453861691504) (lf 6241820755) (lf 6241820755)) (node (lf 8658034777) (lf 101165002326036) (lf 8658034777) (lf 8658034777))) (node (node (lf 46730922074131) (lf 783718705078321192) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925158) (lf 8043537106642709839900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 990885382885965866) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 1062947375842476068) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186381) (lf 1135007172595253302) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860061) (lf 864783494948585512) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 801715503818375176) (lf 1876069) (lf 1876069)) (node (lf 3424553) (lf 127555295051826) (lf 3424553) (lf 3424553))) (node (node (lf 100616656707719) (lf 85763786211344) (lf 100616656707719) (lf 100616656707719)) (node (lf 5839118407) (lf 9298023799943902789678) (lf 5839118407) (lf 5839118407)) (node (lf 13429788193594314407980) (lf 8560280116893024223240) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3318163) (lf 7969876248729490063420) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 8117513256112264724548) (lf 1204363)) (node (lf 10920940896786378440740) (lf 1134992876326060048) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12175328519692063694914) (lf 954863182198456374) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856946281) (lf 91268860657676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559947) (lf 107214597963800) (lf 15944059559947) (lf 15944059559947)) (node (lf 1466419) (lf 954857684640038936) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 945832893937762316) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389615675) (lf 8707691946493453205524) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 783720904101576748) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 9297942725255005323292) (lf 8120639513) (lf 8120639513)) (node (lf 1810651) (lf 990889780932476978) (lf 1810651) (lf 1810651)) (node (lf 3195139) (lf 972886377069330468) (lf 3195139) (lf 3195139))) (node (node (lf 221199) (lf 963877535526600768) (lf 221199) (lf 221199)) (node (lf 139100905906333) (lf 6715398563727063498796) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040927463) (lf 8707628889501600137224) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 120959433146436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 1116987273641295888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810573) (lf 954868681635692608) (lf 1810573) (lf 1810573)) (node (lf 1126035163082014898) (lf 8560117989505461846028) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1140973575) (lf 138549404860440) (lf 1140973575) (lf 1140973575)) (node (lf 4094058533) (lf 1135007169977434136) (lf 4094058533) (lf 4094058533)) (node (lf 135804250415315) (lf 105014500835364) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389500989) (lf 8560262109091584475156) (lf 8389500989) (lf 8389500989))) (node (node (lf 1946378259) (lf 1135001675037114412) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665770) (lf 1116978477548830748) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778331) (lf 1044946171204460618) (lf 778331) (lf 778331)) (node (lf 3522833) (lf 7305757421183091310630) (lf 3522833) (lf 3522833))) (node (node (lf 2214830097) (lf 138549404860494) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705601592) (lf 1116987273641574444) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835899561) (lf 7969795155348894924808) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424585) (lf 127557845188696) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355786375) (lf 107212852920336) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 105560632983568) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605361361107) (lf 138546787516494) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 891794094777729044) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 963859940924637212) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258007) (lf 1117010363385823256) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901717) (lf 118760074313764) (lf 8120901717) (lf 8120901717)) (node (lf 1056879) (lf 13556596772) (lf 1056879) (lf 1056879))) (node (node (lf 33537050976269) (lf 878304194132918326) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 9150404808059149271080) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 81372987424776) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 7453313361573549899818) (lf 3440927) (lf 3440927))) (node (node (lf 3020234789) (lf 1135024766928781398) (lf 3020234789) (lf 3020234789)) (node (lf 680003) (lf 9297978763947629002798) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 8560172030501967134728) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 7969876246530466807864) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11275411590) (lf 117660831105040) (lf 11275411590) (lf 11275411590)) (node (lf 1062952877763674252) (lf 85769423388696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5704933397) (lf 882780300131205128) (lf 5704933397) (lf 5704933397)) (node (lf 113643749955258445145505848) (lf 111060607123476) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1677893637) (lf 878304193193394216) (lf 1677893637) (lf 1677893637)) (node (lf 1515577) (lf 6420241642551826022428) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241098) (lf 12348809272) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1958079) (lf 909828284765110308) (lf 1958079) (lf 1958079))) (node (node (lf 103914654638221) (lf 107214866595898) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221912093) (lf 963862685006020648) (lf 35738221912093) (lf 35738221912093)) (node (lf 893029) (lf 891787497707962376) (lf 893029) (lf 893029)) (node (lf 3309867) (lf 108863999754296) (lf 3309867) (lf 3309867))) (node (node (lf 127005875298439) (lf 100059182202896) (lf 127005875298439) (lf 127005875298439)) (node (lf 126457193447558) (lf 1135002771931119662) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104127639725) (lf 6567707499954620760076) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260771) (lf 8117459208518689669180) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 155659) (lf 3260781) (lf 8117540273311982485564) (lf 155659)) (node (lf 8486322024707295297670) (lf 117653515730960) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047159879) (lf 9298113871936450363438) (lf 7047159879) (lf 7047159879)) (node (lf 16980484269) (lf 7969660049559096819724) (lf 16980484269) (lf 16980484269))) (node (node (lf 5033517067) (lf 136350381572112) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 837761893560287256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972254741) (lf 105012755988492) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956185273) (lf 129752305074196) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525670547) (lf 107213658636328) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558569) (lf 7822194192156302082076) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 13289119814) (lf 1810525) (lf 1810525)) (node (lf 8658034801) (lf 882808885621522468) (lf 8658034801) (lf 8658034801))) (node (node (lf 6936696433977169445004) (lf 981891933633462330) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107741) (lf 954855487496159272) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 1044909887320260616) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 127555697705016) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 8560199086184591867974) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 92364211552272) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053962173196812426) (lf 7822284280641524072506) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200706664) (lf 103363488743436) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887652997285959254020) (lf 10939383832) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133603213631667) (lf 837765192095219736) (lf 133603213631667) (lf 133603213631667)) (node (lf 972894631594852500) (lf 105013292859412) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16980598971) (lf 7748515297854340235284) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 94568939372588) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719529) (lf 864776895597117468) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353243) (lf 909834883244310596) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 1044956066809085988) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 1116999922857476160) (lf 1319063) (lf 1319063)) (node (lf 1135012671898615964) (lf 819749697698054188) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16040911015) (lf 108860778528776) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 118760544075846) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 10939293712) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431499) (lf 954858784151683088) (lf 102815948431499) (lf 102815948431499)) (node (lf 12322920488879339946054) (lf 981890279399964736) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 991317) (lf 7305793435686459179020) (lf 991317) (lf 991317))) (node (node (lf 11745222791) (lf 878296495806578716) (lf 11745222791) (lf 11745222791)) (node (lf 499769) (lf 954868679756480536) (lf 499769) (lf 499769)) (node (lf 972895731106496662) (lf 105015306240036) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224653501) (lf 11408850980) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537361555) (lf 95668451000366) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 7084324435803647606824) (lf 138001394393267) (lf 138001394393267)) (node (lf 2105561) (lf 1062977062656868447) (lf 2105561) (lf 2105561)) (node (lf 3473689) (lf 108863060230186) (lf 3473689) (lf 3473689))) (node (node (lf 12953329821) (lf 116559172206676) (lf 12953329821) (lf 12953329821)) (node (lf 141300197728441) (lf 9150539918246993887276) (lf 141300197728441) (lf 141300197728441)) (node (lf 136355080093864) (lf 8117396129536604045320) (lf 136355080093864) (lf 136355080093864)) (node (lf 3293515) (lf 6936804531906789441586) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13356032135) (lf 95668450738192) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723173) (lf 1117009263874179088) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206032956583854226) (lf 981901274516242516) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 1044916484390027284) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 107212853608476) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 6346436651858344083484) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762043093) (lf 129749620613156) (lf 136903762043093) (lf 136903762043093)) (node (lf 909407) (lf 15838576676) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280084) (lf 954870335600754742) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 7896044225443127574568) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 7748299118475156291592) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 101167015591986) (lf 3227941) (lf 3227941))) (node (node (lf 56628540153895) (lf 1135026965952036954) (lf 56628540153895) (lf 56628540153895)) (node (lf 1613893) (lf 9150422825756193669166) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 8560181037701221892104) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391835) (lf 7969885253729721565240) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 8707908141265799938108) (lf 1204357)) (node (lf 57727112241189) (lf 138546786795536) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973254153) (lf 9298276001523035996206) (lf 5973254153) (lf 5973254153)) (node (lf 7584211047) (lf 801717702841630732) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 89620666875928) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 963862685005709336) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241820693) (lf 12818939916) (lf 6241820693) (lf 6241820693)) (node (lf 1153058410315186360) (lf 7969795161945964691476) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 116558702747794) (lf 981877088682983464) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279136297) (lf 9297933718055750565916) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556701) (lf 15570108479) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105597) (lf 1062952873400696868) (lf 2105597) (lf 2105597))) (node (node (lf 8117414155484147122316) (lf 1116999922454822970) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472891) (lf 9150548923247225389096) (lf 139101174472891) (lf 139101174472891)) (node (lf 129757943210180) (lf 7305658325498614562824) (lf 129757943210180) (lf 129757943210180)) (node (lf 3424567) (lf 118759872987196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 8560262136579375169606) (lf 2483101701)) (node (lf 1044936279962468488) (lf 92366493253648) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663117) (lf 8043735281518988918842) (lf 1663117) (lf 1663117)) (node (lf 7986896979) (lf 115458116829196) (lf 7986896979) (lf 7986896979))) (node (node (lf 95118293049477) (lf 117658683621400) (lf 95118293049477) (lf 95118293049477)) (node (lf 1089971177395601554) (lf 95665028186136) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106587207) (lf 860285395295158292) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250171) (lf 7748524305053594992660) (lf 16846250171) (lf 16846250171))) (node (node (lf 84626873552489231146975240) (lf 963864889196724268) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 105565532897448) (lf 9150449837458353291292) (lf 105565532897448) (lf 105565532897448)) (node (lf 16980353237) (lf 1062957271447494724) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 107763280150566) (lf 3293453) (lf 3293453))) (node (node (lf 1269903) (lf 117658683621454) (lf 1269903) (lf 1269903)) (node (lf 516143) (lf 9297996777246626889772) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 120955406614536) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 118760812511306) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 117658683621443) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695816810658) (lf 1116988373152940048) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 50033618231379) (lf 963886874261880910) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 747678904554389524) (lf 2023543) (lf 2023543))) (node (node (lf 1224988445433233416) (lf 837759151358033948) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 499749) (lf 1135012667535654936) (lf 499749) (lf 499749)) (node (lf 1777753) (lf 107758515421220) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910140) (lf 972870983906312228) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12550627475) (lf 95668451278894) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 9150359772062875484200) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 76974940848136) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 129753781469226) (lf 3391773) (lf 3391773))) (node (node (lf 303139) (lf 1135023667417153620) (lf 303139) (lf 303139)) (node (lf 9445602264933595545760) (lf 981879284283686956) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8255283307) (lf 7305757404690416893960) (lf 8255283307) (lf 8255283307)) (node (lf 3440975) (lf 7969840214434912895026) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1677860873) (lf 107214866432016) (lf 1677860873) (lf 1677860873)) (node (lf 103915460059277) (lf 1135043453861691408) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972369477) (lf 9150566962934502342742) (lf 48933972369477) (lf 48933972369477)) (node (lf 9150697582724241866934) (lf 6567806583544469602324) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 1135014318951071772) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 756690504540028956) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 12819185706) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 891810587452260388) (lf 2105583) (lf 2105583))) (node (node (lf 86322065875085) (lf 100066497790006) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107771) (lf 7822284270745919422504) (lf 8389107771) (lf 8389107771)) (node (lf 1990819) (lf 8707529810309797806088) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 115460666966066) (lf 3162407) (lf 3162407))) (node (node (lf 100617059377319) (lf 138551552344176) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369543813) (lf 7896071250339426730030) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930605) (lf 8560235080896750436360) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244381) (lf 8117513249515194957880) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 8117459212916736180292) (lf 1204359)) (node (lf 57728185999397) (lf 837755296490422288) (lf 57728185999397) (lf 57728185999397)) (node (lf 1477237858288304136) (lf 864791191529979958) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 16040943791) (lf 891789696731217932) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 107213926793240) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 783720896249823256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785941) (lf 882782499154460684) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058409375531192) (lf 7748461254658811691028) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1237015) (lf 1116999921246863400) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 7822203199355556839452) (lf 8120705081) (lf 8120705081)) (node (lf 12839492372788973043740) (lf 882810542271004722) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105537) (lf 990899676335603748) (lf 2105537) (lf 2105537))) (node (node (lf 270351) (lf 107215269249088) (lf 270351) (lf 270351)) (node (lf 106115557073053) (lf 1116985074618597416) (lf 106115557073053) (lf 106115557073053)) (node (lf 7986798663) (lf 7231889363602151653384) (lf 7986798663) (lf 7986798663)) (node (lf 3440955) (lf 108864805060676) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 8560280160873489334360) (lf 4630618117)) (node (lf 32438747504683) (lf 864785690750451728) (lf 32438747504683) (lf 32438747504683)) (node (lf 1941701) (lf 105560633098304) (lf 1941701) (lf 1941701)) (node (lf 16846315731) (lf 129751768203276) (lf 16846315731) (lf 16846315731))) (node (node (lf 774704907278172292) (lf 13087146008) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3825623077) (lf 954863182198259736) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038939215052822) (lf 972882532805312532) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615725) (lf 7969939277134040809492) (lf 8389615725) (lf 8389615725))) (node (node (lf 84628054252200188107210760) (lf 107213927350316) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 954848890426392604) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 945866978798223434) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 127554489745446) (lf 3440913) (lf 3440913))) (node (node (lf 1564815) (lf 10939662414) (lf 1564815) (lf 1564815)) (node (lf 1564847) (lf 9298023798844391161900) (lf 1564847) (lf 1564847)) (node (lf 7584161833) (lf 6936777487219280986120) (lf 7584161833) (lf 7584161833)) (node (lf 3162439) (lf 127557442535506) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 4496490512) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 1135009369000722448) (lf 1417261) (lf 1417261)) (node (lf 120410953392339) (lf 1135023662652096590) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986798647) (lf 828743699055018004) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 107212853329948) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 116555749425176) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901719) (lf 111057050353700) (lf 8120901719) (lf 8120901719)) (node (lf 1153060608667254972) (lf 12616957988) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8043618171440365453450) (lf 1135002774548742190) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 7822203205952626606120) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 8559919828922833928200) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 8117369126630537445418) (lf 3522845) (lf 3522845))) (node (node (lf 1368227) (lf 117660831318102) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 7084369475098456277038) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 7748515291257270468616) (lf 16040960235) (lf 16040960235)) (node (lf 3162451) (lf 8560262125584258891826) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9195012228) (lf 13086867472) (lf 9195012228) (lf 9195012228)) (node (lf 103365704237196) (lf 837755296490422296) (lf 103365704237196) (lf 103365704237196)) (node (lf 51132995624981) (lf 74773166325768) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121032793) (lf 103364025614356) (lf 8121032793) (lf 8121032793))) (node (node (lf 1946329107) (lf 819747502097350696) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 756690506821730332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 1062942977796333610) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 846777889042399268) (lf 2056383) (lf 2056383))) (node (node (lf 88521223348365) (lf 1135014320695902262) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575917) (lf 9150449844055423057960) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 828737101985251336) (lf 7315726437) (lf 7315726437)) (node (lf 3457321) (lf 129754318340146) (lf 3457321) (lf 3457321))) (node (node (lf 127005875314855) (lf 92361661284368) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768159698950) (lf 954858784151945262) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590572) (lf 8707854069482969071624) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3514795) (lf 8117450201319434911804) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 8560235113882099269700) (lf 1335435)) (node (lf 10920940896786378424328) (lf 774711497837576208) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12175256455500754599946) (lf 954863184077553718) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323242088) (lf 93467883945996) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559941) (lf 102265520603160) (lf 15944059559941) (lf 15944059559941)) (node (lf 3959873587) (lf 963864884028997656) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 972854491702034444) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255135803) (lf 7231970434992514236436) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 819749701120606252) (lf 12282159251) (lf 12282159251)) (node (lf 35737953443865) (lf 7084387479601361141788) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353243) (lf 882808887433527356) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 990900775847247908) (lf 3227907) (lf 3227907))) (node (node (lf 188431) (lf 981890282822516800) (lf 188431) (lf 188431)) (node (lf 864795044787617948) (lf 9150368781461153497132) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16577798375) (lf 97865662087176) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 127556503011396) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 1135001672419213328) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1941645) (lf 9150539929242110165056) (lf 1941645) (lf 1941645)) (node (lf 8389550165) (lf 7231970430594467725324) (lf 8389550165) (lf 8389550165))) (node (node (lf 3154255887) (lf 138551552344088) (lf 3154255887) (lf 3154255887)) (node (lf 499763) (lf 864793387331960856) (lf 499763) (lf 499763)) (node (lf 135804250415303) (lf 91265840758820) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389369917) (lf 8560280123490093989908) (lf 8389369917) (lf 8389369917))) (node (node (lf 3959660571) (lf 1135014320024813612) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 1134992876326748188) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1062960569982378058) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 97867943788586) (lf 3326229) (lf 3326229))) (node (node (lf 4362346525) (lf 138551552344142) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 1135001672419491884) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136355080093924) (lf 7231952413996934955016) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539273) (lf 129756868477016) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11208351879) (lf 92369915805712) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898317) (lf 1135012667535654928) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605092909203) (lf 1135043453861691470) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 909808493555646484) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 1135024762163740696) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 118753631862820) (lf 5973385241) (lf 5973385241)) (node (lf 1056863) (lf 14093533220) (lf 1056863) (lf 1056863))) (node (node (lf 51129237020685) (lf 864791194952532022) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 9297978760649094119464) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 6567707497755597504520) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 8707709972986590625834) (lf 3473695) (lf 3473695))) (node (node (lf 88255274378863047984037892) (lf 119857707090010) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 7084387489496965791790) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 7453376393276635529224) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 8117450199120411656248) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11275411588) (lf 119857706909712) (lf 11275411588) (lf 11275411588)) (node (lf 129754989961356) (lf 1116978477548142616) (lf 129754989961356) (lf 129754989961356)) (node (lf 51133264076869) (lf 909801897895477256) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775456473) (lf 115458653700116) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46730922074117) (lf 864783498371137576) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362543159) (lf 6715389547731715719196) (lf 4362543159) (lf 4362543159)) (node (lf 990912328639266970) (lf 12819333180) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1153058960071049406) (lf 945857082320945188) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 103914386137229) (lf 954865386523361338) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311917) (lf 981877083783938088) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693637) (lf 909801896485879816) (lf 7315693637) (lf 7315693637)) (node (lf 3326251) (lf 111063023042616) (lf 3326251) (lf 3326251))) (node (node (lf 6715398561535624495238) (lf 102258473893904) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575395639430) (lf 7896161322331974303790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 6789068428839538032652) (lf 15906726061) (lf 15906726061)) (node (lf 3309923) (lf 8560181066288524214332) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p29571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12da223c541088d112e2a0844a883f0f6c20f442387b6108a20ec3db083911561ee845488df121c23748278766209a1f8c3df07e143c61d890f087a7072c1e950fb83ae43ea879c3b321e543fe1f290fea1bf175486f50bb8c7642ea840c3d72101429e0e490a6a133017484c507f83b641fa854c3ab215141ae2c5906a8daf0ecc36b50618a56418214ac3b705290a6e1db829a849b0764126425183b20942127c1d9049d109e1f18426a0b3076c82c42f5876a0bd217cc3b505f10bee1da82fa88c30f94230435f87660d7a1acc3b306b10d5e1d98356840b075c102420183ae0802103c1d7040d094e0ec8252a0a3023c82842ab83b60aaa157c1db055d11a61f2846888c70f9423141ff83ae07fa179c3b505e50bde1da82f6a0b70ecc82d42b383b60aca156c1db05590ac60ed82b084ab076412a43ff87c20ffa1fec3e107f90fe61f083f887f70f841fd446787ca119a1e6c3b107990f3e1d883cea2070f8488e50e383b2438a2b8c571220543260e390c88323076c0c85087876a421a2fac1d70be91d164148744a25706f405180cb033a0592894c6bb1dc5449e07281128eb71d6c0d1477590521dd23f1c7f70fc51e3e414878ea24b01b46d05123838e0f42890c5ab0b461a3a88fc6ff052206e288ec0670b5a0ffa88dc0c7018a009a88cc5630036080a88bce831f2205747195115a22a11c424484851d4d445688a847d08f23aa288aceb70922406a889c6a50a561b42232c3e508c944460df8367221f04fc0b3510d892211f480f47578f561d5a885c1450d3e113c27a48278d4e0d621f8c04307e10c3e414882686170c3c8858a8906162a12885c32306222d6a187c325061e0c8455a51098b461702880c6ed0de61b32232c63b08c9306660c9100a20f0524054818688cb03bc2325105922e22ec0368888a207158c00d820486b70ecc1ad477f8f3a1dfa60ccc19063e0c245ae4c1996ee0c3460c510195762a4c1838acca1ff039423350fd8026006c03a50fb80b6081287cc5ab0b4e1bfa87bc26b1c1943d61f280e508c943ce353835aa1e31c441e750ef87ca1192876c3e10b420ff2875c1d70b460802874c0bf05110d761d9835ca1cf0ecc353835ca1cb052c0c650e38bca025c1294299876e0a621e5c3b1038e0f2a130ce1f1c4e098471b502f852a408e30c86170ae508fe0e98083047d4056817902308164052817c411080a40ba1e9c71707a5438601b90dca1bf074c043823ea1bb15fc1f447b38fea1eca86dc7b50e7f1e7439f50d99bda11e46ed50d7891e11f46f650d58abe1584359505d8b5a4172869c10302cd434637b86f50de607ec17d81b30535433e38886d2a19b1c5c0e583d0a197184c1d780bf050d204641a8837102143261cd871107a1431e30985ef0c45431638283bea0e315f483850c3a1721c3437f50c18d021a1c37f50bf810e08f278dc5850afa3c6a85eced9041a3cba85dc0ef08d10b8e1d682e28f0720fc3c1474f906e1d3a85cc6a30d4215ca101c1d7040541760eb905ca16f0ec438a832907a542d61d883d2a167067406850b18d4a14ac36950af828213da856c61303c60a2222ec6a908ba1402855c04501c2009a854c69f028a0cfa853c5310a95425e1d986b10dfd064631d80ef055d063e0c781a503211a5e2a990970bed1a4e34b86ed0d2542962a690a3900a1d9a850c6a50d99427e3ee883f0e81427610c9046a1371aec2fb50998ab615541fe5097900620bc3fc5095808601da849c5d10be542462e982630be5423e05b816f02ee06e2846c3490371422e2fb90898f5e20164108804a10f19b409382f68f831f0441787aca10b1f04417876483bf00dc0e9825b0b0e077a841c015001a01da840c583007612441f4507f8c721ac4158507d8cda049c264507b8f8220bc39450798236194409b90778cfa1d243fb882a822b06a40d382990df20be2087c115001e043a03fc08d016d01f603f800b00f941d62df85f98cfe1a1437f45f58b46088c1758063040915362fc854d0be941ce070810a8ee717442fb46d78d5e0d62070c0e101be06e214bc3b7052d1b5636a86eb0dad1c9e39387728f731fd43dc47b78dd2189441e883f101d1dee41787c08e371c6c3db4003905e1dea000c0030002174c11e50718d7a17da3edc0b7003a042a390c7210fb541be3e188210fb141b6392877c906317dc3e3c7c1105e200a3b8c8310ee10a4e1db82928e4b1c943e3506b893a41a23b7c82f0edd41a61ef83f0a0cf039424a81128e73205c39c50658242049401350638246047c01343d187620f42830c6a5029a140282fc0bf01a541760338204a0b70e340e383d087830ea41e0505981c60aba065c0a30195415e82b9059063a0c1455a5059a0ae30641818acca0af0c5c17f83151575415670f82691e9d414e7068ee704c63b1a828c1d705160932827c1a7035a0632826c1a9035e06326f1c403082210346f1504b85ca0cc2823c1cf03bd41060eb8561054e081a774cee9208e4102774c2c71dd1410e1639042a0931bc4375814b06b5411e15d82cb1dd5411676b82c31ed141068208ee9857e0b3c7745043859e3b52820cef705863f1a81fc05f00c606e281ec045022511be237847f1d7100b6016903d005600bc6fc503d805a356c01a8d48805b00b401980391a9540ee13582611c3d40e613082671d8d) (ReplayFast.packedGroup 6 0x6f439d8755216548ce741817f1c651d763ae80d0a46306f407c806f237a04e2917c45709911c8e3918745025d48869108151055548b602781eca4570a4c0d982faa45301bc09b52218322488415652278bc6094a912c0f90376059a911c69b0d8145a68b4816ca3eb47d40b3507f856241fc31d8500a44318e4280521f808201da90ec0b50722439290dc62503c216c41155219828e041c0c4521782e2431290ac29f2151484e14f833ea42301bc8df520f81c60aaa906c1270995482e06080bf17f5482623484a8a40f36cc2028faca3931f2c3ee91c9089548161f283e309fd480e37a8298a3e708dc86591f3068148060cf80d2a3ff196417140cd8e72056c06651cd8c221ccc39d87cb103247328fec04100ee47ee00b810aa28b45140b2518d8e0606f42f780a321351f3e8c687cea3f31d643ea51f780d6034a899d13301a547a619390b50dda1bbc8f447578eae05a28fac7550f3547ce3ca8784907704fc34e883b02d147c63a28722a3df011403f51ed808a02da8f5c243052d479e0f7829505261be48f34725889611242c98725084547a60f7829923cf06cc17c516f871645ba09ec7310f6903de07b813ca3cb10f47c8423180d607842d88230a3c71abc124835ca35f0ecc8d751e18082431401351df81c604428eec5352099476e1e0816923b31d543d351d7818203428ccc53521c945be8b7824107a206940d49198a3ab06a41e851d38a8636ba8cac13f232947460a38149004d46561ba9194a39f046409b51cd8896101c31251cb829a06323dfc73d0f7d47263728486a38f16dc0388621211e03528e2c2ef055d1d7639c875ca3871f9c3e651c18b6e01c489651bf826e46f68c280d2a1cf052c87351bb8bee46e6398880aa36f1c3c35386d2a36b08dc7a151b38cca1bfa8d8c615089146be355835b235b18d437f51ab8c2a0a1a8cdc40d1f151d7e0a5919a8e4b1c943af51a980ba01da8d3c5e304a94696357835ca3470e0438283c0a34344cc068519f817e03428cec2e5052545be12086eb0dde0d740d7916ea33709048ccd16f232f1bd41ae51958d3a0d028c9c5db049d4646382918f87821b0440687a0a31b1f84243518b80de034a8c4c0f30261461e0519182a2db1c2c8b6461785260a6430b8252a30b1d1439b5183817e08dc06890cb0f061cca8c0c3bf228604da8bfd06305f145f6061844a8a0b1ac4282517b81f604ca09ec13d02cd45e61fa8659023a121a8bbc0c10896102c3125175817e45ce1e0915101a145c6309916ca2df090414b516da2aa45ae8a38622a2d31d443a28132a2cf1f943a6475b8e9e1d6a41dc6c10eaf1d5c41d5165828a1a7c1a0516382d2447c068516180b6080a859d0b302d1457e2d18202a2bb45441e0515b829a140a8acc611089113de0a0850d0d3613da851d0a30bed450634e882f0c2608dc40787830f264504143515782aa1ac428147eb81f6059a36ec6f90995189e098874b0fd5188631386dd0c4145560df91538e160f028a8c73b0f4d453e0af8e84a29b0304224514b902a18928a4c61107ea112a8a3c7a9103545163a78742a2871d243d3441587ea10528a0c19d068144fe01f913da18a01e289dc1410d3644e622784b8a26f423c06951358c220fd4069844b22671f2c39951318c2a0a22897cdad090a3692896c0d3211e189288fc7390ea5447603e8d72a2171c843d850f78d3612e23bfc8110d81084e1098ee48ec31dfc3b050e9823604ca86ec49b021d431e0e390b4a18b015c02c81b8a17f00243af50af83461ff284dc0d10c46423e39e881a87a70ec41e950798182034a82fc1831dc540be2c18ed8983311e473c484581de18ec15848438016005c08948418afa1b0241fc3b7223d20f6022908e906f0edc817483589b641e2417c703218d20a62be909a819706f406548238a7a442a410c26721ed20761d790e886170c2c60c4817875243123fbc3d721b91fd62ea90be8fd314f48574115835604521e1c3a907850a1e1d78286847b074c11e442587b610923d5c1c520bd07b60e881ec83d707440f541e983a207a2144c3af051110861ed842085c30eb4170433d87560cf21dfc3a9077d0ef61d483bc87770ea41dd43e987ae0fa2229c3dd08a50fde1ec83f688a30f7422844f78a7a13da224c54108911d663d587588f531eac3d447918f561e423c5c7ab0f151d2e3d5874a8e7b1eac39e41a38fee068a3aac7f70ea91f4e3fb87d28f3b1fdc3f4473b8fee1cea3a4c7f70e911db63ce876c8e631e7439840098fea00223f9c7f50fe51cbe3fa872e902b205c40a47d1902e1f423c3c8170f0d1e0640b87808eef205c3bb47e190521f823dec8290f79203641b88348fcf20dc3f34795906e1e523fdc83f0ff51c7e41f871e8fcb20fc3f247dd907e1f723e5c83f0f951e4e41f87928f1b20fc3c64801901a20723f8c80d0fe11fbe41087ee8f8720843e1472b90421caa3b1c82f0ec513d641784f48faf20bc3eb46e990861ba23ffc8410dd11ff642286e88ff720f4374465b9046196a2a9c7fd0aa51fe63fd85528ec71fe42a947619002154a3afc7ff0aa5068e3b081a28ebb1d7c0d147598ec6068a391c75d03451c7e3ac81a280131c8c004471d8e3e002238cc71d001113d638c8008867f0eac19f434187560d0225cc53d09e912d629f84b4896f14fc25c44878a7e)) (q (ReplayFast.packedGroup 6 0x3e45634dd194f2040459442bd9b0636f415e8dd0a67b113c2858eb8a2ef184406087a70f4a1cec3e9881522ee034a99dc5ef0e06188a99cc0c10c22112a99bc1cb0e2e152a99ac08d04a54cce37786f50d994cc6386868c879f071c1e74cd581b63352997c17f011a09bc8f6532d80b601da830c4f120c24b623dcc7b90ed54cae0718112a65305fc8f65327802e0aba992c4310bcd4c8e0468250a49f016c927532185ca0ab298fc5930d2d4c760c1810ea6370c5498cc133262f450c1df531584be4c4e0b180a6a6231aec326530f8c8e31aa986c39d021d4c2e00e8112a613038c085509d827a029a2bdc57b21394c1e2ed8252a3f31ed40ac8731014d11268fc8448a60b163483453038bb6182206ec4f101b94c0607182b0a5ff098c953813d0fed4bf619288348e7f1f043fb41058e7e041296bc26325ad4bee2b38468a5f3025c2f28426a1b700cc06d83dd08f6436c87052f79002193297ac34307414bce1a1839ea5e3181c36652af807a4aba977c049093a04428d5c0c32355436e86d8104a5d71c2c30881c50e57452c1e1471d8e561c728a5d14b0f494ba60728462a1770f9485d52e780ba0fea955c70f0a6e49ba928c65102361c2419183c30f461d143f0830f026e121c205867ca46b0e041ba8abea31f1c1434d918ea0df41bc96c51db80aa07aa0f4c2d503d1367612d8d9c9abf357c16182c51ab5357e6af82d31ae941862a8845499cb0d0c17282aa99c31a9427e4cd98ac20812668c0850149108604285d10841332e2e98263047d1dc617282048e331dc438c4cc985ca0aba663c66d24a120c604285d110621082660c395246932be01a802f1aa5329e123815306ad18c601e858707d1079e23f8c010c6107960e881e503ce42fa643c1bf23b518c616182d3195d037606e863108a91ff695c87fc985f174c2fb44978f5220b223fcc0108fe331c15f8cca88ff30046638ccd092e336406e8631190e11fc1d983b1194e4a7c1d0839f198206146648c2f19c9332637b86f10bd21b32653ccc720c2332424b8c8719a20b146534cd184ea11fc1d983b1008a05fc1d186b519ca15fc6638cd90c621bdc37886fb0c7a1b3486e83d7036a1bc41da86fb07621324197810b0662009401180170ce21a3432685bb0b7a20046688572892f321c37b83b30de20ec41628ca7008a05fc072839f0746044c13a84970d9911fe23c8cd908d611fc67081850922329c072903c88ff123423f8ca719ba01140bf9066a0c30aec6634cd589e21152393c7270f69300697492eb1802321a668ccab03a2172c2af855307fe166c6684c2f888610cc6708cd5010e1754278845520de108a600d2ab199a0ecc1da83b707620aac90782ad003a329c2b3825519824bbc60083a30742061413a92e719c21aec6724c0199b23334653847b0dee0ecc37883b707621ad4973839f030a418467084a90d9a10cc66a84f1185e300411b8bc2a5cf095c13a8ce50ba6202697388090bed4bbe65382d119954bb63b781eaa5d74ba42c18ccca5d34b841698caca5cf1ecc84052afa55e411a972c5890b7d4b8e00e82aaa5c30ecc1da920ea5bf017490f52dd807e01da957d2af0ed532c61698cb0a5b709a482352d78ba620a2655ccab25864b5a96cc08509e2108a96bd2d719f1341e2018d06a5af0b0c66152d580b6487a969c77d0e5e4a9a968c4a520d14b3e2c592cd8b4616fa965c3b3076e4b2613f82770bb60952963c5d50ec2437a962c00b002e044268bc2c31a2d4b0e1d983b5076e4b0615682ab0ac2005c10352bf8106029295ec55f040d4aee2f2809704a94ae62a080c303454ade2d68067040d4ab604292aca56b01741ff52b3810e175421152b1810a029a957c7b307d14ab63b5872f014d4aae1d983b5255303bc31d82b2a0d70124835529f87660edc94f4cbd87660edc8c94cab995632f2953c083014d33a600e8110995732ac1618ce8a54b1cac3b352a38b1641a2950c6cb07454a7e046824ca53b12ec87a529b89764a662d083fea52f18c406e8452a52b03940884cab87660ed490782d319554a4e35a815907454a460249068a51f162c1f8528d876a0ec4197528b87561a743fd52898e1645ce0e2917288bf15841fe845ea50f07640eb829488bf117c26651ad8c7246b2942c69d0d8147ae013911b23d54a0e14b8299048a07cc2b952818c2618928d8c0c3236149fe0aa86b10a0149f63868690a4f71c4c34852798a6249de389926ea2a345441e15275827e1a7419f52738a661c3c30383930da549c633582faa4df07242a5526d8e2649ae296854aa4d30e5c1e8525f865a497a933c2990c2e1bbc82d52658f1e1e5a931cfab080a3e7a930c2151dc9497e38a90b490770dd441d525d9b423e1c10c8ed4a4b720543a950ab811a076485552599c6a09a477252579c4a09a476a52558b662e6a929cee11f7e09a47185251824e1332074c0ed01d206e2927c04300f549360c690e50292094a925c1c1213549260e1837b0e0a0c541df52478766052c0dc51cf82960d728e2c06f239d410682091c4a48b096c66152439dae389c12d8f42a3ff04748ff5241846e459291fd20f1dd148ee1a0923b078148f61a0923b8f2a1e8291cc5db04a1439e1ca90e6a46f0e7430380b504fd48d629b81c921c947ce0a0850b21a5172634f91f28b8f171c2aa85c8a167) (ReplayFast.packedGroup 6 0x21ac1888858a8af141c254522b83b2075c0ed922aa8ab0de48f9545386062e8aa28c59d0b85513e0df8379077d51362b085670c3544ee07c8379037644ec1df481781f6070c1c0850f102e44ee3d187a70e8a1d5489d4b01a69a1332101c37906c62c02091c2f705ea048c101544b82364f9aa24c6f50df20a9ca21d44305f5511e0d283d0a88b13a49065443835a0d7aa20c5b30cf950fe022810aa87b175c30453c983ae076c17a513ba79204ca3ffc53f22761a6c3f387fea3eb49d41ba813f23e93a6674c85431d3550ee2ce85bea827136c0e09412a8732c2c1c08bd2a86b14cc3684eb1824e50d46634d699d523ac42028d68a6330c5498c5437870e2c0a777c1cb24bd1f763ee8eeea633070c98c54358c760beaa19c1ef28630cac114531981f20de498c542f83de08b2a16c4c9098a04941fe542b87ca0f8426251e983b60f9431d8572822b0c9c8f481ef022924e649c893b0ae550a628e84fca84f0b1477853939e42101478c47dd8ca21f74412867ca70316cc9c95027a7022a740818a72a023377c8138411202150960a68466a84703240dc54218c8e19145c553fb89964fec262541f811e0942a0ec10115e11f3e08e87cea837046c8c047cf87ea19643e754198f1e0b8a9c1c3172705505e9b8822ca82b046c098515b829a14a4281452b8a56456aa09c06f213d1c7638e80a6a823007400b80c8a81f049c17d540d9d223a342058d5ea817047425a540981f2040459b538181f24e02779c1ef04553a467798e90a6f316cc9bc54078c8a28caa02c0f902653bce16282d31de5500e07c8a7ea803069428047cf8f9e112a9ffc43b0a95427e08d8eef213e04da9fec52f09554fee09084669d7b3aa475884031d794d2600e814926913bbe271811b1ddd4fe60d682faa7ef04649ad41518a0613f40a890eea28b046407c9144a7eb450c4584eef87ea19442434e919d22399a746ce8d1ddd45160dd914502654fce11681ef066208ca9f8c51f0a054fbe297854aa02b067c2254dd9a02a3762788c41108163c4230bc61703714fb60708128a7d71bf437c82fb069e06e29f4c653062219f29f3d1f102654c5e0e180f906f24c5c09a53e581d606e29f1c4d917994f4e9e9822c8d6f1adc3fd53e18b360fda9efc12705f14f762748694a7b7126c98e53d980864cb2976d2ed0ec94f5e9af93d5802e01da405c3f526710006401880b00061db40009046a3b7166c8ed53d383de0cc29e8c0eb27594f3e0df8381102d4f363f387a0a79703a423352bf885210d428152a5806a4afc9529046a4471a2c2c7475782821d5c911508581f204ba0cac68b0b8d05b6842842282d705ac0c9816c8273139485341358272065409a53c98336059a9cec651023601bc2d9939ca78f49b408753c589ca4cda9e1c3fd018e0a4a9e0c06726994efe1928acaa77b018c10253bb89ae137456a518183864602777ce5d058a3bba9dcc43d0a954ede42282faa76b149c36653b382aa0d7a9d8c06704054e8603193a0a0ef194c83b91c4a713192c5c3449783860efc24b867ca61f1bd437793889bc719149874dd99be6378c6ec4617835e185c14953af82aa05341d253ad868a0ac29d5c06f21b14e4637a86ef27214ea69a38eaca74f19145e953a58ca6046485753a3862a2d1a77dcef91df635da3edc0450fb54e8617582049e2b3c549d08d7b080235f29d0c409081e3c429cfc46b021d3c566c18f15080a3c729cec3f5082a121c3ee87ba9df7101477d5399978e0c8c5d84b49a7322d229bcc70726f1185e1a480930c2d4e6e1a48252a7330fd45a553978a5a4cda9cac38f05614e4e2dc8b4ca72314cc366538f82fe043a9c6cbc90c8a2f1a3edc17f0fb54e2e00e80b6a71314e43665169837645a29c3c0e908d14e160f782f8a7070c7454d538182022c1a9bfc05d21d94df63228bd0a6f70c9454d53798ca6187c33e830f10254dde5ba8b9706462a425d7d37706f60d8c5d7537797560dbc5db5375976a0c54551536fa6de2d329b9c64b0c8e2f529b8c05d07f94dbe2d98b4ea64f0b949938770a6db0054128526d89d649b2963c3db258d47ae94391eaa507408c941531581064c52988c57d2621494626b9250a083018c820536ba4b23f128e2c1c1238945c63859170a2830dcc8a05175838a45d29a8c59d26a14d060759340a5b700d496d4cd588ee33529b4c03707d11dce2bf8772a5730ebc95c475f87221d7a9b3c1c5233d44ee285913aa15b0ebc856423d84c608f2930c12324c115ee017857a995f00f4657527586ea49d294ec495253949ce3539272a34706fc8d150e187ae43823fac1d30fe949e62759278a6cb4d949b3899106ce23b29b3c3690702233a9b2c97913520dd4469536387420e9c0a5835e847b020c2e9823ca6c3185c126535f80820442906c66d24194d762ce859f0dfd49a60e39268a6b7194c17153598ac6156c2df535780ca0fea9aac1ad034e062222fc0170242117a9a9c5dd084d4d462eb85890ae54d3e113807ca69b16941fe534b80c206e2930c1f505f1086e10d9260a69304440c453478916124475f53458b2a07aa746c2c305a63a32748c2c305a63a429a1ccab041a31e29a0c1b1267f46b415848b1838604ca457c8af116215ca28bc1bf038a070c4fa40dd89e2037428b8b398fde1f6253fca7f02022ce26e8cdd10206))) (q (q (ReplayFast.packedGroup 6 0x45460e29150a25b0714060870b0c2244b29dbc66309d2049c9db84c8aa9f1984273868ca0f7334483d8420aa9b07140369151a2a2034a914c1c12451450e8a194caaa971c3436646e58dca1892707cdf9058a383aaa4c1890136079aaa3c66109954c5e18a9316aa8b011c95155438aaa1564a1693fb08ce005c1fe54d9a9b236b47de84111f355366a6c8413081a3692aa0c3f9290a54fe2d486feaa7b4d742df553ba59a171aa9cc5a3045154c638b9268a8435084a98553789ae1f82a9ad103290a0a62a99d287004e446c02d8298a21b44349d455319712192c5cd552f838a53c2a96c3e307be1112a95c55520d154a60e283c0aa4f071438591770781534e38394d2aa4b113c1fa90289e4f182422247e18c221c1c2d98625102620643f095249e3f3c7c2018f26aa4b1f4c24352cda59a08a2a70c5a10b7d3cde3d785189c27384ca708f36a2bb457406a55238ac251baa80d5011f3a124474155218aaa157c304551f80ba01e2688cf9d082236ba683cb890b662e1a681cd031a0e3442a8ec6070da9546e2ec8608aa3314e436a53c58a5e4f1291dc0b5031d09f604d827c850f0d9411b870b0c2654641438197033a48eaa8cc7850f061e543cf83410326454a8b5d1ab23621f4c3c443bd8e1645ac1de55178b42170aa8ac5890abe176486085c0aa27088c0ca551182be058c73b514fa29e38d2a87caed16f20dd45b0550d9f823ea42018f9ca95316dc310504181ce41029fbc1c129514fc635293f0a7bf0c449fb4eb18cda3ac28bec61522f9117e332845ea5b7160496d452b8d4a14aa9d8c66d27bd41562d693b0889315042244e3d9c7a38ec2018e38a0a73e1c7bd84031ef9391633d94c89ae335c4722503ba0a653d482a825b1c6d38862ce858b0b85384e2428f369ae340ec6b88e1304ba38826b8c2691ae101ee008801900f5542e2ce861a8eef1ddc3a35509826e541e8a183baaa0b16949b85503835a1402a71c5110f5f1fbc3d751818e16460260cd4e318315406247848b1cf153fe0df91468ec317543b087f4a28f451ca654f5d8ba2174c7ae54fd9c6253ee6a7840f1c5153e654e84d9178153de5a38a8306462d3aa7ad05304ba41526b8c26304d63b226a6cd4d04c609a46b854f38b4a186aa78d14722a553be7c38f7b082236826abc48b07d135566aa84031aad53b62dc85b718d153ae2dc85b715c149460e19250a28f451c73f4eb9891212042388eb8975b2ec45838367175953a67068e5302be3b8a85fc055217d3996791847d1cc93a5e74a84791d2d362e10a8d8aa05f161481754e7892211f47ed54e5a9ca358c23c8d66a9cb124423e8dd6a9c312447404f379f36122473c4213842636c4a708d7284273cdc1098ec09e6f08641068f36842f36c410b8d72a9c711f42488f98a9c308641078d8aa9bf35cc12e8d94a9bb36b4799820d1dc1536e7d38f9b080a36b2931c59d0b12170a6cecd9d1b62369c2018da49b3b498c20584111f2d35366a6825d1a9536266ac8d9d1b1153362e88f48a93b09a485151bb8c765272052c5d304c6020c8dd80a4a40f3dec7be84051b413eae9038fa09ebf53347af8fab08023e7a7afc407081a3e5a7a7cf4f1ebd53666d8840f1f3d40e67a2825d1db13d1e76d825d1e8d3d3e81c8f4f04b23b9a8a5c25f20763d3a7afcf431f2a097476b4f0f8e16452c8aa4e459c8a3d7c12d8f0ea9af03a423154d5846e46aaa69c5b30c49534637c85a5285a5212a67ceb908f23aaaa66cfa71f7a100c7cd54cb8e160f0a73fc70b0c45306660c8e7ea9933e0c33c8fbc9c97101472554c7a28e454a952c25b25495316120839304f1530e34d81410a1a12e2619c0e50c792d065a0836907022c8a5a0cb4106ce30caa60c39d216152fe00b8156a97b148c36654bb873209faa5cc4e3238952b627194aca96f076413b54b5908a331a0f6c05503d946660e49198a9670c9c1e947eb8a1e1faaa58c36d06de2cc2a57c23305d608b2a56c06f026952ae29786d0a953070c0dd8a18a94f191455954a585fa0f4a8fac0f923e9528e1cc90cca19f0e6486746038c0615ca867c607219d5286071943ea93f038c05a943ea93b03bc233549ba8de13329f0c05527c1526629684a8a92f19145fa549581ca12829f5d3eb0661524e0c6849b030d47d614f91f49c0f398c01a8e06a75b1bf437c82fb03724eb4a48c6fd27cb039c9f2548f8e160efaa46c2f704420beaa45d4770c36169c11554038aca15ac30d53bb8e120efa53fd40314fd125e384849688b7116c2644c6385863f4a56ecadd09b2138c26f8c6295bb4eec56c84d115b952262ef8254a90f162ca1d54858b4a0fe2034c019002a002c0fa906300d1500ea01810315b1520e3228adaa90340b481b840b1be12c961b1837906f62c92a3fc27b04fe0e4412a547d821612a2a3dc1d904f551e62c4943aa8ef1bf437a86ef26ba50ec2ab861a963b0de41bd8b1ca8d71bf437a86ef28d551d62d98df520621014812408b811602240dc46178dfa0a341478616a8bf1bf4a2f941f211951ce005800d019151c60758345055551be03083fca02b003c15544878ca20fd480a8486a8db024c0dc546ba1f2081aa34c4a101ca042aa33c1d903b6267c9d98978a8cb0c8c2708816a8c719146065461822e0beaa2fc5df049d51765068645141d516e8648890a8b3) (ReplayFast.packedGroup 6 0x57740a689c50a7a026c3ae55dd818226b2891c3e107ca046408d95daa093412489155db92ce331c4e14ef1859e3bc2aecc025002604440c755d7804a004c08881c903155756194866305ee069c85b55d38cc60bd48908122a2ab13948aa46378c6e1182192c32506422b3aae8c2cf05a20afc72a55cf8a7212a2ae6d34d0531572eab38466ab934aec22252b585f216a433692b4ab8f178c1a5825496b70c541818b5aab8b175c2ec86feab87022ca114e8f9cc60b0c74755c18c0a17fc2b955bd96ee2dac1b48b9a94fb50240818a7ca907198c93e4ab995720c0ca4155b782424c4a22dc66108b555ee1cb83caa96b1c54adb4abf959e0dbc55f548385fe2b2a60bc38718552ae655c8315182d51062408eaaa81f16a433083fea627198426452a18bb64a828e3c567238d4b4e13f808d04f12b1e0688ac6a5434c1c127808f0531452e422908684c30d848a582609043208477382651c6d287e9508a1f00e627e2950c07100de2a0a932c66d281d48f69698ccaa38f091441b515d86de0a7c90a926523fd4556297870f0a95345e68b9102a26715842ac85bea1670814875805f052d3a2616182cf05a63a2284dc4911fed423e0e2837d0146457268dc65109ae510266ec13f06ea05a23abc50d0ead32dea5a9086990f2c94a588b1e95ab02149894ac189164da2455c18325411e0666e83b3076a0b4c1618cb7241e346a1e8c39907a11dd621e827e8b8b15842ac85c48dcb11ac08795008cb7002432d46e1824e19b484386d385f607bc19a465781c204420cbc22528f20a6206ac0412af5033e067819701a90c3e38387a30f4a0c3c40a86558dca19f2324c70502821434643441581824a221e6c6a70e1e33041ca843f0da509b60e2823b818244cc99c421d86ce455409f923c83cb07746b940d195ae02860688ad90e2a028453d8a05037a22ac11d8a9d039609b4560813f24be2a3486683d3216e0d841cc82fd156e2b6c14f87030d3a49d43cb879b0f261dd43c78755106647fc56a866109d2152c28390b302ce03dc9428841013a027c2f582d30c821a340f285b104390b86370833e84db08ec0a18a9c847728140508a7b0146034456c81bd04762b6c2f781cb24be471c546423b940a028453d80a301a22b640de81cb24be2a34299933715a2133c27485b700e22b5406a87bf08290346502823b153a2b5c0508a7b014606f456880c10c22034484794d2847743341cc948284730e641e64193a72648320a1c38b219902868648adb2b7a2b640e3871524d22a7485a82fd216e2adc82d8ac122460d8414f869d04da08e411d8ad10f020cfc0ce819b0326050c5028ad70a820a7c45587030bde1844aa8909b1026206440780a10f1e1f4c94582e12672195432b8649217d1e068648adb2b7a2b6438a9269153a2b443cc881515ae184499d426da1922b6cade8ad9038e497c546871524d22a7485b8ab720b62b048918361053e1a740ee833d0f321e0413685ef15ad56fe29a9336ab7b4324a4143cf8e2a0f3a9e5d567279556ee126946d811e51b2adcc20b041a36826c5cd8b1e5556de19486958cc61a528c3c1bd230d3a5ea738e96ab6b18443e755b38b7616f42b953eda7da06e2ad8c5650aba16fa9dfc321277d56be570831f189117062b2855d0b8156b62af85570b7d345e83e905c8e33198c17b41eb8e3207aa666c01d001a042a658cccd19620ecc1da920f1a2d54461388cbc8bfb17f436744f5aa2237ec0b08e268107074c04184f4a17f074485f524f844a493aad5c9fd053e27fa22ac62b08a94bb69769046ab532a4407c8af69047142441151f380de04c28b3c50b23e6459c41153ef89d64fbaad3c1a7216912d636d86d9089e12d425c87df8fce1f7aad2c3b70c321bfaad1c5a107f1568611285c6879f0ca41e7559f82aa1ac41ad559d8b424ad283bc31120ed1ab68ec83be8a0b055428245278a4e13f2354c6a90d5a15ca98bc06f262d566eab38460a617003498555998b3e19942b95597808646a2acac049093241a2ac9c48b1a8556460af87c52b1f1fc42894047808e41a2212c5410a7a021c2ea8424aafb5604abe9586ab1b1984346507184ce41c2ac5c64b106152860bf94a0aaff150429e957eab1306048f655878a7a5612228c53d0a7e18ac2284b398a7a14fc31584752b0e2ce422855878a7a1aec23a8510ab0714f429f84790c56560c3fb55858d761442ac1d10b08a156062a0853d0ba21072abfc085083d55f63bd87ecaaf703940135579834e131a1e6c7110799108e2e884228ec3074c3b05571876a198c37f507789c641da97ec1c100da4bf29f4c4e327d14e4e033957a9ec719843474f61a07e081a745d57105a60b0c7454d979ec23d8c2058d969e2355e47889392aaf716b41fe55799b0e35ec2018d7caaef3a442038e8caaeb19a4265557388123a32913c34b244d55c672d82c51dd9558eab18294aadf46b4156556d8802369a6ddcdbd1b7610046dc556baad6273c32389f2aad7192c32289caaad301b46af55678c6e18cc37f55658cca1bfc31b84cc9e2711d47894f2388f23c8aab1c0c504a555862d18204aabf088403e555d84464422aadc1bd0712028c0b455598d4e0d7aaabc1070212446a898c0c32261555630a81e31039554e32f865d0ae5180e1e1819f0f461d1491445fd8bfa180aaa8c6110c45)) (q (ReplayFast.packedGroup 6 0x1c8a0f2c55b004215a40f288c311e6245c47c83cf030a0e3430487611225079618c81e50ada0094463892112760ca41e78d7703060e346b082b1058236d23b0c2530bde362215ed16f057a54c446842bd8ada00948b782b10ec2575408a90fd057a23ac4f99105072e0dbc6db82c31af10af62b6802522de0ac436587610026045487e83e107ca331c32288ef1252277448d81c7072e06040b9811109b601b4a4982bc8ec354c446642b390e601e436585070ada009400983e107ca05640de87e1102245bc48882b30562042c494890d12c625742a080c106de03e41d5813f02ce1d3438f8117023619144b4876112e524362b68025056206f41f083e5198e0454aea90fd126e01b4882890711fa243418e84db0a8203041d5813f01f2512a49bc01302b20094085856d0562357a494c977022a43f4ab4891a85672444408916f0d9600942b682d50566056449489a3132524a60de8507125225f42a080c1070e1d6c0a0851d130d1d6e08c83ad0eb64892494c1bd0a0e47d2488c6cb122203044544911902245bc3658911113a22fc2b68025056257544844911925245bc488813f114124a62a088a8922345bc1d681bd117e228448881a30f360a7c93a49118ada156c2b4856307c20f9408b811d115e133433089098c8a22ea471c6f90529204640888e3127e15b42ad85690ac63bbc322893891c71b2c40888f31252030449f81bd126e184438191c090d722cc28288a090231b2c05181590042004c05b801b07be150c03b94fc8fc314cc03c478d90224cea365c7e10d9614d442e46cb90ca433401085690026056405b878d111a0e3c365885984a640ea3f0d0cd073222343c6c52d0c9621e2391c5ef2509056e4358cc710f901e6439807910ee22140ad888926b21ae443c933709ca133c3f0887c8d7322142d988770c2215041f083e509ba21841fa887d198e21ac32983ad0b661c1c00d83df00260f841f183e528b2216403b937927d20464a3a88250f1a1fec9ad86990d720a7427e888d0e46220434f886e90c30f7c1f083e520624064239902a82b7221443b855b0ac60f840e5933709d2497c43e90fd10b221842e183f500e616dc6f3407990e601e4864815b07be0f9425490cd0ab615a41ef83e3072e238a473c3df07ca1282471c17f1e4d15c60e3839b21e10f564f78993137e279c4f988bf12ee184438383ab028a1504060869f03824e920adc8e305fa43241ea815b2bc20094010856907be004c1f083e52ad61c54194905b022215c41299267052a06cc37c84cd2a0226044e28967139e45744e148e3a192071c85a87152ad50f560e390c924be55aa0adc0b5072e576203cc07910e5028601283df00260f94251407982b6008400980b711c602840de916f04ae026c140856d004a006c2ad856907aa0f7c2b183e1219a4cdc137839900f2170c87981570d66269c48388fd1226246c488863f121102868b782570136009408a90cd07a63bbc99b8361073250fc17e84cf11ce04fc05088bf228a25da050c13f07be0f9425481bd05020f54050914512c625c431f896681430f7c1f284a9116e22ec32180a091cf263c322899291c70084009815b016e239c8668eef073223ac32288ee82b7056c47188e791ce230c00d855b0ac6004c1e98ce100f2170c2b8821291c7238ca96815b0036156c2b180132386246c97e891300f2170c99b83df07c2433413890f30c962444484c9090a1a13aca3a8916a5fb156c2b48608a387238ca96815b0ada00942ad80210ad218248b790cd04e243cc3598157134f006c2ad856300260f4c0e5871700f2170c10982052742269a879c3e307ca481427e81af0dea0a5a670c3e107ca331c46f8329112223ac499c7070b6a4bf2471c15b2a5a181c4cb856d004a43349ca88e319c224cc87991599ee60b0c77150f3804a0f7c00983e50a1651f44964ce18146337671182c31c19238e1f183e5118e230c47181dd1dc63b742788ede934f0bb441f499787c60f94670415b822a0f7c1f1899702b645bc22280250ada0acc0ad8607132625dc4d1c29f11de009400988bf0216267607c8e7282b715b4012855b004215a4009952d0c120abc085872304a626740ad88d1119a0a7c79f8e2304b63b4a4cec013004a042c0ad88c68e471c441c7944721e5056e0de856d004a0abc1ef83e1133a028c4908929112e0eb42a080c10606046407c8e831cf239ec0ad84050e4526767118e0d058237ea4cbc3df0d6a009400983e51dde042c254956a914b579446d47e9a2b2470c3f4483b8cc250aa3b0c4e9098d128e08584a28c7f1a741d587030c2203042a0850f19ba20ec3a685ed0f261f2c3fd863f232a456499c85970ec121ce439899700de22924cbc8731346265c30880c12be2034c399873b0f9620648a494d3133a269cafac66109d250aaaf9c375250957c60e088a4abdf13c46f7452787c60f943528526abdb14a4af055eb835a069c0c5502987be0f947598ebfa03a11f47554eb387c20f9475f8403205211ec7594ebfa06a11ec75f55e9a06611e481055e7816a1112af2c89100360f7c009885d00ee01bc6f695e31bb611ec6b555e388ee11cc6b14ded87be0f946b38ded091a375aaf0c14d2409575e1ef83e1204a376c4ccc40b202d1d76aec95d710f243344cc875d2bbf448c456475d827607140a589810756) (ReplayFast.packedGroup 6 0x4c086902889e711244f982b326b2272c00d83df07ca142445d8ce12052487c9d58888889326ec299852726b227ac461801b00260f841f2844900ee25cc6638912889322ec00d83df00260f84444807700de11246ed8de5080637d2224c8890382030408c83ad0a4e278c29e82b31396028428588eb079a263c0a284490e3e13c43a091891bd90ace27982b31375148e03787a70e761eaa159c4f3111222ec159852313c6006c00983e107c61c3c297882513b201dc03783f5130e377a279c5690ac613cc159855b0ada1c3c2978825115e275c2d988db05661c3c297882526b2148c1f1887d12c601bc6f5482587c20f9427295790a95149603b88cc8a47148c4cb44f389e60acc29284ad132e006c009807726b2244c45445258a720aca279c52510e6070c384811b063a0acc05083df07ca14bc2794525856643241598013004a042c1ef83e52b9d0f460e583d0857b06ec0e0885c8567028415e89f3056623cc49f883b0a5a22fc27289dd077201e401283df00260f94254810b038e27bc383852513ce0c7448d88251a35246e4ac89ef0c261c1c29e8797075e1fec34f921d13251e5e1f083e50ca21e5a41dc2bd13e622fc18e87e101420f7c1f288730e1225f40e188ef0a6213ce25480f311621d143d183c285670af44f988bf063a1f8405083df07ca0acc439870912fa070c1bb88ef263603cc41d42b384ae0af44f988bf063a15b4012801b004215a41ef856307ca0ee403c82511af2246c19382af040e269c25485071e4e0acc7278e51058639ba159c257004215a41dc807904a225643f080a107c60f9411b89930a0a279c29e8e5f11de0acc07c916904b613ca4d3c257004215a41dc807904a225640098025021614944f38ecd134e08dc4c98e5f871a23f24d3c3e307ca269c7558ecb09e2397a766c0a1093623ca765c2c31ea93aae1618f529cbf0b0c7ab49a781420f8c1f28ecf1d9a3b2c24d8e5e923735e412b80210ad20ee403c8251057a27cc45f831d12360ccc0ee89a71d8d397e2788ed0934f095c0108569077201e41288959002622fc01282371326397c085838d134d397e1f283e3077201e44ac8237132614144f383e1198e277429f891b03ba44643f083df09523c9c2798e4f81f23aaa279c3af01420f8c1f28e5f1c9e3984279828327cd3c9e0dd8eab8a6223ba6bcc2bd13e622fc18e8257004215a41dc807904a2156c3048f411daa09747c44ce18142150c479497d814200941ef801307ca056489d810b28ad22762b6855b0ad2158c1f083e50ca2194c4578cc711390af615e89b10c8a149429d84e512fa26ea4d8c0a111e5269e8e786eb20b5149629295e093470784898497d8036004c03b935912270f7c1f083e51226258c1fa897d130e269c0378885134622224d3c3df07c20f9445d88b7134716cca3a84f12055261e1f083e51bca13c46f0497d814222044f088b3273a278a4b1c56d0ab615a41ef856307c20f9445789d910fa275c4e9806f0b6657bca3a49138ada156c2b4856307c6244c1fa88af13b221f44eb806f0b6637aa489c3df07c20f8c808491186464f3a435c3e307ca21aa473c375221d237e1f083e512c6331c4d8415b87c20f940ad483b8a7612a23fec40b0822404a3f0c3e107ca046c08c87e08f2f194c3f044d38c2a1ff2050c4cf07c20f9405084c7034e20eca1586ed0a95128e389854a88df50643cb446d8c2253c2050c83b099e15b42ad85690ac60284457846d24ee239c4ec84e1138511b641d84cf004a0f7c00983e50946028446f85690ac6156c2b688af107600941ef801307ca270c08680fb08de3aac2368ea6814320ec26784d301422442269c83b099e25f44738913115a134c45d491389aa244a4bec83b099e49da4b4c70522a124ee13f827b0716095249bc70b0c4920ee41d852d1223136426888ac907724dc41d852d127622b241dc4cf107614b449d891092bb030443c493b89be133c41d84dd117524de29689c30ada156c2b4856309be22ba494c381244a476492449218cc61a420b3c1bf0282059a48bc3d310e5244e26d89ca9223138c4e5490d8cc60bd2484c76f03d9241e03c894a91fb052c1ab48f99ff6100c80448f3919a236e00d801300ed23462c392ae919b0f7c1f094da918f161c82348c38c2226ea408c6f30dd61a420f6c59b03d91f864bb8cc713b91e3604d87618bd253d215ec013004a042c1ef83e529310ace1c38383127d06167458e8d08063a4203cc87300f20acc0c2853505791b2e1c690488797174485f42bd8d9615b416a8025055e0af44618013004a224487e810b2ad10af61e9832d11d6191c29688da83cb070403680d2830b0acc439807903ca0af444883cb03091c8e304903a8ae30bb410243cb913a0ca448488be830b156c2b4957b0c1200842b483cb030a0e34129903b112d0af6a2d81e58d9607943b0872321fa1e342b88329057915c600980250ae2042c461806d063235841698d768f1b4324475476183ca4324297864711b50af686488cc83cb1b2c0f28645063a07041f083e5137e25dc0608cc7022a277448d811b09b601b48df41e5857a1b2c39190fd03ca24fc4bb891b13e607740368319065235da391c115119a25cc1e7c1c724bd079615e86cb0a0e43f40f2806d220a241c46188f311f20f3c1c2838d122623f438186110f1a)))) (q (q (q (ReplayFast.packedGroup 6 0x247414f806d072e36da43ec87712ae19144a982e311921ff44a181db0aba15ac0eb890d1dd225041cb829f123a253c30485ef1f960b2c77a487991ea07743fe894303b60ca44a0829f1da521de1718873a1922322171c89902b2008c00880f90216394c0ed82c31ce50b8617082e290cb0a7c4ce483d8c8a254a3fec1db03b2397c3fe8827107a255a430c0f9113120f6464838703b6008c0088899021603e47448e588ffb076c0ec8e5f11920af44a68141004600441b0838f12ae143444c810b244a19143a689530fca43dc22687fd104b14b427584a48ffb255c3f0c64b12910af60aa82bc8a63072429881888f2f052c1d0818e8ebb0fd48e4472b8022006403b456d865a01f22b4c2a506bd158e2d1822521f5156e25d91028a4f1844066450589ce551a27ad21f2106016402b883c889f123423d8fee87cb1be4377868c87c7197c2d743e1890a11c480e43df89ea445a15ec1db03b21ac41af42b3837e06f443841338a2e0eea066c70b0e5502866c68f3d080a3cea03cc0791b9a102c7fc4079880a100c6e94025a2ee532a010c06f22a1006e0e191431161004e03c95f505660284012801b002626c4275811100ee150c0108133089e21e4891806f245257740e091bc8043156c00980cd04ae15b401280210ad20f8c1f2850509fa4814af089970562094ca8d93af016e57446b840cd8036004c03b8013014223cc03c84eb004a04442a183df019a24b444b8101057a0f840378864819b01e427585432bea0334af68013004a044444282b3014204cc22791230eba21e41b0839700de4604439444f87be040415e83e100de21f4227888087c3578c6b542bd87be0f841f288251bd904ce03c856d0ab615a41ef856307c20f9445688af1166113c3cb8ded0d161ff488640cd802601e427580250222150cafa856d0ab615a42b183e510c2033445688af02064cf445985270c9622fa066c0792bea0acc05082bd01f221dc3f089c3224621e429f813300de57743a38d6b019a4f9a43bc0f900f257d44468527116e274c43b887c916f0f841f2933d110201bc4da83f51ac922361ef83e529ca192c4464885916e006c0098077110a01bc4d88079004a0f7c2758543022227246f695e3020235aa446c06f111922ee3458d9c915309bc91348a59fb23f842058dbe914337042018dc8913b10142088fea912336847c3840b1ef91e5e15983df07c20f947f28fdb080a370a159c01b002601dc44880a111e60acc03c84eb0a8622b423a879691230f7c1f083e51b563e942028f989113147435945258c261492437d5b91b1521ae6a68d8890771bd436846b988223d92159c315056514960f082888a1301dc6ce44498e7601bc3d543cd8cc60be2159c2fd122d04360e590b480f3142403c82b3004a006c00983cd115a228443588230a66043444893590a1601dc75995d6879b142429985250036004c03b83cd07c20f9466385090a4e1124159802526b21ae441d8823021a218407d886f13c2221443bc50b00de35aa437c3df07c216cca3a84731d5920ee03c8449131621dc43743cd8a1201e422482b30036004c299935900ee20ec1e68981131621bc450887780de22ea41dc5250036004c284807726b214cc1f083e5198e01e422482b3004a0f7c0868861107622b443588b70a1651d2430c02500260434452483b8d720f7c1f083e51bda03ec412ceaf080a3a9a411c6a70e1e0e5429b86d08a13142422483e107ca149466388bf13de25dc24b888c8a13142415989ad08920acc4e7870107ca0f8c03c89810a0a271434d82b30fc20f941f18079130214144e2853d104a112444489c88fc30ea41d789068fbf1eb4840479787be0f947da84791f390f5637986d080f30acc1f083e50a4a331c03c86b9115901e6224864300f1056e41d87df104501e61f083e500f2331c292407982b601e447795ed066e0f5444640798892056c03c87e10f2e1c1c4f747e187c60f9434c869f2852279a3cbc15b00f226fc0ad807913de056c03c888d0a8211240ad80790f2e0eac308813f037a030485787e1117d01e61598509115a142441284490e021a7409f83ab056606ec8918079129626b442ec54109a501e615991230376112403c89ad122215043d3895d03451426321844882b7149c1d584490566218429e869f028a21dc0ad8509104a21e44e481bd01821c1c30895df215d1426430815b0a66142c9ac8159056614220adc15b0a4b0acc050801b002613b4292415b8756218434f887726b214cc0a2853d0892006c00983e107ca12b46638077113a1ae40ad88c31152217235cc449056621e44e48967092f1c1c2d9907682b7006c0098077075602844618865110a1ae40ad94590b6621cc3298365092d230e06081c100de22ec4b88119062247c4a5c48bb87be0f841f285b328ea37742398dee91530f7c1f186072bcd227629e8449116e227438388898c2216cc3db48779112112415988d710ee4aac27688a9137212b438385b320ee237a444c86108920acc00d83df07c226b4285853313724d642d99475204a487c759482588920acc1f083e51049218622489e10e0e0acc4e283e107ca14cc4409359136a16cc43083f513a6331c4b69077116520ee227940a904b194432995da89e7181ca6244498566272c9ac844913e613cc4f195ed11d6143c28e8509804a) (ReplayFast.packedGroup 6 0xa140ad90cd1352076c0ec82d7046e264415e83571166052c4f2813b12ea23b429e81bf05fe0b643d383ba85af43344d481db03ae07647948f511eb20b5c4ba889913e20c8c45e48c98a1a4892461c95b1132263213ec7a5102a1e9c39d815b03b239fc13e9366917f1a6434d869d28cd0b660ad83af03b6075c0ec82ff1f8e3ce47ac82d90506068a284c7052a52468c42d4285a19a076c0ec828510e624f445f850907020d5c0a588c4917f076c822487383b21d5e13c843f296d0b760e18854850b0a14866892505ba1d5c4bc8873219a234c01180111146042c07c8e769133076c0eb88be8eaf43340ed81d70eae257c44c88bf8656243244cd0cd135219144d24757853e19260ed8f6885bb43344928757219a24944d48873070e234a142d0cd0c920a144d4897906de433444c88fe850b0a1432490cd05ba24f449188630a121c140e295291a02230a16ed0cd296e226405a9364850b19240ad83af03b6075c0ec891911f622fc382885f1e5a34047a18f69017e07141d6828506721e9c3cf81a32516045c16e864f05f623da284c5091249230e3d3879f02b60ebc0ed81d703b23cb47a18f6903c60a141418339123e4a2c0d1864f28c122fe48c836911f51d5e43e93648c93192448c88b312ea076c0ec8357029623b40ad81e3219a26a40eb83791e5919260ed81d906ae052c86686490eae0dec46948b7806e4a9a3abc3870c9343340ad86490ffa078c3ab88f08c93076c0ec835702960d6434c88b3057a257c48f896b119606fc28686488eaf076c0ec835702960af447f890f11821c140df87568c93192413e9190915f076c0eb88ae9167076c0eb81d906b20d5c37993f89163071c8e5427d8bd209f2457c329121922b62ae85650b85226600c81d700223b5c7968075041a368a440c0b7110921ee04d888090cf219c4918383119d219e1b5836d1189213e37791d4907b0c4c1b188fa9067075c10947ff816a51ea16dc33b05b20b6c85747e1aab20e7a3e7c64f05f518fe06091508a130da44914025838a1c2c01245018a0223141b389228a030d941be88ce89a3499427644b589c64e721b9c92513520dcc4bc44158c22105449289a9114617bc92544b3a4f20cd2236c1c508d90eb61b4952885c70c7caa6415b85c6075c0ec928705261be4915815b075a14d400c934d0dea456c0d980b90dde15bc011855d002249bc3f0846720d2219c03b84ed1b3a15740eb85650b861a2c11443ada50e1be491581d903ae0a4c0d481af01721bbc01180110a6a10bc93781890fc204420adc2e3250e1be491581d903ae0a4c0d481af01721bd4377856f004600642ae801f0ad6004441e815b084e1474280854b21de12ec21484e9287614220adc2e3250e075c0ec8293017206a437c922b107a06cc0d786f50dde15bc01180190966152c28184cf08ce219c0ad8875110621a4ada887a82b70b8c94386ef03b2075c14981a90966006437a81af269a152c267850301721be4915883d03b60d7c305815b0a7e13440de863f12c226ac4bd89b3075a196408e813f0a161a7c25a90ae8c7f15bc01184670f9e25ac4b2850b2a49134646a87cf1195056e171928703ae076414980b903521be4915883d0aba004437784b30dea06bc83480190366152c2b780230a06119c43384cf03b60d7c30589af138223744e8850b09a2056c2228607125e028c71944d191ba06f417181d703b2275442781db052606bc94386f506be260c4d780b9003e004404d80b7087e095c13c863f06c2276c94490cf133512ce171928703ae076414980b903521be4915883d0c16150c268415b913212cc46588cf11c223640ad88ec896712cc4c2895b12fe26244c883ad0cb21c0c3ff44b38aba15ac0ec88ad0bd2182413b8361096625bc4ef89ed02b6271a259c1bd096627348b389e4896704fc1d581bd0a821a7438195f3107220cc3e981a30ff612cc99c48ad83b240eca3d8931127a247c495815b8cb2056a44cc9c10c96276a433c6f91601134621e856f004615940ec843b0a3a40eca3d8467285a247c4958927125e13443e7483d8dde49ac3f0c60b003215740eb8011099e13ac272943b00ee084c116890b12061f3c47b42e3907a1f84171894511320eec4a7870b10ce45dc4a3489985c625140e18898912f0b040b2488583b2490a3f0c7e1123a0b8c1bb89448eaf076413c82770bd2026c3ab48818bd251ea430c74f0f420eea3f0c7e110c248dc464486190c20b8c4a28379037e253c385883d077e1e7c3c987e1111a250c09f8885067e1a64440488d83b607641c98826910b0b8c4a28379037e253c385883d077e1e9c3aa87e103b6075c888829f0a0e250438788810de60bec08b81a70a962264267931891030b8c4a28379037e253c385883d077e1e9c3aa91110a0e1f8438792f090f31a9436847e185c6255c3f088c910f21e9c3cf87550f2622144a682bd12860e8c93a82c511012216171894502821434494889891030b8c4a28381037e04fc0b2809b296d20f61718945062a22623f0c9570fc249e441e487d816a52da43cc2e3128a492444c487383b607641c888fc8ffb075c79642f385ea0bcc37695a685c70b8c3fe894306da0dbc439895690ef0704036812e85c71ff44a181db0032004417188c910ee255c322895310ce21f4194832d10f2250444c807511ea)) (q (ReplayFast.packedGroup 6 0x1d6437480f702d243dc322828900a6166416f809f0c5e12c432d400982b602fc381861303c60d840e6952f251254a42f5809d013e1e9c3cf87550e761f4c3c180f70f56432c144804f047e1df400483d92672213220ac923057a24c21e5c06f11290b260f1836102b626544d48395073a25e4492823722d646ac20c87850a561e54920899e8043007c0ad8281003203240109403136e0b244f6888311ca06f42a0815b017e0ebc2b78023003e15ac1e583b103961c5c20a89890d3a04fc27b89df02ae1acc0dc86ff022e193c0d1885d0f361c0444c89e92ae225ba27bc9ed0a3a4cdc27b864b138d13de275864513d110560de81e302b60af41c589df126a050428680a32ab6447c8cf43cb93da220c47281bd02b618542a0885103c60d841d783a313420af4382850913be45d43d3879f0f421a6c286809d013e1d543ce87d30f0620343fd86c101ee210427b917d2262166431483ca8593220c01088e5037a26dc0f1836102b6007c0088415016e24d4051919f0e661ce43c187a5235608dc4c4838f13420b641dd8e0d059237ea20ac02103c60e644d0888302b6078c1b088b5062a148c09943bd9c1a225c711402183c60ef41ce839702b622d444189ed134202fc382831500410ef61de85b1110626dc49a886b13421cac04d841490d724d444188b503c6076c00c855d0ad615940ec8011073618241fe8077281a01bc0bf886a877b0ef4395c15b126a220c45a81e3003215742b581d9002240ec3048395131201dc11b806f1b290ef6395809b03c6056c1de8883136e10544d0838d131208dc8d587890e7622d40e0919e882b056c05f81e306c245cc9b387050e6627b43c18395235608dc4c443bd8e56026c0f1836102b6227c1de8395082a219c385880f22ea1e0c43a94d510d910560f1839502b626544bc8947046e14ac20c916a877b056c04d872b113e078c0bf83610aba15ac30483bd017e4a244ca89a90e0610521dec15b0c26078c1b081db111621c42f783bd1eee0ae4743489f83c6056c1c6839b113e222c4a4d14110d9227e0f1839b071a25240e0815b117a450444f494982b6467c8c1873b13222064417472b83c605fc0ed8863112a1cac0378d5e928f078c1b0815b10e2267c16d8978928b06c40d5954892871624304494180ca4d2a49fc1550d6249fc232835a926f028c8b945e59196062204bc0970bca0942496c42f031124ae1628eea9253050487b93cd279d1996262920d0cca0aba48fc34d0745247665b93932761246e37c86ef0d1d245e28d84e50a96069c917491382020c5426a811b27ea0eea488c1c100de44dca69490f8092039424c811092171694a9f401380265702483c013238d035600980d49207004cad945fd802617f2354c0130d5123fe009959891fb004ca9948f58026555a479c01323a123be009955291d7004c8bf4069802601a246fc01326a1236e00991ea91b3004c94148d7802642aa466c0132045232e00991e0906f004c41b48c78026430a461c013217122ce00990629153004c83240278026009a2b9c0130ae522661b7921485c31e8c3cf878f0f260b82442c6bb0a9922062a8882890fb0b14769487383865422437c1b10dfd0dce1048372875b1c141d643e189020f82433c613126d20f63838d1a8c2f1a94a5e43898c2e0e22000c25d000115a60a78568904f00f4463445b89ce116a3fed34319851fae2c18ac08fbb1c3c9f747cf838a532a3abc08d11511c7e009828102b6446a243c4d7090d192626c87dc8be3136484f45c985fa3912280c1bb0fd50e262ef945e8003160400041d383a64b1a19dc36329610c4618894b8867306fca2a428390de3b0476a82111ae509f62bf85f083c70a0c0f190c904f90b6e0a285c884fb07643ab827d0c9214041c4815b075e076c0eb81d910c624d449280bf0c26071438591531e863cb4680879f06720cec38f82db0ff6045c3e7891e8a030e2413e815b03b246d21c4c27d03b607640f1882702b621b4439892313120e244bc88850e16026c8ba43d19c3e0964706427d8506078c864827c8713078c864828284fb076c0ec81e3104e0e2413e836302b621b44c488fb038a184c41e83730b62033213ec1e30712076c0ec882702b60f444368989038a184c1bb827c87a30d8c1c4427d924609f4a65831705fe230a1c4c28303b607640f1882712f20dac43e892486e700640eb801100ea084a141c3730506007c0088873110223121b9c1db03b2078c4138283119e1c3c433836307a2234a16cc0230022042a142c0f910a90a0e86682d90bd2056c141828522e20e2414283728713007c0088873016d0dce0f18607110a24d216cc1e305af14cc36a428390e6076c0ec81e3104e25e400f8011016e0a0c4924285a19a0a141b3837110e62492142c1db03b2078c41390cd12f221cc280428386e222120f1c1e3087e0a140ec8f4e83c7078c442828483c7078c1428257219a076c0ec837f07120dcc47e88d283c70a1486681db03b226a40f1836506fa264447e88ec83c70a140ad81d9050624643fe81e312ea22cc8da899085070a140ad81db03b20a0c4c882371ea20b0c764428383b23d0c16b82fd219a26a40ed81d906ae052c47681bf07761e9c15e89e50a7a22cc4ba813b219a26a447681bf02b60ebc01181d7002222f4085811901f2068c1418e6885af) (ReplayFast.packedGroup 6 0x170637f89412699166638785330a95165e38f829a839b18ac0e6456ba4e2047c234452382de06e2284d4cf08ea122c75344f789c245ea26dc1bf062a4212269c0c10c22470225ec28d2911086e0dc88f320e5085e10d8216896306fc1bc8861067111eeab3938688ab23bc348445382de41ca224c94107f9108e38984e92b19106e2b0863305f652348b0441580b608948af43cb8ac215642e1405180a2020a16fc0e303060b7a1dec01d04a50ebe00591fa86e727f417f8a008683126c9af42df893e044a16ec77b0fae418216dc25d185d0b6613f827b04920e8a164c04102150af62d185c285674bec21340078846001c22a42898b6616dc57c413b838604ea143c53922010a1623386a10da108fe29a9276846f48d453b836914f107962fd860111dd074e115807c839b036c23d845282d3199409084c682b71a949da41458cc21a4209dc11b263503de0a088c8814b136ca0d409f83b6027676a807585863d9a029c50d125100866b982c31b3d007e61787c72565002600f807502b6014c05f80210012184c0f18361013a234c476952f251217a42f7809b28f6231204ec01f02b6014c05f80210c26076c0118019002201dc04e88a3122201bc4d28d5f24f2044204ec15b03c60d8438595292a4e1e9c22488a6803f01d4004802103c6056c00f89bd11aa0e5c1c68927228225ea00fc07502b6008402980090502500c00f8019019202740f1838d072e072c0108019002201dc0ad855d0aca027c2e18373123223c48a088fa813f15740eb8565045a497c2df409d8396056c05f861303c623b4381809d0716027c05287cb101e1894a6985b711d2497c46040a58a3a4cdc8a488dd09d21914474409f91da233c34e8717039615041d8815b075e15bc011801f0ad623843598157028a1bfc0dc864f022e134c0e0888e813b157400f856b03b2004405b8723118901d60ad8053017e008400482812806078c1b0807507620e6c1cc838f0e22235446288cf05b608dc470916b21961a9428f84190f121bfc99b84fd0fa612f48a488dc80eb056c02980bf0042002430981e306c2076403a88d5132a0e74a9792890f1a249a03ac053004200240f1836100ea549c46940758d6a00840f183612a4e0b22029c0090042078c0ad885b10ea014c445839b072a0e74164886d10c608dc143916b0d321a7c20c915b10fd014e02981e302b60e5c1c6894910c5014e0ad861303c60d84438805310c617bc16e94f080a721c40ad861300a61e9440a8e7f0bd21ffa029d24910a900260ad80210c260024029887510da030c03a809d11161c0c04f815b03960294434829f0c8a49d4443879924be1e1c856885e814b22bc3228886813f04fc0ad80c30a82078c1b081db03ae0acc43883c10f4e1e7c95c87832516045c144864f05be0bec434409d90c604fc423815902b6184c0f1836103b6073435a8399056621c416c8f0f0e1645c41e082850aee1e9c3cf87550fa61e0c0b291b122fa46ac2ea8593014a1a5c01a82a31ca901d609f815b0c26078c1b09141046e222c8d5870f0f0a1e0c3ca880f06821b6434c869f0c4621fc2f493b480a701d4010800900a6027404f81bd02b602fc07b89270a664cdc09d83cb01a504ee0ad86130ade15742b585650e661cec3e588192292534c49784e9127103de38880190aca0ff41d881bd02b602fc14094030c2615bc0519187233e25ec399873b0f9620648a494d3130626349e2866109d21bfc35293fa813f056c492918712f102760ad80bf03c60d8438589372a4e249a029c1e300ea0e64010800902b2076c00c81d70aca014c4bc899505b20274739829f12be49941ff899b07ea39ea04ec0f91145014e0ad80bf0c26078c1b0805280eb056c05f80210012027403a89bd07a60bf432589ab0a5a229c99b84cf246101d60ac8023002201d4085809f117901d603a815900460044777810b013e191445c409f83b603e403dce730586394a03ac07511f601ec456883280eb056c38180bf0c260064008809f115e01d407b88330b62189440c880f0e761e0c0f29555113503de0ac80230022042c0ed88f710ca224a04fc09f0c8a245204fc5c106e5027600481590746078a029d52f10f64a22004c02103c60d840048053013a0e2c44689a92a4e26f204ec0210012014c0f18361013a249c49e838f2a4e249204ec0210012014c0de815b057a078c1b080a3233e1cd43a7809d13ca05040b280f91179027600f8159002202dc0f1836103b60764aac813b0779014e0ac81e306c2056c00f81d90022222c1c9838f016e218c438876122e100260108703057a0cdc0ad861303c60d84004809f017e06f48c68927109210542a081410d3614348b187e9013a014c99c889501ee489204fc70303c60d840ad887f10c61a6c28685ef0efe20ba004c0210e060af419b815b0c26078c1b083af04ae0e2c159800910ea21fc43885410186050434d850d231e0f043f485ed0f4e1e7c3ce87d30f061fec87b917d2356165c04f4009857a078c1b080090a1a267ca9389b28013056c05f8703057a0cdc30981e306c200244258995133e22fc2a081410fd2106c029933901ee489445140f78e06056c30981e306c20ebc3a687550f061f943fd8839219643dc2cb8841013f18bc0e940538282056c05f81e306c20ebc0e687cd0faa1f443a787e70f16))) (q (q (ReplayFast.packedGroup 6 0x18a24d5d489002a51aa19dc33b182d22a645484c89353024c12a49a79b5e3cd41068ee2934b2bcc1c08b90913f227c75f49a1964a543a4cfd38326e926769c985a127620fe244cc8990dfd26364c69437176d266ea4882aa932f0d1c1564995868e4cfa47dc14d11f5264e18f8307153126461ba8baa89ef06ec27b48fb836221bc0a588fa931f046c09b875d0e8126361bd8379161d1f863f083a686430c845da831f15450c86190937a93172d1c54183091689262665590f892274d5c48948d39216234a489d05524e20fe21b8c1c312250d666138371165102660d680991165053e1ae814f0e560d624c3cb79061a306a4c2c2af26c5085e10b925c88cf455c2334983aaca55d42b94981807637e24bfc31906260c6c566434d90ea0d343f346698cd216ba4beced905863daa4bdc3b3037125e685e8da492ef43b41fc800b09ce41a24bac5e30dfd25ce7bc8ed504ce3e224b8cf8b081e368a3f3c9410fce06e24b7c82f1ec655024b6cc8f1a2609a4661435583720d5437f4193832649924b5ca89062e2a4a4b3cf931b4610447c5426184c235c24b2ced71f2608646d1477f8efe3eac81c840529bd19be2cf866e92c708dc54049619c6a38a44afc4031c5525761698e7692b735cc76d84051db10f467728edb08063b6212cccef04b2330a132c37707060e14598425fa4860f44132825f1d8d256612b8cbd12b120864108ed71c4e09a47ca495999de491464749578076394a4a7c4eb09d2253a4a9c6291d16103c6af494f885a15249f894d6929b06cc2fa82989297024c9cd494980de28c24a3cd5f0c52103c21c8e8a927b123c6ed49398cce0bea49ac935045124de0498252911b162448a467d8e0e19f2081c101020629d2355c35f0d56223249ac5a31ec124c62458e94925f162497295210d8e1b0ca9e492b8df21bbc34849298b4255d2493c6fb036a132a492cfe31b9610147f64923a11a56ea48cc8ef0d190736840910b03992456ae2860891d3178c47448fd8d624eca47dd5c50d6523de30085fb0ccd218e00a886291e313fc35948eda10e440a474c34b049d2396ab390ee91c3502453e8ad691bb452c83e48d5864e08ca469c94107fd1b2681f81fe8d8b1b1436448cf82a21182464c6670dfd2316379834705ed230602f82049067005441948bf850e4cc2451c8a31aaa104472548bd89d225041fd48b980de28ba45ac43b266d22be14582fa915b0c245af48a7a1f20812451ce471c92102c6a94169832205a244fc4910a11226e2ec86ab0ae520ce0058832913346cc33485728c533a3c3149426912f159c12948958822102c8098475202d224e534864514cd03a62a4854309ca03a2261c4ed0a92130c0dc488faace12a2446c6af0ae5222e87184448d931b2437f48878a721112441c48f09223f7a43fc48b1d3521ee248848f204121d648583fc8cd719ac7568d6d080a3ad2335c66b0822100c6b2466b9ac6102c75246678cd6199c2b945e18bc21bfa438d0c525b921b61a1863c90d706a42a548699d16357c2088e9090cb4a8414a4863803a04a2270c4e1020204d2074c1b909da4fb409480e909510d261a4886181264c1a42fd40914fa034242ec6c30d8e1bfa42dc33110ab1a0c34486fe90a3354471c84051c7521364268ff9080e3fca426c401081a3ffa35ccd97109a1ae46cc484d880610146cd47ff91de1a3a03cc0790ffe3fca425c6d10de621262d788c28ae316ac2b848478fd21822420c30314a520e67f8848f1d3920ce00b88fc831706bc0d4818a905f1bcc375868e901b230c36847f98b12176c3fc47ff9ffe10446e747fb85a63a4a3fcc609076e0a342d185bf0fd323bc46347e789820fea3ead44d11bd1f4607180268f9b0b4c43e47c38f86040408189f48f87281407c8a1a8f4338c42038e2a81e306bc0d980f08f2b1c3422ac8c30d99073e0218077251e4dfc3ca80590a0a00240e782fd0b1610a4275871308a91e662b382ac8f2b1e542c581cf05fa493c021878b20ad1e56a5281ce8bcf09242f3478d82ae06e23c5c78700b201da3c3c3cd05f2167c2df478584f60d2413f41cfa69e073a3bfcf471f591df6104807c839f073c1698ed48e9b495c7c446c184ae40ec3a690e28cf714b4252462f806a334227ec6612859073e03e822726fe073c8358e75095f0b2c72941cf808601dc02c928f0a5a002411282270b16073c2a58437035612bc1e682f90de654f2257c52d08520f4c2c584af0a0a115622a85670a5a152c0d290a7002e20442818469075e20921eec3d907ba3e92257c46b0b1616fc2c890571cea3cac7c4849903a21b020e7c04300ee016411383d3251e14b4112858b0dda1bac3899261099616fc2c8846b086e10a43be849909fa18bc32d81cf0efe3ee47d68fb11f123f0c257867b09e231ba3bfd0570d831b047c2477da0ae39d20b6c5d102d91d86275927a8eb31aec7dd459b9f4e3ccc2cd862e8107020c394474da4fe4be2395d1ad055d13ee27d87238bc2109a374c6a90a051b067bf80071f011a7e3158cd48c5f3efc7d98faf1e6618bc7dd466589b22c2232dcedd1dce3b047718edf0c5f07440034553908a455c85d40078afa17441ed84f10c561fe42a987c30e42001a314c2d31d1d188e7088f0302be395a125ce89125639620a9c24b02a6465c14b46158b12545a2eac3431089) (ReplayFast.packedGroup 6 0x3cbc0f68f969ca338ac2028d4e9c9f368c7c584051f19392e46186ce9b9746bc6e54e49801e4e2a723d41f12453916071933e95b32b6418b8ac69c770feca0793dc914b2ca461d850d1881228650d8a630a1a29a244ec8a5113a228271cc65f1375380600b80c927c937ae539830915fd373e7ca86bb1f21371e0378a889b87139c6e0c88f241136fe6d78fa9080a3e726b0ca2514220e04519487f910621fc74a4975a53e25d499a4099836602625c4c6a7073d2a169cc8a9c93df041c0b78941004d0c061808a84937327bc5444929921a0c8247fc9290ae623fc4dc4b4b85a635825a0d0a525b52ad615d8eec953f0b2c15d8d74937f3f241618ef8933b09242b949638d76402a32fcdc1137e36fa1bac58b25210c8655a8a9e846f08dc4b18acf06ce2b0a186cb4106e90c1e32f83210d2a0f4c183830c8643197c10b8307169e0f4c1908a8309c6370a4c3c0171b8d0c361868dce915b16dc5e8465f860e197c2c585c30b460a0c2c585c30b42171c3898a83086a152c0d38deb2aea13645a5465f87a60c1c50f8deb1b4a3684186899d2ad90c1e183843729b20c1c5c485890cbd0c1e18388ad087238e24b9c435266d22b6a6c830797120c1c2c5865fa4f6197c2e14307860e08564ea821524a50c1e5c48811060e0f4c389823f087a1b341d3430787a62e24389897324f6204433186cf060e2084456905d1f561aec35e91e4915b264c5c4892b0e2620847a7808d04a20a640d493b8860f261c18388ac9713380421b8b889c0338042e38e39a6d6386692984130421380621c8b898b8e536226ecb8909be13745494b899712034217cd39305f12e262718b889bab104c6ea4def87fe54d49b64b2fa08630a45974ded8dfe4d7430d4deb943e36b26e9c4f1123d373e50f8da085f34ec41fc93570b520be26e6cd8308163c726e5d1a50ae537262d190b29b8f00540ab903e9b8b199c17a4d938b160af2091c12321d5085620782119b6635cc1348d4e841708446c2820b1b25084610a82111d892d762f78ae496b7070ca654a8596b62a4c1828a8496b70c745ae4a9f96b62a7a6e1ca1f1b8916ae83e905d098a131c2d593bc9b83103c2008dc09b6f2a4c2d98a909b37162ca8b435d85763b4a075c0eb06b91fee3fd8ef698530b2c76b4c17a7ca0ac2189c313182d2cbe8218f7886370abc0c895b686030c6418d830086eb2cbc61483751899366686280c89b17198c6c54d97890a27426c5c8cd1b1527962b389e49b1b552c424d3331091362e6a988c69b130b9c1a281b89af30b3c15f8eec849757441254b2f96822cba6b8cedb080e3b926b6c2b1289a4cfa6aac2d11ca5227e0eb82eb0435142644f848f0a111a56389869495830cd419787130cc61a3254fca8505fe2a22347c6fb0de21a3a4eec9dd15811926383864889af135c9f18aa289af135c2718a9e96b70c645ad4d5383f60f8a5d1c27b174609fa6a8c9cf080631ee63d8e7a92f703ac073897b055935361698ee09a3712bc76a8abb85a639d2180c30115752d7618c830316b91e361d883c507161e32680c9b51e810c4e18c83131535338681d834310412ad618c831306022ad266ac70d0d1d3346303827b04fe0e4c95d49dba7524d1c4ed45e19daa39d41608f668bbb17742f048b1872e22c2154c2a905f5025e12b8096826b03e409a4cb79cf60b447c644af859a12ba63dc2d31db531be76e8c2785a639f260bd3a3150525fe4c18ee492d725fc4b58315063a2dda5d1c24107452d7e463885d03c525764ae8ed6968b3b741618f6c967b1c549344b01938a0ac243bc74510ed2b361898319158d260e1698e8480f71f3403d46dd8dba260a53ac03d14e927762dc89dd18912b064ee8b7495031c343ff498b8e1a1b42464c3b511910c1e18f8307157922b64568986861b0c344c549df807a277a53ed377277e56ba4c9c55f0aae170a186c99317460c3454d4981806e260253ac03500723802529c6f30dd61a324f9ce7709223e2a4f8c52d0955025e04b903a93df2a1c1b48a9493db16341f849e993d23e6c2458fba93d71c3448c49e9890a12047ce49e792b2217412f49e58ab218224f1d0372042100c816428985122cf42dc8af68b931724a6486771f0d2786466829893bf00dc70649dd8b6e16cc5bb49db891e4092484cedb1d8224243d640a58e120292396c7f10e5923ae33388ea93b3381c0198e18923f1fd483692b291f723ec48f498da54e029c0428f48814b0c8c052420386ee080a132c265131921ee244887a89c30c74270441b8c76106a16dc58105b5241e2ab8906936b00dc97f48d98012236241bc009106d265e4da8cfa88b718e44cb4153818a054a1a4c27106910486090845a931307844c4475b83761d6a0f5c1d103d5098e131923c93af175ca8a49d59db23e841348e2893a7394c74382691bf50c8619094f693a32744244944093a340842478ea8939f3b641698e78939b0c4c18c8ace93972dc41fa8b6c93930bdc9e488b2938f09ec12a89c584f60d0c13f48eba79223aa4e1c31d187d270618b831515b126fe2048fd8937b3f7c7f484051b8d26ee7ee8dc5080a3f9a4dcd567099126de1c9825493631e044d88cb0936b32ac1058cc2869b0ecc02e834c930f261c56748ad915a2a524d9c32d0745117e155845f055926c62078c7a935f47640b549adaaee)) (q (ReplayFast.packedGroup 6 0x20cc0d781b3219a0cec47d921f109a226c1988667291a211499f907f0952151c531900113c613c480248fb876e11ac74a854711360cc4276933f0dc122865318eb51142143459447279e423b0c70b93450e4e4da2478c0350b264bb244dc00f27a921a62c285830af23c620f5c08503d51e06020935f252a038c31e46b385d20d1c37f416380c254140b143559dc623447ce434d87660aaa0b1c42d087617fc030805d02c601dc020800f25ba420c03e82210c0e4b9c25f84bb0982151c2a493710ac21acca398355069a0ac403d46b38ac23d44ae695a5048206bc478463984863cb21aac27725960d54964416382c618142ff846780123c4a1a8cd4d1d01058e030805d00ee003c020843b085a22d49b892e70ac212ac198819320fa119c158413d845a0cd2050cdbb1fa610147ea40999ea24ada030c06101321a2c45a806101321a04343868b014209c40b182750012095c303813d087627a41a88237a9b608dc207956c86a310b4ae2902f0b1218542d094f31076240c8d6889b168a25f466e83a3010a4da44ef91f8827b04f43c04099814209c4030858904ea095c2e395ad0b7e51e410485610b3e02641d8839907160f1c1cb8327087655bc37f842d0d6613bc81786e506a22d144ef83e90f5a1ed43bd876d256618e21a8c9cf20b225f211bcda508123e5a04cc0612b5a181c21685890876028413a85bf0b4208dc2b0859f0b8e0824a3c817b04e2002412b8331076a0d442a38549119223ec04c902f07461b9419b8347168a25f49b487ad0f6a000c3b690df0c73209c7634351a05e3c54a6d89e9241a32bc8238add0ed612843d985530c6225f204cc39103121acc7228e8f24ca026487a42379ca238a20b1c58902f6058c149868b0d0e06a49ff417b84460af20b1c58928f2557414a40619b3a058c0bd80a100c20ec41c583c7072e0ca475988b509d6043c434406182e6536434484e90a9201820bdcd9d0c0a058c30380a104e200242ff843b085a53cc7a98f2b066a0e2c1e38333119205ec31c8845268223c20bdd2651225058e05082710c0a319c6ce40a182f60bf486680a10b8e18543458607087610fc11f94db1b7e25c435f94fb02c62b0c50e413d9962103c63c40a182f6162400482230c0e04f4389868b0d020cac2dd80a1046e10ec481843f047e152c3ea81a50356372c8d695672592092c250930a846f176cae28277035626c404d854b1e662afa050c209219a095c140843b087e08fc13b824106763a5411b8f15014232bc2c290470eca1dac3b787b323b618c47f94237ab4643b422f83af049504f6303817b04461624ad685bf28f210ec2b085a10b3e10fc21689a9219a002419883b5046e151c37f8dbf0dca393c817827704ae0cec1a88c3b005233744be8b4526d204f456a4237a41a536c11b8add22ae0c362508f3508d108de4b8823709c60c320bdced1219a3d5c6ce94d90a92151c0bd806180c20cba7a9d39304593b467ab90cd0c0e3d4c7b08335047e13a47ac8ed09ea709047a94f61a19a0ceca6c807902f63d66a9a80c707f53d5e11693931da33b4403c4f55a7a60cd27a9c43f04ed34466888fc09ea3319c9c9855527853d1e3708330935314d405a81c904ee477446c89a89b730b0c6dc4f4387463ce41984f3d89ca48224f7c17713dd213e149884f05293ce644d8b3f054e0d7a79ad49509553cce0c081e69e5f084c172807a93374b04ab7829113353cb638f82929e57319c82a4f29908a12a2793c19100f53c8e2758f129e3b072429a921c9e271c4c48c4ef7839226a60c690e513513bd67cc84751f3915ae2b090bb0ad53bc644c84ec82e708b419592b6815f05cc42140a9815202bc0134eed85ca4b0274fd0f525d215843744ca789761192643d03f05d6508a633d393106e548c1494c5189163a7a61dcca71d8930ce0d788e38352061a154c8e30551298e6288a63187611b46334b3f835a0d1417d4b35852a20dc14986f90dea1c7c0718c3296630f9438f829686a733a408888b301c60bea154c837052606cc154871e80c30ed41fc89132a824d5c1fd856100c20d4a592c40f08123f42437c2e705d20d4c43781b895872cfc598802516692afe1d883b306750d8e55f836306f62b0a19dcc87164a0cea775c63b0941026624a85530096026417d498993121bfa41dd5c529e61bfa10dc6ef107507f60f1818f209e4134084927103fa086a1eac6ed07a93b461678f109d47266ca6b863c82f713a419a417382f605cc0dc4ce9801a33a24c4c9890c352ca659b8b29038a451a74acea31d293b3e78382c31f993b3690790590c72473a1a9c1b906a6305a765ceb50c8a30fc6348a671d9311b462a4a1b966e2ca450d846d16653b1645982fa9d7f1a9431b4eb5988231ac62b846d14d13aa6754848b1e253aceab7944d05593abe27483fa9d5b2deca938a289d5749545cc4e7d89163aaa1f0ce7d07c13aae23a901e9d533c8c78b4ea7a04a11e481a4dd7891611d46eb4e7d8902122c73e4ea38902122c7fa4e8b8dda3a2a74ed11305090f861f095e89d2b401c2428ff69d27426c751401b8232006a747c14d09fd3a2e37986f9113135d615f8d749cff39fc15f8ef09cff3f3c1618f0a8df71bcc37c86fb113125ee4bd82ae9cfb11d480d4e73921615ca737c2f9061539a600b92989b9746bc4ce8dca9cbf) (ReplayFast.packedGroup 6 0xc442258aff07e6483427284e1160d3a9e06090790eba1cca750c1cb24d937b624a9294804700440118110877b40ec67083bd0555225e15582ad003a225a2eec5dd1bd9275e4eb8942925324a44b5498194ea2602439c31510e5219ea6388669d371c340f286909d2b09ec969824707453a3e7bd88d11da93a1678188d11fbd3a067bd8ed51f0a39f624588d09cf701f41834e738b121fa49724e63a9b201048d48f5e9cb3148493749178a36115c48b854b0de6500272bc6ff05d255ba6f3c035208d369e2078de69b3f3dd46cf82191da52d2650f8b491b4d379e2008de69753287c4518db093631c3c29986011019225624b8ba8853726c444a829a9c13152481f80e89b0f19dc7048d869ca316dc63a4e4f81c60d32726c49b093a111271fc39704fd2f1e5e285b3178d30ae36386c31855024e17380930371384e27291ba9c1310247904dd7a8722eca1b5ce130a865402159c43d0da9080e101836b0565373660b82fa9b971af47e14d4d9a9a39e26e0c8751b39007e278801e90931b3488088489b7f14e46cc88869b7b174ca664d9982b61c8c3664d97a1fe5134ae549198b1e24626c1c581293a4b6a367c6a70e1e1b3a430c82110c2097a6bec3fb07f2002ca954d07a9da341a49ac935046535e62c18f1a80cf075c03380269aeb186c5af4d539fbe113c74d4b898d9a2e2436a434f83c6230c4c5409381260d3c44b8c169a9b3a142088d5c901315f44044cc9859e35d265bc237253253624b8c9711f1d329e9a68d9c97573eac35d8dbe915b440cad1822c91474dbc9c088ac850f0a1c93e46b99e221ae412d88a289f322741658f1085672eac1b68b02812b03b404a84f9056518762bc861c98cf16142bbcee70aee3b923ccc2c31fad1ade4e28799138d0c3e2d9830e8cef373420984071af9187633b864c88f7187435b446988f650442344777a12e0ba4acf4137838201b410f8777026d05a6906816884b3096467f48fb91f63572628cf27095130ee6bc8ece985717ec44c472b8cee106a1a6c34d0e552ebe7b882c31dc129e6ae28e728a2f145c53c447788ee3f6a5a2c2c31f912cfe6de82c31b0527860228110932b0c0c60d459788f23ed214dce7d1d4d03c614d80f10b2d114e0d88452931f48fc1684977899e365a30cc6191aa525b638794aa92b300244f0460f8dd6183a1c2c385175d241e4ac896c8fa30024483428f8bbe0a3a27dc09509f5076e0ed87d081d313ac074496f89b2263a3b1c5a112ed1a3e347896e800f11d40034453834a114a2fec1e30bf9183e37a89948c1b1834307876296531c1c3db47278e4e156487a4b21892a329a1b2c36516412b5610d943c88fb382423e8e4c91e723cc0c6436b8706080c1b58b1e8d971b2c983438586ee0dac1c28c2a90f30424083802681d70abc07582ac8a3f1c3c28f8878851f0a3ca0f42bf857e3b4a561c1ef2761233686483308ff7233414b42d185a20b2c16382cd1cb10b463fd82cf05a2395a37dc6ed0df52afe01b909c93c7085c88482829363375c86c49a9a7ca0aaa489c913059e0b4473148778aa61292171c70b07860b8c3d1819f10ed244e75082d31e1523ee1698d7291f3357cab9862891e30a348af48a1a7a20622029c44d00a521a66ae8e85081639ea426c62b0c5a3dba419c70f118652aa3c0cfb508fa3a0a3b8cebb08fa40ca393d2e9029a3a7a374cdaf08ea36aa268c4370025106e772806185863dd2009c061269e0184009807c84e7213447c8ff4849733242b0877082c7134419840138026092c030889b064e058c866838b04e5092e030889b008254c40854013849601840b1889b0dd2004c1958727072209ca009c6e900c2420c44d824b0012004c110816306620ed47af872704ea0e4429a841b09da0724758926527a2179220dd3550952211420d926508d2053429846e980c2226c12580130082044493c921f00ae0164020908306620ed437481c9218a491c22992c88e4f10ec91d46e9a43e0d7e0bc92168497004c03081630c0e47f4125832b11361ba41d183b306bd1ba6030843f2106226c8fe816325960d7e7af8689030a0abca26872a84970184009822104960d7c13883b300c247f40b1889b21060cc47af85470dd21be437a9449167e510c17385491b324eb2374c3b30d660ecc93288fd09da150c6e0435f80c247f40b1897f196e100c4e7424b80c2004c30383a3087e420c964401380c2088412582710526015c90f81631136004c193916f04e70aac0c2401380c208841258271052a1bbc21d82930352152c13a81af00ae487c0c48605085a186400486e900261bd430586f906c2082430382570bd20bf41d18f4306be13ac27485530a1222841aa424b80c20884125803f04e6226c796433b808213ac088424b80c209dc12082210012241c0b186070bd210ec302842d0676226c78984eb26be063c19591fd11360aac1254667891e314219dc27704860884004828110d2082412b833b02b2063c82680410532236437c86f50f0211ac0838027009a199c3938ff31ff238fc78388f11e751c9e4688f0908063c32333c8690cce1c9c1678ed88e4f234439384030d7e386c28c87af26d1199e1678f1f1e2d0cee13b8241044200244838667119a0884866833b23fa0cc475888331d9612a431d824a906711ac2768e948ccf088400483b70532))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10b400f8429003e020c38792f9216253041ca90e281231ebc1f44083a1ce020c079870f0a6e1ad436a93330d9a05fc34c86f70d4a1a8472290ff0122025e77a848b0b2d02460ac80e10a321fb43f887f30f62201c40f80910fd63e8496b8f4481231f5c6468e291c4632447178e1f1c6e160c1eb81d50c5a4a5c2e9827d2622194430685b31651020e00f80f32556152438785370d6a0564235813924f20424083849d0106330406a839d073605c487180d72666440436686f7267e36648418015012203a41fd82d5012e0bd4259820901c214643f687f10ede1ec472f87eb1c5607b470e40e182b23e747e18f4d136a48ca04bc6cd0dee227c0708096831b3e247128d011ef5025e00486cd0b1e115486881f7012e2ea2070c5c7041240ec4cf8e8081af10b400f40d58a6e10b436a4083886605fc36a401f803e0e7429b86d50c0e007a03ac82f0d99014617c8cc6803f4aac2a4853700ea007c0c6814700a21c3c9558537092a3a72028c537255614ac03a801f0daa208c2a4818d0c02051c0d8808300a2002438780d501ae49e4419821b1c8a07f4466898e81af4d7c5e18a39153a01bc6bf8d8509e2360206ac537003e1b5421b80511d51007e29b8051010614ac03a882325561ad406a86c30d461a842228e4d21fe41ac674857704a63b747718ee71dbe007c76340d58a6e1c3c028808300ea056436684371dba38347718ed9010a2afc3f5408380ea241c03a882325561c3c29b80830d9a39343518ce910b1020e02888230e1e10dc04186c301aa4c1c00a908319d221d493c80e081ab10dc81781590a6e4aac295882300a2020c1cd817101aa10dc06b8ed881ab1b0c30085fb00121c3c35a87b10fe2035437f88c907ba0794198905708d6146478140d58f621fc436184370a921c3c35a86f90b82035428c8ee281ab00242358ea9258a33a474f80e5108a365c06a84e90dc20cc42ae40d780a2020c361817107361804955843700ea00242a4870f0a6e035c37c85c113be0fa42358ea9258a33a474f80d509d203864978f1081af18042fd86ff11920f740f2833120ae11ac9b48e10810701d4955853710461524430818c80eb14dc03a40518a6e014403ac17f087e1b52028c70f00ea007429b92ab0a920024007801711e6056441180d71136020c070921907ba093406480512076279c300829116690f7637986f90d9a17ec30081e51de1014603a801d002e4aac2a481590e1e208c06b889b0a6e002400788f301060384064828101ca1ad41268f5100a1029e01a92ad1bcd000600082da80a30f74239872d131a1ca400180a71f463d240288da8814f1fd4053472d9c66387c7168dd31c5d11ce01a802f1a9d029e70f80a7006a1cb44c6424da44e0a3c37f40a79e963d34278851481070edc6558c8f049a00d44838d0918f233bc4c683db009e020a03ad2ab0a6e056403a8c8f006a241c6858d09010a4bbc0538cb10e621ed43f54075a192002441192ab0a921c3c29b86b5161a111423985fb0c021be437a821b02e2170403a846b19d24b149af93070aba36743eac68b125d15766ce86f50df224bca2887d509d208a48f38129107d01d60b886f50df200240ac855d205e2c3c61f8075092a13a474f455d8aba22ec4978331066a50bc4c4822c987f40bc37a86f9161e01d4275891b19d24d7ca2887d511be4c1c114863d23ce266a03ac92f00ea25ac779948a961f3dec7c2803d1e6e0fa203ac2ab20ae01d2586d2ef255511ce8648009104614ac95585490e1e14dc22285fb0c0211cc0c686c310ba30ac46481e511a624bc1988b0ba0ae414a49bc20900fa085a239c159035e05c44308937161611ac9e58ef5007a2c3410488270ed61cbc4c68e3308e638ba586c07d143e1ba2585cb0b041201f450f82cf1b452c2e46882cf1f152bf695391b9185d097e12f83df04d9132e45a858d0996162430083a704ca3e3c8cd8f92950b4b5468d4a6788d643bc1f044cb88764cdc265455da18a487c0c444cb899615642ae8589087e10ec533823f039249bc56083310dda1bc444d9083044217940d681af15f9299e2c4858d29b1132e2c48b0308760f4c53385890d2616342ae8559039249bc21f86ed0dd61bc4216915b2132226c84185e5035a132c26b830d21de3e0c1f08a8494cf0f4c300858d0b1217a421d8a66961301049eb4a678d262c0c2e489e914ce12ac583c04100fa4cb41154a6794ce31b461f8c6906fe3b22437c86f12f52c162ac8555264d2c0e119830695ff064493f922095fb491c6e64a73828244e24a7c94f25c9284e9a6823692670c3c3e7426d84da29ca332c7ad07d109b65098665294a24cc57e80bf038209b4584811b09b24842332c93315fa09b4584811b1606284c18a866500de48a43a387390f551996136866495cf046c26c9228922302fc3098910926724cc581831504da2c2426c8a1312662c0c08d92290e8a1e8c3e78b0a9267284c5858b05161a09b4584893315ce045424b8afe960b2c140e5925f15ce2c2c509826d1612070403680c1226909b61368a1286230be4a22426d86222c340e0806f161613a4582826d1606072c2cc8b0f0e06134c92f8ae684db09b401283f3288a37aa188c31116161844582431194260c445824603838201bc27187090646138630191508623070403780c120f21cdc39987450f96) (ReplayFast.packedGroup 6 0x13ac25146ad85f24832334c1c306f20c5435690d28c3714841c8893e8b4b093c129894d28d9130e0248499224d0d3e26187f90a6618041a784370a92169456a8389098236722d2c34f086e1fe42d2852ba7263672261c4c31eb21fe429544c389861fe42ed8251002a4d34295c4371b39130e3878601069e32f42ed81d9098609448c986a71192152429544c38c020d3c65e81d90a92186c14584c30d4e230c98381fb0a55130e21b85330e1e18041a78cbd0bb6076436886ff119221bc4a58e090985186e7ac87f90a661c3c30085db03b24a84425838f0d4e0d0c464886f10d916963878601197a176c0ec88990c3619a435384c10a921692441ce13217521c60dd81bd037e2802437c34f0a9232f438785db0a661b444a588d3086e1fe430081d911762a02436c33120ae027223ec47d08ea123c702486588ea359a431ce6508ea123c73047f9997a0d3c300870f110607643fc88650a66007c2ed88630df21bd4147821b11be16741e9894b073e253c4364863997a1c3c44181d90ff2176c739886326b92196345953d2876218e3538864869f32f40ec88b510de06a40e4843b10c61804387843710e2220c3fc92032a7a4d7444490c1069e21841a1807b075e284a444c6011d3654f2441ccbd0bb607648c9950b0d4e4d747394871886e5362437c59910c7132c98148618c0e10ec1cf821a84fb09f45bc837915f52166966823284e3176c13895111c8d186e30088c31131175e2eb861a907f132426385a907f920ee66681da9067070c1bc950709b5110e13f89b704f5062e0c584431865208e244877082db230c83a4085810a4b6c0b685d104d2029c2868d82902f17e486083068ffb13a4aa3425f831e097a1a0c89b06811fd60d781a903111f9e1cf83a5076221723f0c18f04d91f563968b5080d301a4022801d021602ac034c04509d6078427a849d001247b44f780690b8e3672034d1ed03c2002443c816f02ee40fc27a8229008a47b40f0800910f205bc0bb903f093610fc99486d513de13ac27a82fd0faa01a447a822d2b5a1cb49918f4f17a628fc5df8025176d1f5699490cc8f5f08b4197472d9b9e1afc6e546f18de23fbc23c8fde8de3122c23a8fda88ff0e1403c41e1813610e423f86f103564ee41d8872d076a0cc49468cab03c21a2c2758b0904591cb639683b3076a263a396c09b08723004396817f087232c412b877f273e23423bfc20900fa1ff2396d29f03620ec40bf87e08dfb4af412a46fb9dc638cc1348fc28da71274087468f91364bba328c4df102d18ce96e805b03a5189e2c495210c4e16fa126c6fd0dde1be4446408f811e09321abc14b1d9a0d5a313c6850cfe2232306c2c31b6916962ed946d04a5165ea3493fc8aef46b4437455d837606fc54d453781f25072295c86328d913ee37682e9069912fe38a8329124112ce04d827e88c7046c0dd850b14e603ec313445f9d161312229c5610abe1664444854a88674f6c22243dd892a43d21ebc049093a477a1cdc4bb2b450e5602090668693089403e43138cc63352148c3af00ae002c2298177218909f61c3837b15d905d6422926482932114663845e821325741678d5481e340fcab040d799d2441a06acad91382270a04fc1e30e1a16ec2de8e4a8113321c36440839142063a00fc089087214dc041933301121c3c04f8395003e4aac2a48189268201ea04fc01f0a6e10e40c74089810614dc04486d480d30cc4034833481130224041801f255615243878537013e1a2c36686f701aa11140ba80f1117a367204fc00901120e6c1ca839d0106007c95585490e1e14dc1988335076a1b3406a809f0889035627d892c813f05d405880ab1166035499991010d9a25d404f40d583de321a04fc2fb052a183c00b95c281130e541ce8083003e4aac26785490e1e14dc35a815901aa05240c48109013e09f404480f1113a26f449295ad01ae3bea078c54910e102269c982f908921f9c4a085610b4a16a42d081b3011209341fd95c3055a08bc25d803f01e109f62e3913f29dd027e00f8537255615240a4818901aa0e541ce8083099e1c3c35a815909d209f404f807d124a22744de8efb1326035e06b93350a321fc43d888070c620b6c7ad409f8a6e4aac08480d501061c3c03a85bd0b7619fc999809f118d09f6ad1868e829305d40a480830e1e14dc0fe40d581061c3c29b80d5029205d40fecd9908890356004839b072a0e74041801f255615243878537031202c405580d50212051c89e83210626198c17c88b30efe09340dc414780121c3c36680750d461a844814109803e14dc4a240d58012415c4b5899f076a0be445981b910e208a4828877e810714dc00f8437128a020c3618395073a10b429592ab0a921c3c06a85890faa24bc9ae90750b8613ac274867f0bae542c21f800903124d542b981af270a3a8a070d5410309035621b80830a6e007c4a286c32556152438780d51216550422484bf06923d4441d40d58a6e007c21b894501060e6c1ca842d0a564aac2a4870f087e17ec300800903124d540a380d501c23cf4254888f289a18ec31981070da60bda083c33120ae1782070c4ed0df613348dd818481af220c4988e9881ab0d240d780090c0217ec361870f09d613a40f287ff08c6217406a944d0c7a46744d440d5a7a20612041c01f0a6e10fc0c7401f803e)) (q (ReplayFast.packedGroup 6 0x288c57584df262d142e38585330a6e28444fb8a29027e19a42858a2d0d4a552a29bc5370b4b549c5454537821e01f429b85a49353181c91b86b504ae28bc03e95a91522043c0378d491ade2d046ad47cfa946181c13d8235246e45944d4860704f608d48b287930f3e48dc4d5948f0f9e06fc50849aba94625aa4d4c7930f3e2e5c57b8709037e29f41df45a580de35720aec15d0b49266e0ae8dc28c4f0574313416d82ba05b21afc15d06bd265e0ae946c8113057404448bd82ba22f24c9c15d13ad117e0ae845e81e30574078499182ba30aa4c7c15d1cad024e0ae80928aef05742bb498d82ba36224c4c15d1ae924d60ae89348d670574359498782ba29e2234c15d08d10d4e0ae8352815f0574057498182ba26224aec15d1c8923fe0ae88fe92b30574acd48e582ba23924a7c15d182d25160ae8986928305749f2491582ba245249fc15d16bd24c60ae93ca90bb057442e489982ba2262362c15d0d8903a60ae80e8925f0574497485b82ba216a453c15d114d21560ae88548d93057436447e982ba1fa2423c15d108d24b60ae903e8b8305742e0444982ba1122491c15d1281242e0ae890a8bcb05742f2491782ba55ba483c15d2b95239e0ae93ec8bf305742fc48cb82ba535a463c15d267d22de0ae953c81170574045488b82ba559a43ac15d2a8121c60ae935c90d305748d647e782ba232a3f0c15d21891bfe0ae90c08b330574463445782ba41ca1c7c15d0dfd06e60ae81b8855348bc22b950283fb01f414140c5818a0f4a070c15d1ada007470040c582ba43341cc838f0f02072c2cc8533003e1c5c06285c7125e0c9c99991012ade01ec3ed906b0fcd0316866878103961664299801f0e2e1f8407086f526661804062815d0dea1c5c03d91fd075e3702062c15d07320e3c0fe800d003a35b415580c505ca024c15441fd82ba0e3c1cc930703fa35b41558f51064e205a0fec15d108a005c07188750952052427640e182ba1f848668399071e14cc00f871701c2395c99f86c3003a39240fe40e182ba1f848668009003e1c5c43486010d8630acaa080e123fa3672070c71702ba1b0c07048698e2e14cc86683990fc244041c7801f00f61f6c3f347e1a19a1e040e585990a66007c38b84370da61b3437c93330d421a8c3f083eb00f605741cc838f272a4c842bb801d002e1dcc06447e18d9a1a8488086d3071e13b403d939508b62114173800f003a54ac3f0485fa66a222a40bc07d1b391f860ae87e1099a06e4a5f83fc8fc306cca4d4781a19a0f4c0ae81cb0b3213a429987170d1615b43c084370d8655046ce47818ada0cb434581cb24da007c08784e92a963afc3f0810f10be1e0406889170a6e16dc6d84781891e1e023f0cd4d1afa21a23bfc1c123151dceab189588bbb057434285dc8caf057496280c90cad1cbe0ae88168c73003431c46cf86464eea31cc01d0c71161e2a285490955145e2738661245d143e00782a513910c461958310896720841ef87e0876f057401082d31c8a35721d9c10f1ab90ec6aa586a50d420c3215ac15d07120a644914271841201f41094067a2060484033426180924c2212cc159062a03e44d78132849300d42c08afc847b07048a1922883cf0e4c36741e184820924a8541b5a522156494e41ab839e08aa0c3c87127ee145a0aec77f198605742148437087210d46848d13191e0214685415d82ba16c40c38d0325be09c20c3c15d1962104463c415d830e06d465883b3076e33fc67792bb1a1205748c9929f049e344c64785cb0afe09ac1d983b10efe330c0538d83070226420aec15d03c206ac0d8c01304fd06ae67f815d19f64b8415a8cf882bb057400984b303cd057612b81ab02ba079a0d5c3b707664aec6848cb103ce330c4cb8587014d061e11e8235036a06ac0d881e704b2026c0c382770a1d08f611e8235036a32c40f0877f04b233fc66189df191e344c413876b0e5e4c5421d8d0a847b1dcc0f080f30efe17a40da823504c232c4661823d191d1dce2f48235036a06ac0d8827903ce3d3c04d81870a1f09b40aec15d195906d60da8271995a0b4c66141b5876e06ac0da87731a2609c467781e1191e32c466185870efe00dc48390470ed61cbc45b815925c233e41d983b1073e143c15b80131d011dce6588cc30b0e1dfc0f08c8f006e241c8238767100a03cc1d983b7076208f467792bb1a12029c9498772847b161c01b90470ed61ecc8708767100a1cbc3b28003254a08f445b48ab91a211ac584450f87660ec4455423d837a424411e8ccb116e30bc287870311ce496c94041238b46048a493c15f1bed24861cc8334922f1f0c068806d0a6d114e4ac95a50352114a411c48f104505760ae8cfe8fcf0e9466687e703f923d603e8d5c91e7440499841b7ab6e41f415740858b020212047c1b7011d0a460f0829091bf15fc84947638b161d8a27ac1e109e9235e0f088d68df31c3c0ad44fb8df213ea469c32b00f92336272891691870f9c4c046f7851a26aa307c6f70c1d1fee102856103ae15543fd81fe816f011405b852382ee078429148bb8ab23ce21dac3b5190d22c61da8d8a8f1b0e5c3c648a18412278a1a9c04513dd008e011835282e705cc119489fa1da38ea0a7c3b3029d1b7649386dc911f279c81d488da586266a294c529016a22c2444c5332a3921be195948290db) (ReplayFast.packedGroup 6 0x4a72040c437085a15ac21f853d0102058469384910cb5058621f856b085a10dc04086990af216bc36e86990af202042d786688103150429e8c971936124421d908119421eb43d8877b0fe2109420f841d0a26322c04085cb02c2094c64a8343058a324a34cc6e10d32325c64d8ca30b1210ec8408ca10a171eb43d8877b0fe210942858c8b0d6a4c0a34cc6e10a7a1a64693865b8876420469d865b0f611b8624886dd891e10ec69646998cd2160c2c846698a7a10ecabf95911a59196e0af958e8b5f12442c845938a7a1fac24594e28b2355fc3e093688b0b160c01b83e90f5a1decabf8d39080234c22b5ccc509a20b2c67e414589d21c4c0a2450b8a7a144225cc48b092232e2107c4210f8e237a02ac5930a8214fc1078055208e1ee41fb444b8f961f9422586e309711336037877f230a04c223ec3210e3225aa22acdd908aa10346d3445588aa10242038ddc88ab375480c43e392460fea1b2caad07c60d9418a8bec86cb0f8c1b28acd16ad0d96777836488a7067c3bf43e387c62fb41b284530f02301a229cbf7148e030455681c106ca01bc3bf896f0e6e1ccc5ff87450f96300c38191cd267248a41f981170ff90f8e5238aad03820f8c1dd87a70e7601bc83c8bf687db1134a614365980a291c5fb8aad0382300c38384d30c062d5c1b28bec87d7248c87643e386f60de4603801f162d0d961e98a47064e2f6424b8aac867b18448b642f5862a0bfc55b428787722eb41be8364850b24b445341d19bc631a20d5c6a7071d044e1a1898e820f16048519046818f010c0d5408984520c1a003c00708d6031c3879069001e0224083860724e6056c14241078e1e14cc00f80c5020d02263878533003e03140448107886e2e22044c01f000e11ac0878533050e02243878863018e41a4007800d2a8a002406286b50c0e49cc36691012666115446386a30d4216840e88d99020e13a426685c70662415c0d9820911b209540894107820e0a1e75c83ea820f168c23584ed0d1616ec49485e0811314cc38780890d4e10dc3664089800e11ac0639069001e007c0878533018a1c3c143828510c602241cf821b118e3a22044c107003e001c23580c720d2003c143800d02ae14cc38786070d9a294c03a80c7001211549998423000e11ac834800f001a002c06285491afa02241f18129065e06e40f99472850f007c06286f9050e147a142c01f0a6603143878907050a4e44143c607073d041e003846b018e41a400783f1003e043c06285330e1e10dc99988c7281a4e4c6be9265020d08d60f98772808f4f641154007818e002400f8533018a1c3c1438007008e41a4005800d001e10dc36a815b0d9a4ccc22a86a30d4e231c1cf8157046a069c93881fb088508d6387853300121a8c0e886a7018a152c04484ed08fa499437083b481131a84004882f1d5e22c41f1832b011107462d1893924ca37140d3854b0d1613b2003c437050e031c00485330e1e1b3422a86a30b5e168400384e5024e1b72003c01f00120a1c1f6853322021c3c36686a70d42031c22a80c50a164ccc351866903ee08d417a85af269e08242c8815b05aa15ac0038439018a14cc36a801f0e1e1b34353839f04ae056c35a827b005a4be40e8865a846b4c046668ec483a30744916876f0eca07b62c2904683a307441698e6a83a316048238767100a17dc2e88f30800f1c3c00480c707da14cc88093330d9a1a8c3538455018a142c33481f705ea16bc2d0934f04121b5400f839f0d421a640ad800703a210e406285330daa007c38786cd0d4e0e7c3518443003a33343078d5e83a316c412b836105aa031c004801f0a66031438786b507ce20dc31c8453046a09bc76284cf20d6109c14e802d082e1eec3c9833d0ee207b40e88d4b1ab6057c6c241ed9ade249c6ac41d18b02411c3b287670ede20140f685f70ba23642003c5330e1e031c00484550b22363c6f48de51bc2074400384291bbd1dc65918a17163e180c53b45af8a664ccc38780c70012115406283ed0a161b3488086a30d4e19a40fb85af2b2e08b2334c009066a01f44b582f50b4616b444842f591d60bd400e88c68a17031c00485330e1e13ac3ee8437117e21bc0d3815b0d9a11542d185a1079614143539271260215ac4124287818e002429980c50e1e142c33484eb086e22fc14384550b760cba334c01f0a661c3c08784370daa1b342aec45b00f5142e062833120ae007c04e82611a3506ae03b807d00b606aa12dc2d31ce2096c6ff44afa1ae21946b5447d8a661c3c2a5891d09d90fbe2ae826c8227044c23e43eb90461dc423a8eb68673265c913421d970e3ab45b7411390723d746c140c78c0214cc38786cd0daa0ce43ab80c50d4e007c1cf83ef07d615642ab80c704aa0074580811300f5031e30085330e1e1b3436a83390eae0314353801f073e0d841f783eb0b16142c05c81a90516031c2a58271099e19a403b822d043a12bc5128aed24622a22334c3eb0a6f007c087450b87d6007c08785330c024ccc14c870f0d9a1b5403d8d1b09e70b9422d4339818a180429986d50e1e1b34353801f073e10e413d421d8c0e09ec27992371352142c19c87cf0a661c3c10e86f915e9087611a821d0d321b3219cc70b0c0e48dc5b28a2315d606f41e087a70eaa0ce437c8b688a1713cc4d4870b0c0e48dc2858b65150e))) (q (q (ReplayFast.packedGroup 6 0xc822c2cac5060630422c1c11b038201bc753431d83760c74a02456f80e635722b5c68b1b59153e0718ce48a8301f46d840af80ae0164057453f92ba4c0434291328a7b1284445830c840b08142a489448a471e8471a452184fe145613d839103065722289c3a3138a0e9a050cdbb164a028227ecd6909fa103c2048ea485bb0b7439492b08a2321a4580450b8082487c1af810a8573436c76f82b90baa3b4a27ecd6308023592261c74d1d1d12e61d78206890301a4724903c88f7160c6ab413da09604f216dd08905b5114600e82a504a90ba617482f1045110ae2a481b8820f36944688d72805f00bc08344259246503a210c00d2691099e7298e8704ce39da002c00508f5107e002875a883b00143db41a3800a068a1cac39512ae3b621cac03d007239e2154c1db1391094e02c921e841f01ec1728d1a83431114871903a83330e9c1328667074e0994749416192ee274443d848b1d75053641f83fa81371aec04aca3f00de2a92048c5a109fa568a040d393198d017646686ed0dd60aa202ac521029a00ee0e48188800b015401d805d000a10d4650400580aa01740408c85000a329401d848f2afa10a464d408180ba01540408c9d000a329401d843516723282040c05500ba322402a805d007612640248005194a14f4214843519363284ac086bb0f8a1fc4161851519260564995405d887200ee02a8081007611ac02e8c971a5a123c6598ccf059e4e3c68f405d807611ac0408055091612e46508ce3059e4e3c690403b8102017401d803102c20254002842f0122351404d8d3a8123160c1f487b10fe21eb43bd80050a7a02442888d3f0d7e1094691932f19ed0256040805d007600c400281990342103c20287d708a202541698ce68343017401d80310b0619920ccc0051972024465d405d810201540028c971a5e0664696403b81020154002803b192e34bc696805d033355f42178d2680bb00ec63e80811a5a015464b8481091e11d46958cb300ba34a201dc081034200ec24584790972094c6408d4100bb487c1ca805900ae148a01dc1a10102001401d8d4519c600f404d819880770684002805d007602446418005007602441078d47069233b401f91a91a6a107438d87de841f00fc01d8091000a100c8d48d3480bb0684107800519ce32a463b9587243e4b543f6805d197e1c6c20e8cd2841f001401e80911976320c0efc291243d068604080551942122c0b0803d191106662178d3a8123160c04840958b060fa43d887f10136561c6a08d3b1a6602546a141618b0601540028ca519420246048958681371cfcac0408180aa001421e842b194a325c64d85d12b021dec3d68803210232142898055090a327c6448055000a329483893db192901560b0857d0136015401b958307d216443d887f12b0e020469b842b1a81020604d805502c215f42c88081033210ac65a81a10a8634e20d0c0370afa0fa43da876d0b22103c2008c7f1a620104a8f8cd7041209a44134199806e15f41f487b10fe2561c3d6800319c60b3c1618d211a3a21142ea8337199633d2040c1610136015401b857d07d20b4c3d887f12b0e02042158ce2810315f4169859119ad01560cc80810852015407981de80ab058404d8199010210d42148d3b2b0e1fcc40f87f1100e1aec0d08cb509320dd402a8d3d19ae34e413488810c39077e66b82d3196906860408199013605840d08d3708a21f643f79587086a34ea0d0c42901030664693809b02c2333c0d08d29167202020d0c42b1a5a561c3f88807059e4b5c1618d1f19e2175468c4199813605842be86e70a8206640d086df0ba210843e4877b0e621db440181df199e09a431792db238217ca0efc4350a8210843e287f12b0e1c842288d4119c6150421087c90e6200d413482d3256232e40ac84c2813705842a0809b03be083c1298d2d0852338c20f8d3a841f077c0b0820f086a142c2158d268a171504667841f8afa09a4ac5420f8dce15040cc81a10dbe00dc242841f085634e4210907b041e1f248e0876d104e337a20fc26919bd077e2a181de883b150429f93e087ef1f8403b41df9a1a026e23581610afa150435d848b08ea123c04d80551a5210a466d81df1a6d026e240848b0d7615f42a08d2b0852337c0ef8d3880ab058435d85070afa026c2a08055083a107c654842907ed107e2a084292522156494e8cd303be34c220ec0051a4a025422240558d7615f468284290a82015465483f7996a077e134883080ab0dd46628541006a09a44188d3d00aa33ac96a840b18fd05860028d14812b12ec1fd80950a92248a040c42b1a59001621b8d050a16077c2168583000a16442358479091610ec25c8d4101ca0204699929d097615842b783ff0e4e210a040c40526be3202002c50b03be02042b5843f190a0014245843b194100160028543194100162a0853d0a7e144c3d687b10e361dec3eb87f1083e10742288511000a153c64e86b507ee058464c450b83be10dc2b5843f099610ec682858304a61644650850b0a2718c46444253890a564a0efc081086e10b42b5843f1936349c65a81df087634ea0efc53d0fd6122c3d687b10fae1fc422885131a6e05640ef8d31080a31fc1ca858483bf164c66b848b0fd61eb43eb84511a6e1ed43b686b502c2132c69c840d1a7a16842e193030412077c679416193ca) (ReplayFast.packedGroup 6 0x329c022827f05e606dc5d1817902e21a2c344868304f60104007851103e63d6426081b905161b8c3d741f3808201246ce41b785e6011413d804100920044006801f29760c0412281b721ba488c34586dd0d064ccc3f48f590c3236340f9832e836f0bcc022827b001a01240208301048a00443868919036e1c3400685e30dfe1a9439145e382b64d4a0dbc01100921c34022827b001a0104179827f0602091448c93910d0206da180c27f072609ec22195c729120d7442a94d885f31b7c179c09d00820bcc11480450bc6003c00689c505562c040f786a885e7012434285e3008201140078d9d05e6271417c82aa85e71a1402080491b3a53bc18088ed05e50c060208685009253bc18086850bc601040248045001e002c65394d929de367438d87270e521b7471f83208e5300340058f5907fe157c49d83208e4f23b4486471b8e261442342c0450bc609ec0208049001e002c34288f10b8e0f2c580871b028a4a6238dd20707a624a2342c0410092002c34285c7028a32da342c5c7001e1a1433f8b2f068e02722f1c0490082178c38d85c70e4e002c27492990e431c849034727809201042f1871b0c2b185411b471b8082082412b804908763a0438d87218596256a38dc5e30de7002c87645e38092010411994ef29b2367400583d31d5e39ba1aec5df0bc61bfa04ec09d05960d72373ced91ae61044772430b86162272371c1b3115d1b8658086a98ace271a0fdc1fb0d521e3236fc04900251b76273810e85e70bcc49445998cc616f42cc456d8de623144ae82f6806328fc5528bd3112a2f52015c031195e35ec0158e1480731c340f2838e806b00b446186dd006a00e40abd28f008d00e60ab84eb0071055e46186dd005a073c01a84cf0d2500e6703803913b100d601a88c30dba00b49a795970dbe1b8c4ec84070dc100d646186dd086e230c36e843511861b74016856d00fa420c014807711361a2437380350e3215243f0878502ae42844d94035805a15b4014807711a6072401688c30dba1b9c3f094710e421c6c01a8e528e4300e40198e0e8e3737e41618dfc8e332e241d346e78daa063c13f8265074e0b22371ce670066386a370ce170066397236fc039006a381c70584071c051b7653a8e150066396a35fc70d133504ee26c813a86df1a7414f836f067d18be09f92128beb4dcc9c645d79ae6102c76d44c780e6283a164c4c70d7e0b2405a91fc898f1afc27a82c98d7e565c2eb8499093a10dc12984c704fe2084164867109ae3e3a164c4370d7e01f4410827f2b2e175c24e849904a6131c104889b093e073c16484290c5e49dc36a84d717aa258c2fa46bf886e10e421a84b28d3343345d94047808e01f232fcbcd154628f426b8583177918be8078e43200640340428f0c896709fc25945d78bae39dc0219305086a10e40c7882104fe409a2fad007080e3ff22ebc04327ad169e24f9290850f0a1c5d640af893602ba2b1cf59283e37ba256c46b2a0243fc04b44778b4e175a142c10f1ba239d20e6d027021e39d2077c62f25c903b607681cd157610e421b8429086a03bc14241cd802e158c73a8abb0bea3bec77c9103253612b40e68efe81db39d4076858b29ce03be07785e081db168c23585631cea003c094906929ce21fc076854510fe06e4a37865f0a8626ea227cd53089e11da334ca0515ae2b1c9758ad08beb35dc780840f1df104a633485f5034e0bbc03185a3036625040948699055e18d42ac927b0b7d1a660d381b312820abc2ac84e90b7d18363068d768cd317d404e466782e205e40dc451b89d208fa02ec51b00b91996a04810f1ced196e34583d30d1641ac21a843905a20e9c0c783a1029600ea318d0d510e117e62fc88b68c5f54e42e3461d8e121c1463a45cb886a3dca291c52319ba38341eb82d31bf5148e9a785228b8309a476e4577931a253a264c0ed28490d1e1c78347118d0d6600b90ee850f0a1c1ac44c58b1208ca253c6d50fa912165698c3918be494462d42dda20608a215fc4c9098a049487642b58b0209a405342859dfe39d406d874d1e0638443118efd00660b720fed333220216642df41b78d8a1112078c20900fa03c410981fd0d1625cc86680f103fa0f14104807d04261a2c38a854b0d020a141e582b5011e53744bc8485087a187481d819120b206dc25394f8856b03c4104807d042643340fe82bf0aee1bd4340868b078a01f438a85cb056a06b42e082368b970f1434587150a9610ec1e283cb12f618722bbc0f1041201f410990cd03fa1a2c34083c50e2a15dc14c872f11d2172c2a5861d80fa10f481d8a1f0041172e42e8992857f082403e80f1042607f43458972850b264c2c4945110b907f610481fc81e34334104871501e2431c85a81a9057e346a078c209219a1c541e285cb071a187407881af057e01ea078c2090e2a43341e2861d0b960e3482e80f1050a082403e8d9f00f6294c16186d312b5187622d94710509172e86683c50e2a223403d8209219a0f1438a861d02e201f4078888d1b3e172c010461d911a01f41d2807b00420ebc08782bf114e55842b8933120a21b0c034903b143d0afe1d78ccd114e489c3fd4037859e0afa018c037006200f46a545f38be60b2c5a545f39aee0b346ad45cb80e601c4ad545af85fe2a622c9c22b25aa08ca192c325152a0c8c5bc4591879a)) (q (ReplayFast.packedGroup 6 0xe0c50c40b780de1dfc3df84168137026c2a1801f0d1602dc4978547016303145c4409b8a861a2c05b892f019a35e404d95132b5a4d3c074854707421c641988159016200ac4ea903b0df633841a5848b07d2499443887b10ac61fc45d5851881631f6c0be807b131a0a94359947701621c7a074c68b016e171c89983c7064e03a43ed812520b63924157807a824b0ab403d40e98d16171c19380b7078e033404d892f2b5a40ec1de894b0f9a274c09280e920b6217a074c28f021e0ebc07441258d16171c19380b7078e0f1489995ad02ba416c1a5810f071e139433740cd81361a2c05b892f2a2656c4ad6858b20d610e4a438435207603341e283c702ba0d2c2fc409b8d1602dc49795130b8e56c4ad685430136162c8358439290e03341e383270aba17e2066c54707421c6419893550d6624e204dc68b0b8e44cc9a7809b064e00c42fa864518a228f4551905900de008204dc09b0d1602dc497934f0a8e0e8438c814b0b8e08242a483eb12b64dcc468409b8d1602dc497934f1f3a3e8404d8da4816f544c345934f016e51e431380cd0ff20a52066c0b70c4e007c345843b03c651e4ad68589087e4d3c0668ccd247200dc29f8547029d03363fc825e816f150c2f3868b2b5a02dc99188210b2d02de2f185e70d1644cca8995ad0b620bf42a18549219a1cb4213860b051e521c42f8153019a10bc8ab80b7095a0a3c37a93eb05fa06b4af5835b1c920b9c2348c2314d231b463584970cd102de46b8069016e049427640cd904249341f78bd3019a2eda213c68b2a26150c39690cd0a8e15242f185e72b5a25340ae8997021241ac30c8821088a00c43bb84268c3301a402291df02c5179e2f18f4f0bce2f4c2a1872c8bcf3d3ca89868b0b620bf42f38bd50e0618645cf86130c4a206c3d490cd176a2d6c5514619909e28f45de92eb1769179e7a784cf219a150c17e872d147e24cc5db45e38a861b522cbc68b0daa1cb45528ba1147e2f544888bd285c70c7c1714037806e41121b6c36d0c5d160e35785e681ef0e1c07b457189b2160a292c70b0c3906d624981b48a1f0074287451583861b3a02ec4e500b9144603e8b4889bb01f45d444c18a72165a25ec21b10950ef612b83bc890f3cbc10b44699e7a12aa231c88b08d109de2b088ba84bf09dc12f42e383860b8a20dc2cb16890e2e18a883286ff135423140758e1a01d21bec60113210d9e0f189b08677133c6c34291a5ce22b20cbc713113d02be03e8317243e016c115807d062e47f400f921f00b60d9c1af8291015e015c44d82770bb601f419d81971ded0d9e313822a862f0c5c90f801706ce0ebc1af8013003e43348cc89e505620e148224367a43e015c02c8015002602da18bc49d13d90bc61a682f1068d0aee15d82cd1ca90c0673a82d31e090be606289e485e724bc93186270cfe2172175ca9514662e142c18b9085ab08bc5bb82d5003e2be40df8b970e160bac16a801f15f22ddc1be8367169e49cc5b542d596ee2e6c16a82f306fe56f478e8b4e85e72ddc5cb870b1526070c175c3c116ee2e5c3858a3122ee2e0a16acb9b15f22e5c5bb83811462549c5c1423d80de25a4118c19f047908be86681f387a604d617981f31b6e04d45cb82d505d6007c118413585f20bac17981f3051236dc26782fd060228c44a481350e821d0c3a387cb0e9e1ce4117942109ca2e3c4058b8286030bcc2d981f285f30bcc0f98db7078a0f1c2e3807d24d20e3400f8ba91d5617bc2d9801f129236cc4f2843b087e0084980808285d70bcc17581f285e70bcc17c42ebab520a2407c82ea85f3171c03e8dad1f7a07ec17585b312910bce99b852d09b90bae2d98a9285ab0bf40f985b3145e07eca5687430e8e1d3c39c822f04631914755422f86c2007c1cc82892256228a0f9c07d0b8e07cc6d84213875e002c41d41f38b8e07cc117821303f508be4a4806f03f60bf45138649145613943238a288427084c3088a8a84272a4c17e83b90426191c563421389ca2a3c41e882b0fc61f4c2438a8a83f722e454841f384e20ccc17285c7083506e62299228800b1c0c2d880050c9e1a320dbc7a5102a1e7c3c187a70e761c2c309881d250208c43d5414f8d4e23240a741718742007c1cf4029862a0c5c5724011817e0714385952910ce1e7c2d887830a4a08ba006c1c503822b2a005c257008201240228011001e003400582f302e20be413f827b03724f6c014858f036e07cc372835503f63e847cf897d0d76153c09e822d29763aaa0fdc8d10dcd00a6024804505f20bcc0dc8171205e095c014800f001607ec104822322662c04109833102c60b54932846b253225f41f488d11211084e17c8045001e09fc0b881fb22662c04104804903724f6c12b8041001638fc37290ed12fa23444ad41fb82e2171a0dcc1b90082012400590ed046d07ce1048213066a0ccc2b8838b078e0bac25e838f234e0a2c0fd41b785e6011417c8171008238fc7aa830082e30bcc024801303e601140db82f304fe05c45d183c5278d05c60b8804504fe060c93b41f385e607cc022827f04f60034ae3835d2a161bfa180c04504fe012428a41f382e206e6024804129b105c6179804504fe09ec0208049001a002c344868b0d0605c4ae38ca7071d05c602482f30d1601040b88b3d0dba3d646ce417185e61a2c02080490016) (ReplayFast.packedGroup 6 0x49c040832b030a004c17e85e90e1e007c300853302fa147c368810f019a07dc93882031cee220c4708dd10a1204cc236830f18a908d60c9821b024e19b404081850026002411a870f003e18042fd85330d860df41cf842d0a92455c1c4824f03de2602127c66d01020cac0b182771106261c663423581020cac009892f0436049c0c283a1074e072429a9247087e10843fa92c5243e50bc064418b84ca0e140e49199248e01a40c541938436061483e8193108a46ec28e842d22ad086e040832b030a004c17e84ed15ba086c49784cb087e10ec1b080090bd208d4387801f0bf61b0c08788c910ea058475e860b14362384a7f8dd0846b132ca9083a1074e4c0c1fc814b0d560a940e484210bca115210dc21b01020cac0c284ed044e03a411b421b81020cac0c284ed04360a4422a421b86562b74276889b26be244a0c2c0130a5a10b411a809b09ca13ac10d952107f2367418b84a90aa6061211ac0190436004c4f8824d1cc5086e06284d1043624bc0408007046a0d3c841930724720d0c7a381810522061211ac5fb0c02001c06284d1043624bc361852f0012007c387808106620e7c47b88c9085a455c11a81ef08ed08d636185690a5e002400f8277045a11a41ad921e843714bc23580c509a2007c4b683d50436001c3008367087e079635086a70bb2020410482350406093c76b8f8b111e2342040c0810c0e0f6404080c500fa001c1c585fb0c0214cc00f80091e4607941b3851f1316158435384ad050e259a0f2c3d900120204003838b0846079442e9485102d0f6604080c50669020604084d113265484389807d08460f6434189150b1a0fe46ce43d9916a2b02040c33507b222d4199843709da171c11782710102156c40b43d98b8e0cd42689521116a10dc27283f9102d0ef619983b581e20cba101c2030d4e09921c5c19505750d6e00b83af08d10d662c594e086a70bf42f982cb059a39742028e5a861b1a8c3508903105d0b9e08787c31ce90b7616e807300e2281216eca2903f701bc54641d9aa260582075c43f08761e5c0c440198032004c26582bb065622d40fd81d908aa03ac2fd800913d503ae4f2951b0c120b7407586d7070a09ca16ec89b130907ee00c934f046d006600984cb0576006412685bb269e1a042fd893f29e61fe47a8401980260aec19584cb05ba10ec0ec81fb0032157ca0b401989961824a7989eb0aca0064a07893e83b307642ed89eb26050b760eb85ad278202642ed8846857701f430a94d8856f09c416a424d928609342ec86ff2b590a4e78a8e39056e028212ad59d05b907ee14a82930dde21aa055d11501a9029605580a5271102ae54880a5170e2e6400f8af701f6043c03e81fb1ab9029605580c5152202945c684e505760b5453e84e304a90aee05580a5171a13948aa81a7000e007c33095472662161c13cc3af21d9029605581fb00fa2a4400f8af7018a136405282d504bf13ac6d640a596ea0de405240ab81562dd40e5926d045d02ae12f8b99077209e457b850d01561c1413c8af71522046c26c931884f30ee45c08a2f24f22a4416a8a7d09c6504c5c684e504a9097e296807d03f636ba12ac3351f0500463d380110e7647da0f1c65d0c7907361e9899e8377159c1538254820b1ed405181048303226c285417d83c620320bbc667075d059e1fc83fb0ac20d62074c5a125c9014e5508053179628ec2b88bba80a72a8402980e90e2e04e400f816709d22f145e9864317a1059e02995bf01d32ecc029851b17a2180c51d405384da03a45e981771766375c0298ba70612059c3288bc482cf06048d187a70f3a1d5428694c302ce113407984e50cf5014e0748bd304da05dc5d991a30f4e1e74093805317a206ec273851702f906ee07481771bae0e9c332405381d22f4c136817717660c8ca328bc509ca017483e8053179d05de0748bd307a605dc194937c82ef0f4c0dd817717a106ee07493a6830301745e74177865a05da0bed07d07da2f3a0bbc0f1169903a613681bb02ee4f145d98a3b062a03a41dd806f0f4e0e2c39d920082ef1c3c13681bb178a05f45d38303039a060433280c517660cc41cf83bb09621984353817683030d84074869882fb05f407480c5176505f606286650cda2f14387826d03762ecc1cf831507761a9c25881778f4e0e3c5e787d30c1605549f88419147645345dd416f8bc2040e16582ba81bf2b845ae8aa2816b040c1b240ab815602d406f8b73172628b41c0952716fd037e02e8b7114562e344d2952716f902d6579805d15e902ae5ca805d1721022e2c8896a804705dc0b780b50046088411180ab295e07bc04583b4815706040349277066201a4055402382de05dc02283f700d2008c055c181266d008e05a822d08720114217806902fe078c0c0817724ee152c19886ed0dd6008c8ad80ab06a64834899830c816b02d40348181266e0cd205ac06900fa02d406f843908a9037e055806902fe078c0b78177008a0d4c49191df13c24a5406f95b707fe345c2129271065e1c5434640b58b8e01a40c0927680d301a40be84ed016a05f4345816f02ee13d421c83e31b3901a605a806882fb02d4034804502ee05f4674865682fb05fc866804523be13a47a3415d84f205fc13d415387b215e498f414f8aee0aba066c10f0f8639dc06680e986f20ddc13640cd946e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0858121076100ae111819503b212ac16e8020804f04cc000822307320cba000c1330b1616240eb86b504ae012c0668209044a028414081ef03e200ac1378f51016602b401380ed01ca249477d843d00021bc44688f5a8057028406682250b1600ac09b855903de0ab40f88209009615d412b81150a8643b44288efb137a411c3b587b30fd6106a08ad3931c71028609b858b0b120454050827a822b04a406681370b12156404f816f022a0ab2094c04b025204cc09b85890ab2168c980816522020bdc103805f80be05da0b2d2370aae162421e8ccd0885047e82e93c12ae1033609985c70096162c2c48559246e1be403e8145019a14bc230931d0be63a5c16e40cd828a1be4880954b0ec218dc0878e970199012e09b858b0b12059413d8167009607bc050d2bb0a661112025c5c702ce16240b2827b026604dc2c581d7246e1c3403e80a10cc60a34145824303f21a4408f810f0096236c4e485491281047e3868663071e1a943628691073205ac08f88b300161afa0b5c47d0ada3ca20b3c13307320c842de81330732415a0b2c58902ca059c0f7809f022b16f42c585890ab248dc21e81152202421c17b84ed023e1be4a1f846882cf04cc0b2834904de162c2e380a10cc63d440fc80b3015a0aa41a94165826609bc1cc8589087a4ccc6e485bd20ad04de1c981338b121dd436a411582d64c0468d40a18ab2168c38685bd22be43acae9801705621a9c1c985fc813f027c20a81d70b46045491b8133044641548af8b051e2a02841d782c109f904ce04f841503ae168c08a82390e1e04cc2e3816703ea04dc0b2823682d70e4c15989c482cf4adc82b8e3882cb440c9a681ab11b904de2e3841505d219b48818292826716f434881318cc643aa04fc5a30b8616fc04f839303ae1e540bd8115246e10f466888870262081c960884302dd04c60eb85a30b7e1e542e1817b0b32150c49541158b1610d40fe40eb872646da066c01f021e1c4c06580091712552c99981e7019a0c34195891700f5033600f80cb0e262e240f3933305ba01f41db82dd2239032e1dc8ac700f2072c06280cb019a29a4a98925f17922e2c0ee8acd00da16dc10f87790e922b9c28d8c64819b032c59e80cb03960ee45638079019a146c11f84cf01d60454627811b24be2dec56681dd0b6e04da08ac07907722b1c06580cd0a3603ac2f781c10e06072c060955110321cec069925f05b903ae5e085711771033606581cb079e42dc0788a28819703ac03c83b9158e031406580cd0e061f0c0e081cb24be2bc42698b3281d70ee456380f90195033607c8b3a81970f4c087832d05ba23d2040c92b0d22204401c910080f303ac03c80a515ae2384087807d0add01e603c805301d62cdc1c18a65014606f456b88e1019a023c0408303187a307c08a8365017e01bc06587370e6a1d143a7816b02ca141c0cd9337099e04c2066c0eb00f2014c59b838315ae1994066871314ca028c009832d187a09642838718819b04cc63580cd018a30f203cc079187a059ca518c6a82cf04cc03c8eef187901e6040807918d2059c3d1874515ae299407588e1295901e6075817d18d6023c56b80eb166e0cac08788e1183e0de403c8e77072630c20bec0eb166e4f3c3d1874515ae2994037817d0656307c08c84da82fb03ac04741678e1203aca278b368267191463440eb94ca2b5c629857118c2146c00f81d0819b2b5c532860318d1023e08788e11ce9020618a8ad680f304fc18a81bf06f2046414f82e1077e1b6436d846f06d901a644d93f2803310447144013886e10fc009818500320be445a80c52a42189c0348079010210ec3724081839614d40c484c9183101a60628081064e0cb40878ce920b24b1403486cb07fa487c35c85f480f306140408019065a0c9c06880c5116a133c17e889300f2308c3228c2080f301bc0e091c50e8e1ce483c8c570c8a315200cc0cd011e14cc03c8185002614dc0758c1902c2006404d89db0cd612442478999127a19aa075c013010204cc1f980eb044e026c11b41338026023c387801f0a6605f40c2853700f20bf40b3829d15fe04ca0b3c185002601e4746801901d603a4340809b057e568a00cc1670976006419840eb81020334075417d86c2080c3684133803e00242f48a63143604cc5308a59067a2992099c1bd026630d461e8bb101824ce405191a0826706f438783bb0f4e1e7c39d8793215204cc0298c530146475a099c1bd07761e9440a87a30f1e17ec30085e9004a45b43108c1d185a182c2d991ff0d4e226401c8c5881d714ac11640cd811e14cc00f870f030a043c1b5843f00260204113810f0442180400485e9019a4dc41489505121616a41be81e4819b002425e8361143654346a8914e811f004ca9080790662023c126823f08460e9c13283f904e5023e03c83310e26004c341862709d2133c4f29521030a0fe406683a1074e052c0e48535087e03ac1ee92c50302239c05c808f0d720a6c0298bb9174a56d45e040cd802601e419881850bd20334132810f087610fc1ef819914350336009952109d20fe43138185039210fc0759199161211fa03cc185002602042f4832b0436049c0c9823502665484313818b019a05f4962921f07fa01e20bec1c901d5033608780cd1cee23846e889f308da2b443018c54826708d40c984cf0436) (ReplayFast.packedGroup 6 0xd84076415b8072004c05c801f03fe0d8438684e909d61be408780070a664e444ac850901db2b1c03c952715a100e600f8293021e02e42998007007216c4076887f0cd103b6299800704b613a400f82930172056c07686e5158d056e372807881db00e42d8801f0526043c0c380b903fe0d8438691530e161e9440a80ed0c4a0a942f4860b14f6056c4ac8508807301d4417891b00710a960ff83610e1a03b478785e90c16056c0a389590a120452149c4eb04b72044495825a850f07fc1c9870d050e009c9db40b98e1a02e4015806f003e07fc14983930a66001c9c8808122021a349a782a5088a09bc6b98da51b6636bc01e8d94854b00ac3868d99003a33344638d5e85271c34015801f03fe14cc38c40b9803e4fdc27480b905262cac2b88b268527133c03781ff06c20a4c3d3873b0efe067c4394293862a0eea139c0790e16549c8478bb88173007c2a484eb09d2133c0ff836101f2043c13982a505fa0c0c05c81d1022e046c60a820f079902e600f810f0172030414980830df2232a152c1ff06c2133c139801f09d6043c2a185490e1a0a1491880130172030437c933312620a4e0038c19186909ce0378873062a067c918425b8e1a14cc01c86cc84b3001c2c741ff83fe004c16b41ff83fe1c34152943483ff001c0ff90cd09d614cc03e801f0daa1b940098249822a0b746d041ff80560b5a0edd4eb1b6d06ae0d481aa8123076c048416b8dd605aa0edc76306b107660098b0083a3070426641bb8b8e13720c2c67f0bb905ae37a856c829b2a7c306413384ba0922073c1d1014902be50780711529027e0d284fe810700ac2a4814d06c2039c00985e9086e020c2d88589013e189c49782f3030a1b0c00f80c50bf649b40ed803923d209cc087860b183201e450d81f91e1e0a1204fc083005615240098d1b01ce00ac057800b01de49b48ef4083886e00ac2a385430026020c0b586050bfe096409980131a35020e0b5802b0a8e15240a680e70106158431d89e510d2007c43092f3068a112404f4083885a00ac2a3814d01ce4f4404186c3003e18042fd93f125e608d4441890b013f180400985fb0526007c21b843f0056150c0a683610bd206ec03e91fd04123064ae78a1b01aa188c12d809e8377004c27c4083829a039c9e88437087e00ac2a480132a420e9c2248083030213e20a6c013165d04ce12b802b002602bc42c88a112d63a02041c02b0a86152400f89e5010503b60e281d881d34b1493c83ae805700ac073c013013900ae01580e7055e18d42b0801324f64b94074822b04e2172416a40e98056039c1578561002618d493d92e50ab20aac074885916062304100875f05bd03a60098a8481cf00ac0c88013001e038c0738133113622d4262823310b203b4412930501d104ce0738017005655840ff81910552038c009889b060e45bc19085ab00261a4c099867b037503a688a81f881cf10dc01580e71136005c0c880e9029a1152074c0e71136005c015819100260a9c71c80e926264a62153c02b054e22d419042a78026226c1144273873e0e9c15386a70c0217ec13986c72b4a08d216fc0130426346a015c8b5002600ac34a8437085a10ec356855309420f840dd402b802600ac16dc66324f500ae45a802a81572b7408780ab1f0500ae07481692266004c21b842d087600ac2a984a1037703540dd41118016044215fc373062a210215bc4eb01950ace6cd842285530aac156801719b10a7e01182128343095c0d0406594de283c2718a55053e01945378a6d105a194c2d9867c853f29bc1b087a9053e297c28a8a0e853f1d2c3c88a5500ca29bc507811927be0a7c50e84f714d21d2c18e84cf272d0a7e1c6829f14ad01961828a6e80130024032418980120622040c00901010a96004830c8073002401c40a9801202a214ec009109105b6004816c85370024762429380122a02148c00908bd0a1e00488fe84ef00244544273801223da12cc0090ffd093e0048902849b0024477424780121f9a11cc009116508d60048572843f4cd42ef8974834729c478e89b882bf0eac0d1409f9cea027c71e8e8502be286a0fac5c90d260ada098d59d220608aa01ec03d0d76122c0fa41238262048a10dc31f2249080e26a90e883fb3f1435d8fc083f30bd45638303182507de2098f9283eb0b6c3fb4011838a02fc00883c083e32cbc68d809d01c60bc2090c01702420ffa0f5c2af063639a20f3c6b704f6091c97141e584820e440a5875f06ae238a0d1c13f034503be00980ee83bb2aa407c8b1283b716242dd867f13110766a63862083af114458041d18b6616dc16a41bf8cee0cec79241bb95ba3e0a0d7c38d06ad06ae0d7871f0d91066e2c585be833308cc16a419380920b7a0c5cba3074d06260dd899d056106162cf859d10ba54820bec00b03b505ee6e38a2482d7004c1e94167a55256dc1554165881e3e0a09bc3db03d504ce7c184891ce904a612088fc822b2b34546831516dd0206386808081cb008ca1f40cd9a36528404e40a19a36416404e40658cce019443c409f889e39d2025c5a30b7e009e01385890002088c0998399066a1a2c04f402b94ce0f840728160804f00041118133004e00ac2c485c70e1a06541769391052e1b14435402b8002009c1768133051a1b140008223160a162c2c492370b8e065403e802b021e)) (q (ReplayFast.packedGroup 6 0x7c0638135028a29a4632857118ad019693c801f15b6037c0328157026b0dac074c0e9243d019600f8ae3141e00bc0328ace81bf007c507802f159e2b8c06f806585fa019206fc06301be16c411940df803e2b8c507802f159e44b45694063805e007c03e806301be01144e68da081bf01f493c801f17162a5451984df00de36b427482ea80c749e4017801f05fa018c0528b8b152a2de4519870b09be01bc118915080c70bf4017801f00c603465718acf141e01960128ad280c7007c022927900c601f45368a690b6e137c2b5854080c7007c022823f0a3606542a085b718e215c462e404580e2131a017c01f07a654c4032802f06520ed428d8a9514662e442b88b84805f0f4c8668065066601f40099531026a171c0dd802f008a3cba017c01f07a64334032807d005e04d4a9881bb00c6171c00982e1042205dc92c40638b8e018c68386471ca100be032807d219a0e341e980130e2e54c493c90a70272026c09a81bb04e200bc8818d9d093a367c21c82c513a501961e9801305c2433417e87172a62007c196832700ca034409c80df04962b8c56f953715a5092e0e080ed00de31c42f88c5c81bf037c639857118bd034600f83d3065a4334193806500260b84a988535266e133c0688c5f01be31b461280c1020204640e840d18c8e0f4c17e807901da034207ec0fd0e3907f600982e1003e00f45848d73012a0a9c35d905e836b043c08383a704ca4d3c76b803d12e2098401b41ab83fa018a002cf0f000a1e7a0bbc41113a9018e21c8e35008e004c170857d1dca49640da8fbd12fe012416782c3121e3e4c7ba8fb701c6064c31584711f8209d496d820904e20b9412581ab00c605da13acd0f00260b843b487671002201498885f70a9a19d433985cf0b9a10720dac2751dc9011e02381b484eb09d42f484390032260a0dac43705c206d414184390bd2006468d42838d2617240cc41b59dca3b5433c81b50d2606641418ee08333085c0cc42839daa19e43be82d5080e08ac9c98eda84eb10dc17041b59dca09d476f8d1b036a2c1c2eb4275886a3b8c23a8d1b0b26127458382dd1ae5096635d8dae84731aec7d4420d8ba213c496c87c50fe256120fdc27f03f604240878107219a09920fdc27f003e43348cc8384820f007c29c870f018a020c5c440b992fa2ebc2078020816701ec05980b90212273c68d88fb0026103c20282e118f60d443458195013644cc1048257020e394c24881fb087a10bc13783551b7a1aec40441fb83b2005c8764107939e02cc05c88fb1a36103c1a8809b04ae065410482d31cfa150c74140b9a69e346a059c07b0212273c4bf8d1b0822103420188fb18f60d44a82889b09f6151c1a340ad938a00ba053c0130172029c0138258814f02e40098259020e02e40008399016602b41c982570b16029c19a410780024c3205cc39d0002043c1c980b9005e01ea05cc001073a02cc4909069073202b41c98257021e029e338801305e21ad46bc839500fa0cbc331823905f6211460c8097145207ec083409792f20fa403f87b10aa24bda017c2e50551000604b839904ea09bc00084eb000e02e2000c07d04ae0cd401788a1126e0004141402f92d601f419a8da10d6a0b847a08ed50ba600ba04bc6072a3101fe2bf908b0fed00f601e877d0d1e01fc9a792df00260b8404b826913aa257c92c4097807a1df434788ab059e06047c5407f8082004c0118045021e4c2403f403d80260b8400c80230da600f203fc46b11a225f201ec02321ba120414f897d22b200dc99782c3007a3cfa00cc2e100320b2c167807f1a9e33747128e2707ae4f6c7148e33091600f44688e1f041a153c70e407f80320b0c170858100fe025c1eb8d9f0da6056405384291ed9025e03f82c3059e0b2ca778097041209c44b28d9f05ca153c197833304f603c204bc01900fe11cc17092db0ece20143b488010ed61ecc16785811b3a259c9ed8d110d76221423d88291f3e25f42a885b31642025c326407f80320b2c03f809d01c63684179820907962c0450f42f3a0d63dec7478479240e0e6c7c0407fa0d61a2c04d81952266002c13f82091bda4f6c04b88d112fa038c0ec401985c201fc92c821104d233741eb801880ff0b8413482cb19ba01fc92b42e19dce0a4c1708db3059e06047ca42f185c236cc584829285db0b846d982ed1f124d3c2068fc485db0b2c773407f808a208481d825719c205c444b9301064e0ca42e240458046011412b87db00fe3d3a170c29305c23e840248ee705da3efc24e82c323be3dda176c29305c23e8420984091f8a3eb4048c37506b2126404842e180d60f9c20784111f563efc7e2839b1f7211e477382cb1f12065404d820904ae2342149cee705a63a1a00ac015297d096e12d9480815f02bc03982ea850f0d84143425b8526096c81842df944a01cc50042d79992368a05ec0bd01a50a9e77386bd1dad05d60ba907c854b417418542938826101c6f2428783fe099212dcdf5081240da0e9c4e92b4506e6837869e82bf482c0af416189be47ca0adc32b03de074ca1940ed8b661c1c27180ed103620b432a40ed8e7a1d2c0dc40b9803e130400593fc8073007c0ad8039002602e438686f901da1f74987852f034e44043668b890d1a1a84351824f065e0a1c003853c81db001c00f810f01da14cc0b040ed83fe) (ReplayFast.packedGroup 6 0xa6419780a700520bea00ac0170e1e007c01386f92a961a9c2a484e90d16001c02283fb002a0f8a022c58f0539005e01380010e1e031419a8331002e152427681630d9a4ccc353860f26820524070889b07d650ba00bc027018a0cc4387801f002e05d40758b88802f00040138537018a001c387854b15ba069c19891010d9a4ccc02282fb1d7e0d1c00e80171b320fec2cd40278002007c0878051000e00043878027010213a40224027818a012c82b8051000e009c000870f27620112028c0c50096000406a81470229012e1b08001003e03140c3810f05ce023c1428e7507761c2c01c917714fe018c187848915a1009e013801f00a2051c00380c5272602a40258b0a80a31c3c08680270e1e1b3435386f9000e01442e3807d05490146387801f01024484102402780021c3c02881a70366049c177854b09da552c03a81472242048c99986a30d4e001c0b6802710be0a5a028d10105ee1c3c366816b00021be48dd8051018a01f400385090491014688082f700021be48dd801f028e001c062805109da02aa017c5b901cd0006297870f003e0314003802f001e007400b8f350a9213ac27280890c0e222430b86cd266636fc3ab800100d2118c06484572b9d01a6034804b0529022600e8e49010636fa017c0070112020c0174089800e1c3c00f81070c0e50fc6668dbe808b1b3475f8508805f14bc38786f9261e12a44458468804b0b347334019810600640178f4f011a095c01280dd2b121cb400d402f8032095c3ed8025816610e400cc025008a00bc3a688210032027417080c7016101160178d1b0112126c051402f81b20b8412b802f104240ec049828f035206cc19c80d701a2011206bc1130e2e4bd2068c09300ae0b1490f89d281270344049802500f5034606f80d700fa208400c809d20760224170802f04ae1d3405884e507a6420c44d813101a256b44a582510a92091c298818a816300bc05880790bde31b419183d31881035e06b80df904200644ea80890916150c37d40d79042022406b89d327b6028e41080190145009641080190049035e10882e101ae04ac92b80d98422208400c89d50112095c208809b26d5024e81d8821005e095c67092f5074a225c0e3809281af208400c89d505c200bc12b80b101ae011467081a10a760e9206bc02f01ae277c06c80df0582383206fc10521c1037612b882123de3d3a051c0a305c100961708089086602249ed802481a30f441348960813b00bc04e80191041027606e87150112095c068868b219a431c1d28ce10139034617080dd0112034415b40dd90420b8412b83a700361aec29a86fa81471114012c5e90146494c2f48361005e095c07680dd01362754360848b0d7612541e9802481bb03742f486c1092a2c2406f821081bb17a44ea40d18bd22754068846b0bd2122c07680dd01be0d0410840ed8bd21bea06fc5e908224daa06ec0a31c6209ac98e8f8e81a317a4063c9d309222752051c4cf0113020c410801905c200bc4ea903b24a602243a680c71c1a03444e9812d0572028c06bca0f0bde282a068c01903020852063c08905961d32044c01913aa494c063934f0111031e00c8214811310349b5401985c200bc12b8089003210d404d86fb0d76006c4b983a6808b3b4c1348e2280330b849b580d7086a1bec35d80c708520344022849d0092477c00c890f021e3b4c76f815908ea0372022c2e1085203442e8936b01ae10d437d86bb13a6011424982d31c1a06e476f4045818e08449b5802f01ae102c02280df1afa31ea06fc21126d6102c2748eab045a4e4c63d40d7818e3862068c5c11c59031eacb82570112557c81d82e10a46060484a908304d2274c02b936119c221f2044c0c7008e162c0178257207654ec32d892b011202740f8871525e902c656d85ef00f102a638780b0805f00bc0798007016500be00f8257005e346c00f82570026019417080a91c92394c03d826704ba13ec73692f306861c4410f40a98026274a032c01f005f041c087402983ae09ea012ca6900f23104a938c568037007c017801b005201945378c75189a02a40128c5e81530bf418f830905aa309462f8a6f00de07042b8907918e61ccc56193b10f06268c60740658052006c017801f00ca312c52f8911092e2fd460d80ed05fa0c9456184850ae23112035c1c309c1019600f801b0a4a00a4032860314d901960e183230786018e271830e8053006c017801f15c62b3c5078ad30052009200dd279003e019400d8adb00de29a200dc01b01060b8200dc06500c600bc00f806b05fa0cac068806f09be297c5368a550202006a035c065005e007c03580d100de137c52f8a6d1f06070c5ad84e90a861e8c5358f850e8a123c101406b8bd201940358063005e007c06f8ae3159e283c17f8abd01522a941bb952715a502a63319261003e283c0178acf038a2b8c93c81c928662acc0db915306c20d8c06b814b0a1e478c054947e81bf00bc00f806f062a297a032c0630412019406f814f1b42055c04182e1026a04e20abd279005e007c18a8c40829f019406f8063041249e4017801f05fa004c1708135027201e46208a69004a315a09ccda5225e122c8e9413582b210e46b98d4f056a10a46d440dfa4f2072444d80df26be04d41f890950872156429a8057031e053c03d413591364d7c05940dfa4f2))) (q (q (ReplayFast.packedGroup 6 0x169c024809f0536333400d801305c21aec8ac409fa66e0cc204ec01326020a7c4e240818b16073ca9d83750b16169c835892b010200ac99b927b24f2093413084290b060e8c7744093a0d64b3c111892b1022162caca809d086e3ba40f18093265e4c94127409da59e0dd493c82608127162c2d3822320d64b3c04088112b2a0dd421b8ee903c6093c99b92790e260b6438c408f858e30a2046ca5106f6290a01ec08f007a2c1c047803d042e08cc04980471b3a0234073403d811e027400982e10a8600f48948c670126006437383d708523b4c76e81d50c5a0f6c2e8869702a6165476d93931d81027601e808f25be1a3c1e84093811e3b9401e82cb1f0d023e2a18083011e024c04e906b0e410276049808f03a6171c9c982288127023c170906b007a44a400d827912b5023e90f91fd00360d7c396408d89d64b14757408ba002402c0428e40810f07dc6d14025804a0c02039c07100e6001203cca3f154a01b45a84075a94210e40594039866a171c0ed8f86801b003401c807105bd0036043808b00fa49e40c384eb0a5a00e400685b700ea0f9c0008daf0a8236b411b82bb08020bb4ad1805d00f2096411d8c388117020c043808b00fa01d41f3800105c2096409c8c408117147401c800d0b6e021c03a83e700fa15042a182372b46168433095430b85021e03e833512d6368203cca5f14b6143450c4075810e069c0468713011601d4aa78d9b0ff901d6046807500fa01e4043808b0852151425285531abd022e03a807d00f2023404384290a8a07240d287130002022c0478e212546003c4728dad09fe36bc6ae84831149023e03a807d00f20234043808b1afa10a42a281c90e2600043468a530cba054446784af114a096a045c08d010e069c15987fc80f301f403a8079011601f42a2808d08720dd4214843708d612641708daf1a9e36a41068daa811b01f46d2408b80ea2b04349408780fa01d403cc4a3086a369203ac07d001a00e42db80750a86376c6fa81951b26082c6d04075801a00e42db84cf00ea105c3de88130d7652a203ac039001a16dc0008a5f159e02dc0608c38801b00346238a5d186e2b2c03a807900ba15c4621400d80ea01e452e803900e20004625807d001a2b2c043927909d62cb4286814104be1364621852d094630dc0d380c120f21414989873307e61134225408795962974006807d007201c40008c4b189229f42e389dd0e02138c41a8df309ca310a03ac001189601d43218c4880eb2b2c52e8075188615c461b40759596137c03e8a5d007201c403a40398072021c51280a50072022c5b88a89096a2db2045c0390ce227742e3817b00fa37cc272864716dd021e2718a888073289454481c105aa029401c851b02f62db44e5823a80d302ec38e4039944a2a240348b6100722de457689a1027e021c5b780fb0a021d443a987450e7202260e0845302c1021e16a8a2515120704052817b24da2db411d81a707e61ff44e5403985aa00e4512406980d22a2416a8019168e0224576808709b2137c5b8805d16dd022638992791cb213a430d408780fa05ec03486b102aa0b540438dad09d2150c2a492bf07c6140c0c28d9c810f0b543898019168e289403486b1151204a407c808703a248c408b811b05fa022c5b8811f09d205a2043ca2501822db2034c06915da006478e8b4680d32dcc0348b6f151200045bc869b05aa05ec03e84df06fe2dc403ac4e91b5901a654482d5144a02945b680c1000249e42758b7915da1c0c286852d02f601f43bf91cd1be1018ea298a9a804b0b2c012402f8ce200ba028c9bf08362ad2025cd5f1d22104c31440458c8a19049884027a8c6302a002c05100d201d450083a90096061c0228027141227d4505837900021c4c2758a0f140618448c78005234501460288a04808b009c504804b13ea14340444027804e00045078045009627d40008a0f070e282c03189fb0c2613bc42988571402061c8d1917110ce1e9c3cf85ed0bd61f4c3c187930a3a280c06191ab2362106404391570e4a27fc1519274808b0054022406380c602260008a0e80c7282c5018611009627d4031801514020e0478785b10b6e27dc211808880c7280c5058a0d2a6e281c02e80628113005450087131416280c308851d0502095c02589f5140e3d641fa808d011216c40ad89fd011e1e9c15f93ce811f047432c83f50fc61f4c8bc84b7088e133c2268419013e152a044ca0b1406184438180890c3d0236505861109de012c4fa8819101e1f4c3c984470832247c8ab919513fd022635d8a0307ea147481885bd0c96281443681a50352117446c4075802a01a6000945c80c7192c502404b80a2012c50240518002192c507404b8002283c93c80458c8a2832013c01913f1005e30987891032486c40e401583961c5c85a8329065a3a840658015266e13a400b8aff00f6043c2948044802f000499b84cf002e009a022c01903f9009e03e802725d21ba2013c4af0322357a00bc64b015d00567508535021e032c2a1897306d5001e1f28e4e800314cc04186d5000e181c1b08019000e004c1e98001086e007c3724001803e09b40008bb1153a28e40378272800f009c00b80152abe4e4c0038236802f001c01380152abe544c2954015804e1c3c00f80172a96440499986a30d42031438c80150a9623cc0d381a9049e) (ReplayFast.packedGroup 6 0x194289406b8166043c035846b0166082400c803d0056528410981cd098501ae059803d10de12fc10983a680bb0b940064041842e001201bc04100ba00da020c06b007a00ac02e80410592077c0fd404180d601048ef806f293e13d2037c46b00d600f4015805d00321df40fd88d11f1501ae084805d830201ec03a805d086e1df417082d31bf610a421a8c27010a3a0a034c5d5094101760c080b2807305bc2328c18805f004c056401b800a01cc017400d84e200160028015045d00160028019001a00e402e806b02b249e400d806f047e133c10e80a50386454c3d3873b0f461d14a938089047a2414480806880df003400d836900d6072402e80390032001411f851b00de3c740a588bd0a2101be5b3857116c5006e00d806b800209f402e800d014a01aca938aee80d7029400680050386454c3d3873b0f461d14055805d80720014006805d24f228a4035851b06e228aa035c001001a0dec519405d800a00340008a331ac2284405281c322a61e9c3aa80a50e160c5407c80f70ca228b4514805d027628aa01cc00105aa501c16a80050c060032002c06b00720054002406ba19a00160528005001a1694006806b00022a541c081a280d70064541403983e625ac01c4027804e029c0a18095004e029c0a180150032014c0518b9e804f009c0008bf5148601c4048809f06ca2aa40358bef00ba2fc4037927916262fac18881410a1a03045eb8387083d01be013808c80d7009c521806b1552136408d809b038201bca0a409f8002009c3258bf481371d045f580c10eb901ae04d806b02020d9204dc027155101ae013806b011b2fcc0138001292d01ae013927903b9009e035809f004e023450a860316350236000809f00d6006405480af173e25444aa8c0f1e3a023404d40af8152180c04f40a9800201ac5288645149d009e1bc806b004e02a4527952717f502a6000809f01f20c540138b5b0f461d1432294ad14a1027e0358ab10002529a046c06f02b2071400c869d06d20eb43d187a70f3e1d1439d87930efe033c05e819d033e02ec19f8315054203f4097406b815e0234054802700d6025478e8aab013e026a035c0af24f20d94013808d0e1601bc26f831500d502be013808d00022c740579527162902be013808d038a000458e91530f4e1cec3d187452a4e2aac055c06f0efe067c26d408d81520ee4000808d000a070c18a92490f461d140558a1524f2146c1b28a490202080a055d2490f4e1d5418a80270e1603e407b8a4b0ca20d9402e813b149102a600080a9004e2944a938bfc81530d840ff8ab3163a294428d8c090ae22ff2013c02700023032013c0a916321ad40559279004d02ae32583648153468c3d3873b155e29340e2806f149a41e45fc40a7814e000455980150c8a2ac2053c0a7002a00046078a51181a01c404883d3064e125c5ee40a780e2024404d80150c8a293c0e08019173e54c458d83d3027e0c9c5ed811906de057c3cd40a3946a01c4048849729662e7204dc09b17ce00043228be880d304ac07a80ff01a6033c05e806881372904000801517d2026c5888aa70a362f8c2b88be081372f7c5f28a410702549c5f0409580322a5a038c20900e100be338807d0b8e00bc6d8407180e201cc048407180e2026c04a8091072e005403e80a30a5a4cdc2e3803d0a823574a7580f90511028e05a83b28137433404a40718122026c00c80711469026e00c805301362e7c04885b50b8e150204dc019146a0254048807d01e22a5c194806d0632368204ac091012a026c2db800d000a070c18f85271489026e04d80950122003438581c509a616dc0388aab00fa150410d85c7032a08fa04dc0950122003438581c509a616dc038807d0a82003c58a8aab04360b8c0ca80f301f627c41b24095801a00046068705012229340388aaf063e18fc5fc40918136003404a8ae900022d640488a21014a3c745a98b55013f0da4a934095812a003404dc01505aa00043228b58812b28840de80a500022d6438191a322ee2d52049cf83007a39d2048c019168502060ae8e7a80ab02cc007c0910026003c04080010032073c02a8435087212cc47d802906b2024c04a4029a66e004c38992770e31003e21a809f00aa00a4040816f0b160b6c4958191094a41a40078713069900a604f80550102162c0e780130d0e10d401488f9128e168413d835d046a026c252888b08b2521204dc1cf0102015401488f90b161bcc8344029887210d4009809f01360154040858b04fe09ec4e2835d0baa00a425283cb20d20cac80a409381260a4a04fc58b039e54ecad6913306b2026c02a80810b16073c009809f11f200a615882ad108a003c83484a5088214e429d827f031600a204fc01306b2015404081cf11f201540408169138a5514220843110ed026e02a8972812708e412c84090eb10156048808108721a2c009809304fe44cc0008547033609ec2c588b7069618c40ca805507460c9c09240938136024668d80818b16020404982bc81030204048858b2b2a169c83581cf013e066cad6829100025484170801909ae36b43ac8094813f02041ba858b0b4e41ac000933724f20a1c13083a7208902062c583750b4e41ac0408013013e028c21c827b00024cdc93c8e950746062cae381e10dfd028e009843904fd027e0409133013a41ac2c5819b0b3e)) (q (ReplayFast.packedGroup 6 0xf244a0400d9a360824110800c8023002c030400d80e200dc2ca80b30086017c084807b010610e413d85d50036036c02280332106226c03b809f009a04dc2148c6e801701c42068413014a0194acb8050800f001c004c04100fa0142003c00d0022005c003800f0446089c2dd8237001600240d8400b80460394090810e8013003c009946f00124b14876400980160484085809501260022010c40f00c1001e00b8011000e03a40534007801a004400b8021000e4b7c005832b045a022404c806900cd008600b92df0022536200bc011001a0cac00b800f044e1a1c11b895303d60644a688868802f004400b80a7002e0044006832b045a022404c9103005a059c025401781660044006832b0026226c0219597135a064415582af138a156422092d080230034196868b002210e400b803d002609fc116802b2726503200bc0110872003401e832b0026226c841909504f6015c02c8017005a0aac03d40178872004c13d827f010a215403a87850855004601e80b2801b01247778b2f0022003400b80210692016c04640218b7a003c0408229049a06040a28761007207e200bc0830b7a008403980270cc61e1c1378181035a49ec00085430076026a008c00106c20034007803f057e2ae40558065017e1c0c00880170e761f4c2c2877f22924ce4564840109d2018201fc66324c200fc1a48197011900fe2de85bb2862226c841803e811b003c390403f81061e2c486803f014609ea02dc14504a900360068083046618cc13f400d81060034119889b030218cc13d805b004200b4155810280b7020c119863304f60604006805b2106226c056808d0a2605ba046c08304f608cc02d8391011a02442af8557014605ba056c39306260242055c0ab062a2652055cacf05fe2af2037cda102ca01ba054c48706650036115800c8007000c89440a7800606fa013d433004d02960018d7081470a040c4409f85021b8204dcba3004d025e00194e8812b0a0429040938c72009a048c2810df90236140947e81170a047764089850205ca043c281138d021614095c681031f44013407585025222039d1e7004d01c60018ee480df000c77c406b8516009a034c243004d01960018ed880c3000c770405f8006394a02ec0031dc501460018d728093000c76a404780063b1a022c0031c1900de0018ec0805f000c76d402d8482009a010c1ef004d006e0018ede800f33a496292910092243ca07855504ee0ffa001c01b0006001c01b8021043200b4007897d007a00ba003c007000901060398004800f00dc0038233001e000c01b82cb05a60534028840f0125001e003801b007a000c01b80b8805f103c5d74007800e003c016c00300c100a661d82d7081e39fa003c037000600a401680071b72103459f40078b62104c003402d8586006c4878029002600b40018037004100b600c857b0ed2200400185b105c221347b88f6f0e5611c498885ca805300f400dc00300f5001e0018037167e318c20887988007000c00d800f006e010400d84390026000c01480190036003c01b8047078e00b40c9803d005e001c45181aa805b000c00d800f006e0192001c05f00524334014801b001e00dc119801311aa08b41048019078e0f14446833706860e34130802d03da1d9400180448053006c21c8028808f020c00c801b001e00dc084827f03f601248ef8965093e129a014c01b001e011c014801b001e00bc02e8068805f006c007802f0019019647d897f04320012014c02900bf10e400d40298036003c01b82330026017c10481fb0212012401e91df093e021c014405f8036017c21c806480bf006c0078037046608b4172804901c600f42a7805f166204f2032c01b001e00dc119822d05ca004c1048019005a07b43b2800300ca01ac00d800f006e08cc11682e50026079c13d89c5048a4c842ac8467209501ae00c801b001e00dc1198013041200b40f68765000608b4172802b00cb05c400f8337008b0b841698e6d199637ea015c2e509e6004c0f3827b051a216a014d0070852022a00fc343112d006e00d8109007a00dc1678970800f52d4003401b816600f400d920f0686007c015804502fe060c0d781e5005100ae059801b241e0d0c0c8803d005601140ac817f030606bc25083e103f20632022c0b30036064401e810f0a5a128200fc0b30036483c1a1803d003e01140c181af072200a60148330808b02cc00d801f00be01940228069877a001202fd0590ac2483c103904100bd019600f80b3008a006c82c855908b600dc11681b5078e0cb445b4045842602ca00fc0b3003651c482c803d006e011449a8179003d01162b08201079607d200fc0b3003641642b08037097208a200dc0b3007a00ac0228d7905ca007c00c803705c201940bf8183000a32bc4f489a70d76006c04b4065803e011417280b30426001403283a704e20ca42e34045803e02cc01e8037060e084c059803d006e0c1c00591df0056060c0348080803f00dc059806b02fe32bc0c1801f02b2082400c803d005601bc1938d79208e1da4400807105c24bd44f4835511a201147a281331c5101c601e80e3013a3bac088406f816601ac0bc803705d200f4015822924c20bbc03783d30166060c0bf801f02b2006401e802b25ea49dc4cf89e9031901be0be899702b901ae059806b007a00ac19394a10426) (q (ReplayFast.packedGroup 4 0x1942468bc709ca16cc32f400b8006001c009803d05c20cac084807b02e2007c19b8047016610e421a8045006a025c13140078092002c0068019000e003c03080650802103c01780512b3a08949d8400d807a0152005c011007a346a003c00300c60c542d740038016001c00185c7001a00f4a6c80a7121e345c13880e700e10036005800d000e000c2e380a90009003600380030b8e003401e85c900fa0662006c0070006171c005821701ce0092005c07d0007002c001803d000e005c0079133001a006c04e80288037023c03740178016020c13f800d000600f421c94d8801b020c13f81df0005002e006800b000600f400b8181014d005e003800f2b4208da006c00b000600f4006800f030208da006c003030208b2005d393000600f4030800d00ca003c005400d800600f40308007081a103c038805122664d3c12992b50141000e006800f002e001c00d80ef087a0424a80826f085e000a00dc017001a089c06682d08007095c032839505c236f4001807e802f003400b8d1b0446082400380ef2b5a44cc007805f00ca00dc03d80512102013c0ec89c50f5a0074156876f010e07a200bc00d044e001c899816f0106226c580400d80f6042468d808300e202cc21c827b138a0034028822d0826083c37b808b00c20aac48b806b0056) (ReplayFast.packedGroup 3 0x400c80070006002400640038002006400a800f00fa0014028806d00061914005400f802e001c193800f002a00640008010801f001c004c00f266e000400a80190011003e00786450025003e0008019002a003a009c01500321394009401787a6001a00ac015000d0026296800e800f001c0044003800601e2009c0030cbd00460018030801f000c2fa400d800628fa005c0031545001e003800b001e089c0328051001a0082005c011000600f4003801300e2002c19880010a86152402e80170872042403d85130fea26340b8401780060064029803d00be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29571 : (runProg 6 (evenMask 217) (s29571,get4 s29571 0) p29571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h24 h26 h36 h58 h76 h82 h88 h90 h100 h102 h104 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s29571 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,Z7707,(R u1 Z4 1)⟩,⟨Z965,(R (R Z4740 u72 72) u76 76),Z965,Z965⟩,⟨(R u36 Z1820 36),Z5489,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u102 Z2796 102),Z6891,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z194,(R Z4032 u72 72),Z194,Z194⟩,⟨Z1129,(R Z4920 u76 76),Z1129,Z1129⟩,⟨(R u58 Z2148 58),Z6015,(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨Z3106,(R (R Z7090 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u26 Z475 26),(R Z4221 u103 103),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1396 26),Z5076,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2344 u111 111),(R (R Z6359 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3265 63),(R Z7233 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z715,Z4488,Z715,Z715⟩,⟨Z1516,(R (R Z5289 u103 103) u120 120),Z1516,Z1516⟩,⟨(R u49 Z2548 49),(R Z6758 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3531,(R (R Z7506 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,Z7759,(R u65 Z30 65)⟩,⟨Z1004,(R Z4769 u72 72),Z1004,Z1004⟩,⟨(R Z1894 u38 38),Z5636,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6935,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z259,(R Z4076 u76 76),Z259,Z259⟩,⟨(R u26 Z1241 26),(R (R Z4949 u76 76) u120 120),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2183 u122 122),Z6087,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u127 Z3151 127),Z7123,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4264,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1412,Z5131,Z1412,Z1412⟩,⟨(R u112 Z2378 112),Z6519,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3324,(R Z7262 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z739 15),(R Z4542 u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1548 u90 90),Z5326,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2623 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,(R (R Z7529 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1051,(R Z4801 u72 72),Z1051,Z1051⟩,⟨(R u102 Z1968 102),Z5737,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u58 (R u26 Z2972 26) 58),Z6987,(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨(R u15 Z309 15),Z4122,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1296 26),(R Z4995 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2224,(R Z6174 u82 82),Z2224,Z2224⟩,⟨Z3201,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z622 15),Z4318,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1471,Z5192,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6659,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3432,(R (R Z7399 u24 24) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z763 15),Z4650,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1630 u24 24),Z5397,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2695 u120 120),Z6820,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3661,(R (R Z7561 u24 24) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3984 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1085,(R (R Z4876 u72 72) u103 103),Z1085,Z1085⟩,⟨Z2130,(R Z5840 u120 120),Z2130,Z2130⟩,⟨(R u127 Z3050 127),(R Z7047 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4170,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1362,(R (R Z5054 u76 76) u120 120),Z1362,Z1362⟩,⟨Z2258,(R Z6218 u82 82),Z2258,Z2258⟩,⟨(R u63 Z3237 63),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,(R Z4438 u103 103),Z690,Z690⟩,⟨Z1500,Z5247,Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z6736,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,Z7444,Z3465,Z3465⟩⟩,⟨⟨Z917,(R Z4700 u120 120),Z917,Z917⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5446 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),Z6850,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,Z7649,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3816,Z7724,(R u1 Z18 1)⟩,⟨Z970,(R (R Z4746 u72 72) u76 76),Z970,Z970⟩,⟨(R u36 Z1827 36),Z5498,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2801 u120 120),Z6897,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4044 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R Z4926 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u58 Z2152 58),(R Z6035 u82 82),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨Z3116,Z7096,Z3116,Z3116⟩⟩,⟨⟨Z503,Z4228,Z503,Z503⟩,⟨Z1400,Z5082,Z1400,Z1400⟩,⟨Z2354,(R (R Z6370 u24 24) u88 88),Z2354,Z2354⟩,⟨(R u63 Z3271 63),(R Z7239 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z719,(R Z4502 u120 120),Z719,Z719⟩,⟨Z1520,Z5296,Z1520,Z1520⟩,⟨(R u113 Z2568 113),(R Z6762 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3542,(R (R Z7510 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z7783,Z35⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4777 u72 72),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5661,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u58 (R u49 Z2914 49) 58),(R (R Z6949 u24 24) u88 88),(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨Z281,(R (R Z4092 u76 76) u103 103),Z281,Z281⟩,⟨Z1277,(R Z4955 u76 76),Z1277,Z1277⟩,⟨(R Z2187 u122 122),(R Z6103 u82 82),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3162 127),Z7132,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4284 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1427,Z5141,Z1427,Z1427⟩,⟨(R u102 Z2383 102),Z6547,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3372,Z7296,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),Z4550,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5351,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,(R (R Z7535 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3911,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1058,(R Z4807 u72 72),Z1058,Z1058⟩,⟨(R Z2001 u40 40),(R Z5750 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u58 (R u26 Z2983 26) 58),Z6998,(R u58 (R u26 Z2983 26) 58),(R u58 (R u26 Z2983 26) 58)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4130,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u26 Z1302 26),(R Z5006 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2238 u111 111),(R Z6186 u82 82),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3219,(R Z7191 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z646 79),Z4342,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,(R Z5200 u103 103),Z1481,Z1481⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6713,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3437,(R (R Z7403 u24 24) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4664 u120 120),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1648,Z5402,Z1648,Z1648⟩,⟨(R (R Z2699 u100 100) u120 120),Z6826,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3670,Z7568,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z139,(R Z3998 u72 72),Z139,Z139⟩,⟨Z1095,(R Z4888 u72 72),Z1095,Z1095⟩,⟨Z2135,(R Z5850 u120 120),Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z7057,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4182,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,Z5058,Z1371,Z1371⟩,⟨(R u112 Z2274 112),Z6242,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3247 63),(R Z7215 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,Z4448,Z695,Z695⟩,⟨Z1504,Z5253,Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z6743,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,(R (R Z7490 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z938,(R Z4722 u120 120),Z938,Z938⟩,⟨(R Z1737 u38 38),Z5453,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2753,Z6854,Z2753,Z2753⟩,⟨Z3739,Z7656,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,Z7733,(R u65 Z22 65)⟩,⟨Z978,(R Z4751 u72 72),Z978,Z978⟩,⟨(R u36 Z1834 36),(R Z5600 u103 103),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2814 63),(R Z6905 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4052 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1174,(R (R Z4934 u76 76) u120 120),Z1174,Z1174⟩,⟨(R u58 Z2156 58),(R (R Z6047 u24 24) u88 88),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R Z3120 u122 122),Z7104,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4236,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1404,Z5090,Z1404,Z1404⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z6390 u24 24) u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3294 127),(R Z7248 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z723,Z4510,Z723,Z723⟩,⟨Z1534,Z5302,Z1534,Z1534⟩,⟨Z2594,Z6771,Z2594,Z2594⟩,⟨Z3579,(R (R Z7518 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,Z7791,(R u1 Z39 1)⟩,⟨(R Z1021 u88 88),(R Z4782 u72 72),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1957 102),(R Z5690 u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2932 49),(R (R Z6954 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4100 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1286 u90 90),(R Z4964 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2205,Z6130,Z2205,Z2205⟩,⟨(R u127 Z3166 127),Z7140,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z587,Z4294,Z587,Z587⟩,⟨(R (R Z1443 u76 76) u90 90),Z5147,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 Z2387 112),Z6571,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3380,(R (R Z7312 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z749 79),(R Z4628 u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5366,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,(R (R Z6803 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3637,(R (R Z7544 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3963 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1072,(R Z4812 u72 72),Z1072,Z1072⟩,⟨Z2104,(R Z5818 u103 103),Z2104,Z2104⟩,⟨(R u63 Z3024 63),(R Z7038 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4144,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u58 (R u26 Z1307 26) 58),(R (R Z5029 u76 76) u103 103),(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨(R u36 Z2244 36),(R Z6198 u82 82),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3226 u122 122),(R Z7198 u82 82),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4361,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,Z5207,Z1491,Z1491⟩,⟨(R u49 Z2518 49),Z6719,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3454,Z7412,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4674,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1656 u88 88),(R Z5415 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2706 49),Z6834,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3684,Z7588,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4006 u72 72),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1111,(R Z4904 u76 76),Z1111,Z1111⟩,⟨(R u58 Z2139 58),(R Z5861 u120 120),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨Z3071,Z7070,Z3071,Z3071⟩⟩,⟨⟨Z455,Z4190,Z455,Z455⟩,⟨Z1382,Z5066,Z1382,Z1382⟩,⟨Z2300,Z6311,Z2300,Z2300⟩,⟨(R u127 Z3252 127),(R Z7222 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z703,(R Z4460 u120 120),Z703,Z703⟩,⟨Z1508,Z5262,Z1508,Z1508⟩,⟨(R u113 Z2539 113),(R Z6749 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3500,(R (R Z7496 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z949,Z4730,Z949,Z949⟩,⟨(R Z1762 u100 100),Z5459,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2774 u38 38),Z6874,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3746,Z7683,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,Z7738,(R u65 Z26 65)⟩,⟨Z986,(R Z4757 u72 72),Z986,Z986⟩,⟨Z1871,Z5606,Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z6912 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,(R Z4062 u76 76),Z244,Z244⟩,⟨(R Z1180 u88 88),(R Z4939 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2171,Z6067,Z2171,Z2171⟩,⟨Z3124,Z7113,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),Z4250,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1408 26),(R Z5099 u120 120),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6411,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3317,(R Z7254 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),Z4528,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1541,(R Z5311 u120 120),Z1541,Z1541⟩,⟨(R u49 Z2609 49),Z6784,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3594,(R (R Z7525 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1031,(R Z4792 u72 72),Z1031,Z1031⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5731 u103 103),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2956 113),Z6972,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,(R Z4114 u76 76),Z300,Z300⟩,⟨(R u26 Z1291 26),(R (R Z4988 u76 76) u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2215,Z6155,Z2215,Z2215⟩,⟨Z3185,Z7159,Z3185,Z3185⟩⟩,⟨⟨Z591,Z4306,Z591,Z591⟩,⟨Z1464,Z5176,Z1464,Z1464⟩,⟨(R u102 Z2391 102),Z6611,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3395,Z7332,Z3395,Z3395⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4640 u103 103) u120 120),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1606,(R Z5390 u103 103),Z1606,Z1606⟩,⟨(R u36 Z2667 36),Z6808,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3649,(R (R Z7555 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3976 u72 72) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1081,(R Z4852 u72 72),Z1081,Z1081⟩,⟨Z2112,(R Z5826 u103 103),Z2112,Z2112⟩,⟨(R u63 Z3037 63),(R Z7042 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4162,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1355,(R Z5040 u76 76),Z1355,Z1355⟩,⟨(R u36 Z2251 36),(R Z6210 u82 82),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3232 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z671,Z4368,Z671,Z671⟩,⟨Z1495,Z5221,Z1495,Z1495⟩,⟨(R u113 Z2527 113),Z6729,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,Z7423,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4688,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5436,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),Z6843,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3701,Z7643,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4024 u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4910 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u58 Z2144 58),(R (R Z5974 u24 24) u88 88),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u58 Z3086 58),(R (R Z7085 u24 24) u88 88),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u26 Z471 26),Z4204,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1392,Z5071,Z1392,Z1392⟩,⟨Z2339,(R (R Z6350 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u127 Z3257 127),(R Z7228 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z709,Z4470,Z709,Z709⟩,⟨(R u26 Z1512 26),Z5267,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z6753 u82 82),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3514,(R (R Z7501 u24 24) u88 88),Z3514,Z3514⟩⟩,⟨⟨Z960,(R (R Z4735 u72 72) u76 76),Z960,Z960⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5485 u103 103) u120 120),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2779 u38 38),(R Z6884 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3765,Z7694,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,Z7709,(R u1 Z6 1)⟩,⟨Z966,(R (R (R Z4743 u72 72) u76 76) u103 103),Z966,Z966⟩,⟨(R u36 Z1821 36),(R Z5491 u120 120),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2797,Z6892,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4038 u72 72) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1141,(R Z4921 u76 76),Z1141,Z1141⟩,⟨Z2149,Z6023,Z2149,Z2149⟩,⟨Z3107,(R (R Z7091 u24 24) u88 88),Z3107,Z3107⟩⟩,⟨⟨(R u26 Z478 26),(R Z4222 u103 103),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1397 26),Z5077,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2345 u111 111),(R (R Z6362 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3266 63),(R Z7234 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z716,Z4490,Z716,Z716⟩,⟨(R u26 Z1517 26),(R Z5290 u103 103),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u58 (R u49 Z2549 49) 58),(R Z6759 u82 82),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3536,(R (R Z7507 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3856,Z7760,(R u65 Z31 65)⟩,⟨Z1005,(R Z4772 u72 72),Z1005,Z1005⟩,⟨(R Z1896 u38 38),Z5637,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6946 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z261,(R Z4078 u76 76),Z261,Z261⟩,⟨(R u26 Z1242 26),(R Z4950 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2184,Z6091,Z2184,Z2184⟩,⟨(R u127 Z3152 127),Z7124,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4266,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1413,Z5136,Z1413,Z1413⟩,⟨Z2380,Z6527,Z2380,Z2380⟩,⟨Z3325,(R Z7279 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R Z4544 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1549 u90 90),Z5341,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2624 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,(R (R Z7531 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1052,(R Z4802 u72 72),Z1052,Z1052⟩,⟨(R u102 Z1970 102),(R Z5740 u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u58 Z2977 58),Z6989,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u15 Z320 15),Z4124,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u58 (R u26 Z1297 26) 58),(R Z5001 u76 76),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2225,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2225,Z2225⟩,⟨Z3212,(R Z7179 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z630 15),Z4322,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1478,Z5193,Z1478,Z1478⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6675,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3433,(R (R Z7400 u24 24) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z764 15),Z4652,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1631 u24 24),Z5398,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6823,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3665,(R (R Z7562 u24 24) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3986 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1086,(R Z4884 u72 72),Z1086,Z1086⟩,⟨Z2131,Z5841,Z2131,Z2131⟩,⟨(R u127 Z3051 127),(R Z7048 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4172,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,(R (R Z5055 u76 76) u120 120),Z1364,Z1364⟩,⟨(R u36 Z2262 36),(R Z6219 u82 82),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3238 63),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z691,(R Z4440 u103 103),Z691,Z691⟩,⟨(R u26 Z1501 26),(R Z5250 u103 103),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2532 113),Z6738,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,Z7450,Z3467,Z3467⟩⟩,⟨⟨Z922,Z4704,Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5448,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z6851,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3722,Z7650,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,Z7725,(R u65 Z19 65)⟩,⟨Z972,(R (R (R Z4748 u72 72) u76 76) u120 120),Z972,Z972⟩,⟨(R u36 Z1828 36),(R Z5506 u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2806,Z6898,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),(R Z4046 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,(R (R Z4929 u76 76) u103 103),Z1167,Z1167⟩,⟨(R u58 Z2153 58),Z6043,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨Z3117,Z7097,Z3117,Z3117⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4230,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1401,(R Z5085 u120 120),Z1401,Z1401⟩,⟨Z2355,(R (R Z6386 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u63 Z3273 63),(R Z7243 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z720,(R Z4504 u120 120),Z720,Z720⟩,⟨Z1528,Z5297,Z1528,Z1528⟩,⟨(R u113 Z2570 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3543,(R (R Z7512 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,Z7784,(R u1 Z36 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4778 u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5662,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u58 (R u49 Z2920 49) 58),(R (R Z6950 u24 24) u88 88),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4095 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1282 u90 90),(R (R Z4958 u76 76) u103 103),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2188 u122 122),Z6106,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 Z3163 127),Z7133,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,Z4286,Z579,Z579⟩,⟨Z1429,Z5142,Z1429,Z1429⟩,⟨Z2384,Z6551,Z2384,Z2384⟩,⟨Z3375,(R (R Z7308 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z745 79),(R Z4622 u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5352,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R (R Z7536 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3931,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1063,(R Z4808 u72 72),Z1063,Z1063⟩,⟨(R Z2002 u40 40),(R Z5751 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u58 (R u26 Z2984 26) 58),Z7006,(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨(R Z374 u24 24),Z4138,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R (R Z5009 u76 76) u120 120),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨(R Z2240 u111 111),(R Z6190 u82 82),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3223,(R Z7194 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z647 79),Z4344,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,Z5202,Z1482,Z1482⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6714 u82 82),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3439,(R (R Z7405 u24 24) u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4668,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1653 u88 88),(R Z5405 u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2700,Z6827,Z2700,Z2700⟩,⟨Z3680,Z7576,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z141,(R Z4000 u72 72),Z141,Z141⟩,⟨Z1096,(R Z4893 u72 72),Z1096,Z1096⟩,⟨Z2136,(R Z5851 u120 120),Z2136,Z2136⟩,⟨(R u127 Z3062 127),Z7066,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4184,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,Z5061,Z1375,Z1375⟩,⟨(R u112 Z2280 112),Z6263,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u127 Z3248 127),(R Z7216 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z696,Z4450,Z696,Z696⟩,⟨(R u26 Z1505 26),Z5256,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2536 113),Z6744,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,(R (R Z7491 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z940,(R Z4724 u120 120),Z940,Z940⟩,⟨(R u102 Z1755 102),(R Z5456 u103 103),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2755,Z6860,Z2755,Z2755⟩,⟨Z3741,Z7657,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,Z7735,(R u65 Z23 65)⟩,⟨Z980,(R Z4752 u72 72),Z980,Z980⟩,⟨(R u36 Z1838 36),Z5601,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2815 63),(R Z6906 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4054 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R Z4935 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2164,Z6051,Z2164,Z2164⟩,⟨(R Z3121 u122 122),Z7107,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4244 u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1405 26),Z5091,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z6394 u24 24) u88 88),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7251 u82 82),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4512,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1535,(R Z5304 u120 120),Z1535,Z1535⟩,⟨(R u49 Z2597 49),Z6775,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,(R (R Z7519 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,Z7833,(R u1 Z40 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4783 u72 72),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1960 102),Z5707,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2952 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4104 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1287,(R Z4965 u76 76),Z1287,Z1287⟩,⟨Z2209,Z6131,Z2209,Z2209⟩,⟨Z3175,Z7141,Z3175,Z3175⟩⟩,⟨⟨Z588,Z4296,Z588,Z588⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5165 u103 103),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6587,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3392,(R (R Z7315 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),(R Z4630 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5370 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2664 36),(R (R Z6804 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3639,(R (R Z7552 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3973 u72 72) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1074,(R Z4827 u72 72),Z1074,Z1074⟩,⟨Z2107,(R (R Z5820 u103 103) u120 120),Z2107,Z2107⟩,⟨(R u63 Z3025 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4146,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u58 (R u26 Z1308 26) 58),(R (R Z5035 u76 76) u103 103),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨Z2245,(R Z6199 u82 82),Z2245,Z2245⟩,⟨Z3227,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z658 79),Z4362,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1492,Z5210,Z1492,Z1492⟩,⟨(R u49 Z2524 49),Z6721,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,Z7415,Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4676,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1657 u88 88),(R Z5416 u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2707 49),Z6836,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3686,Z7592,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4008 u72 72),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1112,(R Z4905 u76 76),Z1112,Z1112⟩,⟨Z2141,Z5862,Z2141,Z2141⟩,⟨(R u58 Z3074 58),(R (R Z7082 u24 24) u88 88),(R u58 Z3074 58),(R u58 Z3074 58)⟩⟩,⟨⟨Z459,Z4192,Z459,Z459⟩,⟨Z1388,Z5067,Z1388,Z1388⟩,⟨Z2313,Z6319,Z2313,Z2313⟩,⟨(R u127 Z3253 127),(R Z7224 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,Z4464,Z704,Z704⟩,⟨Z1509,Z5263,Z1509,Z1509⟩,⟨(R u113 Z2540 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,(R (R Z7497 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z950,Z4732,Z950,Z950⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨(R Z2776 u38 38),Z6875,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3747,Z7688,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,Z7754,(R u65 Z27 65)⟩,⟨Z990,(R Z4761 u72 72),Z990,Z990⟩,⟨Z1886,Z5607,Z1886,Z1886⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6914 u82 82),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z247,(R Z4070 u76 76),Z247,Z247⟩,⟨Z1181,(R Z4941 u76 76),Z1181,Z1181⟩,⟨Z2175,Z6071,Z2175,Z2175⟩,⟨(R u63 Z3127 63),Z7114,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4252,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1409 26),Z5100,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u112 Z2375 112),Z6430,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,(R Z7255 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),Z4530,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1542,Z5312,Z1542,Z1542⟩,⟨(R u49 Z2610 49),Z6790,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,(R (R Z7526 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R (R Z4796 u72 72) u120 120),Z1032,Z1032⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5733,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2958 113),Z6973,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4116 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u58 (R u26 Z1292 26) 58),(R Z4989 u76 76),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2217,Z6163,Z2217,Z2217⟩,⟨(R u58 Z3194 58),Z7163,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨Z618,Z4308,Z618,Z618⟩,⟨Z1465,Z5177,Z1465,Z1465⟩,⟨(R u102 Z2392 102),Z6615,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3397,Z7343,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z759 15),(R Z4644 u103 103),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1627 u24 24),(R (R Z5394 u103 103) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2682,Z6809,Z2682,Z2682⟩,⟨Z3652,(R (R Z7557 u24 24) u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3978 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1082,(R Z4854 u72 72),Z1082,Z1082⟩,⟨Z2113,(R Z5827 u103 103),Z2113,Z2113⟩,⟨Z3042,(R Z7043 u82 82),Z3042,Z3042⟩⟩,⟨⟨(R u1 Z415 1),Z4164,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,(R Z5041 u76 76),Z1356,Z1356⟩,⟨Z2252,(R Z6211 u82 82),Z2252,Z2252⟩,⟨(R u63 Z3233 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z680,Z4422,Z680,Z680⟩,⟨Z1496,Z5236,Z1496,Z1496⟩,⟨(R u113 Z2528 113),(R Z6731 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3462,Z7424,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4690,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5441,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),Z6844,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3703,Z7646,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4026 u72 72),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4914 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2145,Z5986,Z2145,Z2145⟩,⟨(R u58 Z3087 58),(R (R Z7086 u24 24) u88 88),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨Z472,Z4206,Z472,Z472⟩,⟨Z1393,Z5072,Z1393,Z1393⟩,⟨Z2341,(R (R Z6354 u24 24) u88 88),Z2341,Z2341⟩,⟨(R u127 Z3259 127),(R Z7229 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z710,(R Z4482 u103 103),Z710,Z710⟩,⟨(R u26 Z1513 26),(R Z5285 u103 103),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2545 49),(R Z6754 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3517,(R (R Z7502 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨Z961,(R (R Z4736 u72 72) u76 76),Z961,Z961⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5486 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u102 Z2787 102),(R (R Z6887 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3769,Z7700,Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,Z7718,(R u1 Z8 1)⟩,⟨Z967,(R (R Z4744 u72 72) u76 76),Z967,Z967⟩,⟨(R u36 Z1822 36),Z5492,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2798 102),Z6895,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4040 u72 72) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1142,(R Z4924 u76 76),Z1142,Z1142⟩,⟨(R u58 Z2150 58),Z6031,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨Z3114,(R (R Z7092 u24 24) u88 88),Z3114,Z3114⟩⟩,⟨⟨Z481,(R Z4223 u103 103),Z481,Z481⟩,⟨(R u26 Z1398 26),(R Z5080 u103 103),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2347 u111 111),(R (R Z6363 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3268 63),(R Z7235 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z717,Z4494,Z717,Z717⟩,⟨(R u26 Z1518 26),(R Z5291 u103 103),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z6760 u82 82),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3538,(R (R Z7508 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,Z7763,(R u65 Z32 65)⟩,⟨Z1006,(R Z4773 u72 72),Z1006,Z1006⟩,⟨Z1897,Z5652,Z1897,Z1897⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6947 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4080 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1273,(R Z4951 u76 76),Z1273,Z1273⟩,⟨(R Z2185 u122 122),Z6095,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 Z3153 127),Z7128,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4270,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1414,Z5137,Z1414,Z1414⟩,⟨Z2381,Z6535,Z2381,Z2381⟩,⟨Z3326,(R Z7284 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),Z4546,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1551 u90 90),Z5345,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2632 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,(R (R Z7533 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,(R (R Z4805 u72 72) u103 103),Z1053,Z1053⟩,⟨(R u102 Z1975 102),Z5742,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u58 (R u26 Z2978 26) 58),Z6990,(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R u79 Z340 79),Z4126,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u58 (R u26 Z1298 26) 58),(R (R Z5004 u76 76) u103 103),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨(R Z2236 u111 111),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3213,(R Z7184 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z634 15),Z4326,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,Z5195,Z1479,Z1479⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6695,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3434,(R (R Z7401 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z766 15),Z4656,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1644,(R Z5400 u120 120),Z1644,Z1644⟩,⟨(R Z2697 u100 100),Z6824,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3666,(R (R Z7564 u24 24) u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3988 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1093,(R (R Z4886 u72 72) u120 120),Z1093,Z1093⟩,⟨Z2133,Z5842,Z2133,Z2133⟩,⟨(R u127 Z3056 127),(R Z7049 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4178 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R Z5056 u76 76),Z1369,Z1369⟩,⟨(R u112 Z2269 112),(R Z6226 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u63 Z3241 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z692,Z4442,Z692,Z692⟩,⟨Z1502,Z5251,Z1502,Z1502⟩,⟨(R u113 Z2533 113),Z6739,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,Z7458,Z3488,Z3488⟩⟩,⟨⟨Z925,Z4706,Z925,Z925⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5451 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z6852,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3733,Z7654,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7727,(R u65 Z20 65)⟩,⟨Z973,(R (R Z4749 u72 72) u76 76),Z973,Z973⟩,⟨(R u36 Z1832 36),(R Z5507 u120 120),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u63 Z2808 63),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4048 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,(R Z4930 u76 76),Z1168,Z1168⟩,⟨Z2154,(R (R Z6045 u24 24) u88 88),Z2154,Z2154⟩,⟨(R Z3118 u122 122),Z7098,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z507 u76 76),Z4232,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1402,Z5086,Z1402,Z1402⟩,⟨Z2358,(R (R Z6387 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u127 Z3291 127),(R Z7245 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z721,Z4506,Z721,Z721⟩,⟨Z1529,(R Z5300 u120 120),Z1529,Z1529⟩,⟨(R u113 Z2573 113),Z6768,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3572,(R (R Z7513 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,Z7787,(R u1 Z37 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4779 u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5680 u103 103),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u58 (R u49 Z2921 49) 58),(R (R Z6951 u24 24) u88 88),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4096 u76 76),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1283 u90 90),(R Z4959 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2189,(R (R Z6114 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u127 Z3164 127),Z7134,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z581,Z4288,Z581,Z581⟩,⟨Z1438,(R Z5145 u120 120),Z1438,Z1438⟩,⟨(R u112 (R u102 Z2385 102) 112),Z6555,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨Z3376,(R (R Z7309 u24 24) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z747 79),(R Z4624 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5356,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z6801 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,(R (R Z7537 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,(R Z3943 u103 103),Z88,Z88⟩,⟨Z1070,(R (R Z4810 u72 72) u120 120),Z1070,Z1070⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨(R u58 Z2986 58),Z7023,(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R Z375 u40 40),Z4140,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u58 (R u26 Z1304 26) 58),(R Z5010 u76 76),(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨(R Z2241 u111 111),(R Z6194 u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3224 u122 122),(R Z7196 u82 82),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4350,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1483,(R Z5205 u120 120),Z1483,Z1483⟩,⟨(R u49 Z2510 49),Z6716,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,(R (R Z7407 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z811,Z4670,Z811,Z811⟩,⟨(R Z1654 u88 88),Z5406,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2701 49),Z6829,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3682,Z7578,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z158,(R Z4002 u72 72),Z158,Z158⟩,⟨(R Z1098 u24 24),(R (R Z4902 u72 72) u120 120),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2137,Z5852,Z2137,Z2137⟩,⟨(R u127 Z3063 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4186,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,Z5062,Z1376,Z1376⟩,⟨(R (R Z2292 u76 76) u100 100),Z6287,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3249 127),(R Z7217 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z697,Z4452,Z697,Z697⟩,⟨(R u26 Z1506 26),(R Z5260 u103 103),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2537 113),Z6745,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,(R (R Z7493 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z941,(R Z4726 u120 120),Z941,Z941⟩,⟨(R u102 Z1756 102),Z5457,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2764,Z6870,Z2764,Z2764⟩,⟨Z3742,Z7658,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,Z7736,(R u65 Z24 65)⟩,⟨Z984,(R Z4753 u72 72),Z984,Z984⟩,⟨(R (R u36 Z1843 36) u40 40),Z5602,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u63 Z2826 63),(R Z6907 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4058 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),(R Z4936 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2166,Z6059,Z2166,Z2166⟩,⟨Z3122,Z7108,Z3122,Z3122⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4246,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1406 26),(R Z5094 u103 103),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R Z6395 u24 24) u88 88),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3297 127),(R Z7252 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4522 u103 103),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1536,Z5306,Z1536,Z1536⟩,⟨(R u49 Z2598 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,(R (R Z7520 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,Z7837,(R u1 Z41 1)⟩,⟨Z1023,(R Z4784 u72 72),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5725 u103 103),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2953 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4110 u76 76) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u26 Z1289 26),(R Z4980 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2212,Z6139,Z2212,Z2212⟩,⟨Z3177,Z7142,Z3177,Z3177⟩⟩,⟨⟨Z589,(R Z4302 u120 120),Z589,Z589⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5171 u103 103),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6595,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3393,(R (R Z7316 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z752 79),(R Z4632 u103 103),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5371,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,Z6806,Z2665,Z2665⟩,⟨Z3641,(R (R Z7553 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3974 u72 72) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1075,(R Z4837 u72 72),Z1075,Z1075⟩,⟨Z2108,(R Z5821 u103 103),Z2108,Z2108⟩,⟨(R u63 Z3031 63),(R Z7040 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4158 u103 103),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1341,(R Z5036 u76 76),Z1341,Z1341⟩,⟨Z2246,(R Z6202 u82 82),Z2246,Z2246⟩,⟨(R Z3228 u122 122),(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4363,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1493,(R Z5214 u103 103),Z1493,Z1493⟩,⟨(R u113 Z2525 113),Z6722,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,Z7417,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4682 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1659,Z5417,Z1659,Z1659⟩,⟨(R u49 Z2719 49),Z6839,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3688,Z7600,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4018 u72 72) u103 103),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1122,(R Z4906 u76 76),Z1122,Z1122⟩,⟨(R u58 Z2142 58),(R Z5872 u120 120),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u58 Z3083 58),(R (R Z7083 u24 24) u88 88),(R u58 Z3083 58),(R u58 Z3083 58)⟩⟩,⟨⟨Z463,Z4194,Z463,Z463⟩,⟨Z1389,Z5068,Z1389,Z1389⟩,⟨Z2318,Z6335,Z2318,Z2318⟩,⟨(R u127 Z3254 127),(R Z7225 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z705,Z4466,Z705,Z705⟩,⟨Z1510,(R Z5265 u120 120),Z1510,Z1510⟩,⟨Z2541,(R Z6751 u82 82),Z2541,Z2541⟩,⟨Z3510,(R (R Z7498 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨Z951,(R (R Z4733 u72 72) u76 76),Z951,Z951⟩,⟨(R u36 Z1770 36),Z5463,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2777 u38 38),Z6878,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3756,Z7692,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,Z7755,(R u65 Z28 65)⟩,⟨(R Z992 u24 24),(R Z4767 u72 72),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z1892 u38 38),(R Z5625 u103 103),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2860,(R (R Z6918 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z249,(R Z4072 u76 76),Z249,Z249⟩,⟨Z1235,(R Z4945 u76 76),Z1235,Z1235⟩,⟨Z2177,Z6079,Z2177,Z2177⟩,⟨(R u63 Z3128 63),Z7116,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4254,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1410 26),Z5101,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6435,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3319,(R Z7260 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z732 15),Z4532,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1546,Z5314,Z1546,Z1546⟩,⟨(R u113 Z2621 113),Z6791,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,(R (R Z7527 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R Z4797 u72 72),Z1046,Z1046⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5735 u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2961 u122 122),Z6979,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4118 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1293 26),(R Z4990 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2218,(R Z6170 u82 82),Z2218,Z2218⟩,⟨(R u58 Z3195 58),Z7164,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u15 Z619 15),Z4310,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1469,(R Z5190 u120 120),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6619,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3399,Z7344,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z760 15),(R Z4646 u103 103),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1628 u24 24),(R Z5395 u103 103),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2688,Z6813,Z2688,Z2688⟩,⟨Z3654,(R (R Z7558 u24 24) u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3980 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1083,(R (R Z4856 u72 72) u120 120),Z1083,Z1083⟩,⟨Z2115,(R (R Z5836 u103 103) u120 120),Z2115,Z2115⟩,⟨(R u127 Z3045 127),(R Z7044 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4166,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1357,(R Z5045 u76 76),Z1357,Z1357⟩,⟨(R u36 Z2256 36),(R Z6214 u82 82),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3234 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z688,Z4424,Z688,Z688⟩,⟨Z1497,Z5245,Z1497,Z1497⟩,⟨(R u113 Z2529 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,Z7426,Z3463,Z3463⟩⟩,⟨⟨(R u26 Z875 26),Z4692,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5442,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),Z6845,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3716,Z7647,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4028 u72 72),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R Z1126 u88 88),(R (R Z4918 u76 76) u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u58 Z2146 58),Z5991,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3096,(R (R Z7087 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u26 Z473 26),Z4208,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1394,Z5073,Z1394,Z1394⟩,⟨(R Z2342 u111 111),(R (R Z6355 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3261 127),(R Z7230 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z711,(R Z4484 u103 103),Z711,Z711⟩,⟨Z1514,(R Z5286 u103 103),Z1514,Z1514⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z6755 u82 82),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3524,(R (R Z7503 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨Z963,(R (R Z4738 u72 72) u76 76),Z963,Z963⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5487 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2788,Z6888,Z2788,Z2788⟩,⟨Z3771,Z7701,Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3814,Z7723,(R u1 Z12 1)⟩,⟨Z969,(R (R Z4745 u72 72) u76 76),Z969,Z969⟩,⟨(R u36 Z1826 36),Z5493,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u102 Z2799 102),Z6896,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4042 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R Z4925 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2151,(R Z6034 u82 82),Z2151,Z2151⟩,⟨Z3115,(R (R Z7093 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z492,(R Z4224 u103 103),Z492,Z492⟩,⟨Z1399,Z5081,Z1399,Z1399⟩,⟨Z2348,(R (R Z6366 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u63 Z3269 63),(R Z7238 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z718,Z4496,Z718,Z718⟩,⟨(R u26 Z1519 26),(R Z5295 u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2551 49),(R Z6761 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3540,(R (R Z7509 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,Z7773,(R u65 Z34 65)⟩,⟨Z1016,(R (R Z4776 u72 72) u103 103),Z1016,Z1016⟩,⟨(R Z1923 u103 103),Z5656,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6948 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4090 u76 76) u103 103),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1274,(R Z4954 u76 76),Z1274,Z1274⟩,⟨(R Z2186 u122 122),(R Z6102 u82 82),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u127 Z3154 127),Z7131,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4282 u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1425,(R Z5140 u103 103),Z1425,Z1425⟩,⟨(R u102 Z2382 102),Z6539,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3328,(R Z7287 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z743 79),Z4548,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1552 u90 90),(R Z5349 u120 120),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2633 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,(R (R Z7534 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3895 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1057,(R Z4806 u72 72),Z1057,Z1057⟩,⟨(R Z1998 u40 40),(R Z5744 u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u58 (R u26 Z2981 26) 58),Z6992,(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨(R u79 Z343 79),Z4128,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u58 (R u26 Z1301 26) 58),(R Z5005 u76 76),(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨(R Z2237 u111 111),(R Z6182 u82 82),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3218,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z645 79),(R Z4338 u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,Z5197,Z1480,Z1480⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6703,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3436,(R (R Z7402 u24 24) u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z787 79),(R Z4662 u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1645,Z5401,Z1645,Z1645⟩,⟨(R (R Z2698 u100 100) u120 120),Z6825,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3668,Z7567,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3990 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1094,(R Z4887 u72 72),Z1094,Z1094⟩,⟨Z2134,(R Z5844 u120 120),Z2134,Z2134⟩,⟨(R u127 Z3057 127),(R Z7050 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4180 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z5057,Z1370,Z1370⟩,⟨Z2271,(R Z6227 u82 82),Z2271,Z2271⟩,⟨(R u63 Z3244 63),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z694,Z4444,Z694,Z694⟩,⟨Z1503,Z5252,Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6742,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,(R (R Z7489 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z926,Z4708,Z926,Z926⟩,⟨Z1712,Z5452,Z1712,Z1712⟩,⟨Z2750,Z6853,Z2750,Z2750⟩,⟨Z3735,Z7655,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,Z7730,(R u65 Z21 65)⟩,⟨Z974,(R (R Z4750 u72 72) u76 76),Z974,Z974⟩,⟨(R u36 Z1833 36),Z5508,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2811 63),(R Z6904 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4050 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1171,(R Z4931 u76 76),Z1171,Z1171⟩,⟨(R u58 Z2155 58),(R (R Z6046 u24 24) u88 88),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R Z3119 u122 122),Z7102,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4234,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1403,Z5087,Z1403,Z1403⟩,⟨Z2367,(R (R Z6389 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7246 u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z722,Z4508,Z722,Z722⟩,⟨Z1530,Z5301,Z1530,Z1530⟩,⟨(R (R Z2593 u82 82) u122 122),Z6770,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3575,(R (R Z7517 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,Z7788,(R u1 Z38 1)⟩,⟨(R Z1020 u82 82),(R (R Z4781 u72 72) u120 120),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5688,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2926 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z290,(R Z4098 u76 76),Z290,Z290⟩,⟨(R Z1285 u90 90),(R (R Z4963 u76 76) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2191,Z6118,Z2191,Z2191⟩,⟨(R u127 Z3165 127),Z7139,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z586,Z4290,Z586,Z586⟩,⟨(R (R Z1441 u76 76) u90 90),Z5146,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u112 Z2386 112),Z6563,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,(R (R Z7310 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z748 79),(R Z4626 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5362,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,(R (R Z6802 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3635,(R (R Z7541 u24 24) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3951,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1071,(R Z4811 u72 72),Z1071,Z1071⟩,⟨Z2084,(R Z5817 u103 103),Z2084,Z2084⟩,⟨Z3018,(R Z7037 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4142,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u58 (R u26 Z1306 26) 58),(R Z5011 u76 76),(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨Z2242,(R Z6195 u82 82),Z2242,Z2242⟩,⟨(R Z3225 u122 122),(R Z7197 u82 82),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4358 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,Z5206,Z1490,Z1490⟩,⟨(R u49 Z2514 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,(R (R Z7409 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4672,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1655,(R Z5409 u120 120),Z1655,Z1655⟩,⟨(R u49 Z2705 49),Z6830,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3683,Z7583,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4004 u72 72),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1110,(R Z4903 u72 72),Z1110,Z1110⟩,⟨Z2138,Z5855,Z2138,Z2138⟩,⟨Z3068,Z7069,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),Z4188,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,(R Z5065 u103 103),Z1381,Z1381⟩,⟨Z2295,(R (R Z6294 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3250 127),(R Z7218 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z702,(R Z4458 u120 120),Z702,Z702⟩,⟨(R u26 Z1507 26),Z5261,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2538 113),Z6746,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,(R (R Z7495 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z948,(R Z4728 u120 120),Z948,Z948⟩,⟨(R u102 Z1757 102),Z5458,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2768,Z6871,Z2768,Z2768⟩,⟨Z3745,Z7674,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,Z7737,(R u65 Z25 65)⟩,⟨Z985,(R Z4756 u72 72),Z985,Z985⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z5605 u120 120),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u127 Z2847 127),(R Z6908 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4060 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R Z4937 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2169,Z6063,Z2169,Z2169⟩,⟨(R Z3123 u122 122),Z7112,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z512,Z4248,Z512,Z512⟩,⟨(R u26 Z1407 26),Z5095,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2373 u38 38),Z6410,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7253 u82 82),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4524 u103 103),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1540,(R Z5310 u120 120),Z1540,Z1540⟩,⟨(R u49 Z2608 49),Z6783,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3593,(R (R Z7522 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z7843,(R u1 Z42 1)⟩,⟨Z1025,(R Z4788 u72 72),Z1025,Z1025⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5729 u103 103) u120 120),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2955 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4112 u76 76) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u26 Z1290 26),(R Z4984 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2214,Z6150,Z2214,Z2214⟩,⟨(R u58 Z3182 58),Z7158,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨Z590,(R Z4304 u120 120),Z590,Z590⟩,⟨Z1447,(R Z5175 u120 120),Z1447,Z1447⟩,⟨(R u112 Z2390 112),Z6607,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,(R (R Z7317 u24 24) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4638 u103 103) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5372,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2666 36),Z6807,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3642,(R (R Z7554 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3975 u72 72) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,(R Z4848 u72 72),Z1076,Z1076⟩,⟨Z2110,(R Z5822 u103 103),Z2110,Z2110⟩,⟨(R u63 Z3036 63),(R Z7041 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z406,(R Z4160 u103 103),Z406,Z406⟩,⟨Z1343,(R (R Z5039 u76 76) u120 120),Z1343,Z1343⟩,⟨(R u36 Z2250 36),(R Z6203 u82 82),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3229 u122 122),(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z669,Z4366,Z669,Z669⟩,⟨Z1494,Z5215,Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z6728,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,Z7419,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4684 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),Z6842,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3697,Z7624,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4020 u72 72) u103 103),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4909 u76 76),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2143,(R Z5963 u82 82),Z2143,Z2143⟩,⟨(R u58 Z3085 58),(R (R Z7084 u24 24) u88 88),(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u26 Z465 26),Z4202,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1390,(R Z5070 u120 120),Z1390,Z1390⟩,⟨Z2319,Z6343,Z2319,Z2319⟩,⟨(R u127 Z3256 127),(R Z7227 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z708,Z4468,Z708,Z708⟩,⟨(R u26 Z1511 26),Z5266,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2542 49),(R Z6752 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3512,(R (R Z7499 u24 24) u88 88),Z3512,Z3512⟩⟩,⟨⟨Z952,(R (R Z4734 u72 72) u76 76),Z952,Z952⟩,⟨Z1791,(R Z5481 u103 103),Z1791,Z1791⟩,⟨(R Z2778 u38 38),Z6879,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3763,Z7693,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,Z7756,(R u65 Z29 65)⟩,⟨(R Z996 u24 24),(R Z4768 u72 72),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z1893 u38 38),(R Z5635 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2880 u40 40),(R (R Z6932 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z258,(R Z4074 u76 76),Z258,Z258⟩,⟨(R u26 Z1236 26),(R Z4946 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2180,Z6083,Z2180,Z2180⟩,⟨(R u63 Z3140 63),Z7118,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4262,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1411,Z5127,Z1411,Z1411⟩,⟨(R u112 Z2377 112),Z6495,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3321,(R Z7261 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z735 15),Z4534,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1547 u90 90),Z5325,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2622 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,(R (R Z7528 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1048,(R Z4798 u72 72),Z1048,Z1048⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5736,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u58 Z2971 58),Z6982,(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4120 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u58 (R u26 Z1295 26) 58),(R Z4991 u76 76),(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2223,(R Z6171 u82 82),Z2223,Z2223⟩,⟨(R u58 Z3196 58),Z7167,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u15 Z621 15),Z4312,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1470,(R Z5191 u120 120),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6623,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,(R (R Z7398 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z761 15),(R Z4648 u103 103),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1629,(R Z5396 u103 103),Z1629,Z1629⟩,⟨(R (R Z2694 u100 100) u120 120),Z6819,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3660,(R (R Z7559 u24 24) u88 88),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3982 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1084,(R Z4858 u72 72),Z1084,Z1084⟩,⟨Z2125,(R Z5837 u103 103),Z2125,Z2125⟩,⟨(R u127 Z3049 127),(R Z7045 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4168,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1361,(R Z5046 u76 76),Z1361,Z1361⟩,⟨(R u36 Z2257 36),(R Z6215 u82 82),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3235 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z689,Z4426,Z689,Z689⟩,⟨Z1499,Z5246,Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6735,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3464,Z7442,Z3464,Z3464⟩⟩,⟨⟨Z887,(R Z4698 u120 120),Z887,Z887⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5443,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),Z6848,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3718,Z7648,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z4030 u72 72),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4919 u76 76),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2147,Z5999,Z2147,Z2147⟩,⟨Z3105,(R (R Z7089 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z474,Z4210,Z474,Z474⟩,⟨(R u26 Z1395 26),Z5075,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2343 u111 111),(R (R Z6358 u24 24) u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7232 u82 82),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z714,Z4486,Z714,Z714⟩,⟨Z1515,(R Z5287 u103 103),Z1515,Z1515⟩,⟨(R u49 Z2547 49),(R Z6756 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3525,(R (R Z7504 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨Z964,(R (R Z4739 u72 72) u76 76),Z964,Z964⟩,⟨(R Z1817 u103 103),Z5488,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u102 Z2789 102),Z6889,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3773,Z7702,Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29571 ok29571)
