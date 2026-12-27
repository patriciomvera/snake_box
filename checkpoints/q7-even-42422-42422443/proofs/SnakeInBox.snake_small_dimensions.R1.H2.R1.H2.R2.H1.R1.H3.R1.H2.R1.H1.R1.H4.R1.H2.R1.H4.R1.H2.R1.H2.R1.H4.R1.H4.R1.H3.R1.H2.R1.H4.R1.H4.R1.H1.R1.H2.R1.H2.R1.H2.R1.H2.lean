import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s24646 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112163273506840) (lf 90117) (lf 90117)) (node (lf 1368201) (lf 9150422813661565763608) (lf 1368201) (lf 1368201)) (node (lf 1613973) (lf 1044943972181205062) (lf 1613973) (lf 1613973)) (lf 1007711)) (node (node (lf 1006739467) (lf 900818892459933748) (lf 1006739467) (lf 1006739467)) (node (lf 101717107957927) (lf 1008906378532012078) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206689) (lf 91269397528596) (lf 15101206689) (lf 15101206689)) (lf 3391773)) (node (node (lf 12147925139) (lf 123158993854560) (lf 12147925139) (lf 12147925139)) (node (lf 1663171) (lf 1135019268498227254) (lf 1663171) (lf 1663171)) (node (lf 15638241481) (lf 115462009143366) (lf 15638241481) (lf 15638241481)) (lf 3440975)) (node (node (lf 15944730714125) (lf 1116991671687872528) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410416455883) (lf 9932890132) (lf 120410416455883) (lf 120410416455883)) (lf 2023543) (lf 3506557))) (node (node (node (lf 1335435) (lf 819744752848519196) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 8265105198911463276568) (lf 1466419) (lf 1466419)) (node (lf 15101255833) (lf 7248535644) (lf 15101255833) (lf 15101255833)) (lf 2023615)) (node (node (lf 3154255887) (lf 1135014320561684532) (lf 3154255887) (lf 3154255887)) (node (lf 8120639543) (lf 136353133035566) (lf 8120639543) (lf 8120639543)) (node (lf 1892547) (lf 107763280150566) (lf 1892547) (lf 1892547)) (lf 3309867)) (node (node (lf 12282175639) (lf 1135024766928781398) (lf 12282175639) (lf 12282175639)) (node (lf 98531217821735768226848834) (lf 8265069196502723313736) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 909359) (lf 127557442535506) (lf 909359) (lf 909359)) (lf 3244381)) (node (node (lf 188431) (lf 963883575726948368) (lf 188431) (lf 188431)) (node (lf 13960323274) (lf 14966784056) (lf 13960323274) (lf 13960323274)) (lf 16577781943) (lf 119857706909763))) (node (node (node (lf 1105927) (lf 1134996726765027356) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 918833290499489820) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694811) (lf 134149546344456) (lf 67626072694811) (lf 67626072694811)) (lf 3318163)) (node (node (lf 1204243) (lf 900822190994817082) (lf 1204243) (lf 1204243)) (node (lf 1116994424628740248) (lf 9150404814656219037748) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15638241477) (lf 753706) (lf 15638241477) (lf 15638241477)) (lf 3391803)) (node (node (lf 10330428900450345598984) (lf 83565970915344) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 57729259987013) (lf 1135024767532761174) (lf 57729259987013) (lf 57729259987013)) (node (lf 7718199347) (lf 134154378182698) (lf 7718199347) (lf 7718199347)) (lf 3342691)) (node (node (lf 1564815) (lf 7600761203478323494936) (lf 1564815) (lf 1564815)) (node (lf 113813078204559) (lf 1826908) (lf 113813078204559) (lf 113813078204559)) (lf 17249018041) (lf 107214597963792))) (node (node (node (lf 13356032135) (lf 119857706909742) (lf 13356032135) (lf 13356032135)) (node (lf 12416622771) (lf 1135019266753396764) (lf 12416622771) (lf 12416622771)) (node (lf 1567320846287716380) (lf 9932275724) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3440913)) (node (node (lf 7748434236364146507923) (lf 981894680869027912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2072733) (lf 9150512901047276126260) (lf 2072733) (lf 2072733)) (node (lf 16577781959) (lf 111063023042616) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 6107144219) (lf 981870486713761808) (lf 6107144219) (lf 6107144219)) (node (lf 14027399365) (lf 9298276029010826690656) (lf 14027399365) (lf 14027399365)) (node (lf 13724936103172250681396) (lf 1044949476047650886) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3539313)) (node (node (lf 123156108116120) (lf 6715425574329711493144) (lf 123156108116120) (lf 123156108116120)) (node (lf 1728595) (lf 891817741928415288) (lf 1728595) (lf 1728595)) (lf 16846315707) (lf 136352529055760)))) (node (node (node (node (lf 155659) (lf 981874339165716504) (lf 155659) (lf 155659)) (node (lf 1908921) (lf 8265042148516679974936) (lf 1908921) (lf 1908921)) (node (lf 1761367) (lf 945866978798223434) (lf 1761367) (lf 1761367)) (lf 1720442135784570974)) (node (node (lf 2885804043) (lf 927840490224205876) (lf 2885804043) (lf 2885804043)) (node (lf 100617327796375) (lf 1008908577555300398) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 107762072190996) (lf 942181) (lf 942181)) (lf 3408159)) (node (node (lf 10537312389) (lf 138552156643452) (lf 10537312389) (lf 10537312389)) (node (lf 1459205866317692932) (lf 918844287629197370) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7315742795) (lf 134153707094086) (lf 7315742795) (lf 7315742795)) (lf 3227987)) (node (node (lf 10478164982626875818004) (lf 1135007169977434128) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 120410282221707) (lf 891817739512496148) (lf 120410282221707) (lf 120410282221707)) (lf 8121147447) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 900827138327379996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32439150206995) (lf 9150593950447406153752) (lf 32439150206995) (lf 32439150206995)) (node (lf 1843401) (lf 91268592222216) (lf 1843401) (lf 1843401)) (lf 17249050873)) (node (node (lf 3154239495) (lf 900827140072210486) (lf 3154239495) (lf 3154239495)) (node (lf 66524279119897) (lf 1117005965339246638) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925283) (lf 115459861659686) (lf 1925283) (lf 1925283)) (lf 3506479)) (node (node (lf 14429642887) (lf 1117012567442522202) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821735768159698950) (lf 8265123239698251857992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407344877774) (lf 884828) (lf 131407344877774) (lf 131407344877774)) (lf 3375457)) (node (node (lf 1319067) (lf 1117010363385823248) (lf 1319067) (lf 1319067)) (node (lf 61028197523471) (lf 13289119814) (lf 61028197523471) (lf 61028197523471)) (lf 66528306077753) (lf 138549404860483))) (node (node (node (lf 4764803079) (lf 100066497314862) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 9150404801462079504412) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003407790235) (lf 828737104401334280) (lf 138003407790235) (lf 138003407790235)) (lf 3211529)) (node (node (lf 5570207763) (lf 981886984287633466) (lf 5570207763) (lf 5570207763)) (node (lf 67623924883483) (lf 7600959377255090946100) (lf 67623924883483) (lf 67623924883483)) (node (lf 7449944167) (lf 101167015591986) (lf 7449944167) (lf 7449944167)) (lf 3375425)) (node (node (lf 10268893321) (lf 900803493189845008) (lf 10268893321) (lf 10268893321)) (node (lf 1477237857281687620) (lf 1117015866581385312) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16577880275) (lf 882806689282687032) (lf 16577880275) (lf 16577880275)) (lf 3178861)) (node (node (lf 2214830097) (lf 9297861658262689251352) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092566125297806) (lf 884831) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8389615731) (lf 109964249595920))) (node (node (node (lf 40133852209159) (lf 123158389325870) (lf 40133852209159) (lf 40133852209159)) (node (lf 134702322573461) (lf 8265123215508996046876) (lf 134702322573461) (lf 134702322573461)) (node (lf 778331) (lf 12348489740) (lf 778331) (lf 778331)) (lf 3391763)) (node (node (lf 29139004465171) (lf 1008916280780783688) (lf 29139004465171) (lf 29139004465171)) (node (lf 21475295264) (lf 9150593965840568942644) (lf 21475295264) (lf 21475295264)) (node (lf 1908841) (lf 127555697705016) (lf 1908841) (lf 1908841)) (lf 3293511)) (node (node (lf 6107389979) (lf 102258474074128) (lf 6107389979) (lf 6107389979)) (node (lf 13490495625) (lf 14966390792) (lf 13490495625) (lf 13490495625)) (node (lf 139104933028083) (lf 127557308350568) (lf 139104933028083) (lf 139104933028083)) (lf 3252619)) (node (node (lf 417827) (lf 7896017195049270280216) (lf 417827) (lf 417827)) (node (lf 12470404365078690807826) (lf 101161445851192) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 9298289549712696230074) (lf 138551552344080)))) (node (node (node (node (lf 1204357) (lf 1116982327987077144) (lf 1204357) (lf 1204357)) (node (lf 32438747488267) (lf 981896879154085912) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804116066455) (lf 122609641062482) (lf 135804116066455) (lf 135804116066455)) (lf 2105567)) (node (node (lf 13624369291) (lf 981891933230809140) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925142) (lf 963880277192015918) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106994141370981130044981282) (lf 115458653700116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407)) (node (node (lf 1237015) (lf 1135020368882270286) (lf 1237015) (lf 1237015)) (node (lf 13758963909) (lf 1135019268766662714) (lf 13758963909) (lf 13758963909)) (node (lf 16846250187) (lf 13556875338) (lf 16846250187) (lf 16846250187)) (lf 3359063)) (node (node (lf 87971467575444) (lf 1008916274136809488) (lf 87971467575444) (lf 87971467575444)) (node (lf 8043708269824413548682) (lf 81371108990996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7986798647) (lf 13086515216))) (node (node (node (lf 4630585349) (lf 927848736091652124) (lf 4630585349) (lf 4630585349)) (node (lf 63225878470707) (lf 112160655392796) (lf 63225878470707) (lf 63225878470707)) (node (lf 1646745) (lf 107761266884616) (lf 1646745) (lf 1646745)) (lf 3162371)) (node (node (lf 13892706439) (lf 981884785264377910) (lf 13892706439) (lf 13892706439)) (node (lf 101717107974297) (lf 1008926169741606958) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876069) (lf 134151559610406) (lf 1876069) (lf 1876069)) (lf 3424565)) (node (node (lf 31337759301641) (lf 1117015865977405536) (lf 31337759301641) (lf 31337759301641)) (node (lf 118211393151111) (lf 9298167929425630068808) (lf 118211393151111) (lf 118211393151111)) (node (lf 24696946792) (lf 16375513196) (lf 24696946792) (lf 24696946792)) (lf 3490145)) (node (node (lf 1826977) (lf 1117015860944044048) (lf 1826977) (lf 1826977)) (node (lf 100949364644899552838074382) (lf 14966931530) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1693419988130267192) (lf 107212584452112))) (node (node (node (lf 9597689991) (lf 109962102112302) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579221) (lf 8043681221830785957916) (lf 31339638579221) (lf 31339638579221)) (node (lf 1126021967331803290) (lf 7453376393276635529224) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326217)) (node (node (lf 82814444134824463330082835) (lf 1116999922454822970) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16845856947) (lf 9150485879449511854132) (lf 16845856947) (lf 16845856947)) (node (lf 7986798631) (lf 13960101938) (lf 7986798631) (lf 7986798631)) (lf 3506497)) (node (node (lf 12416393365) (lf 1008889885857349648) (lf 12416393365) (lf 12416393365)) (node (lf 114912455614661) (lf 9298122896727891165262) (lf 114912455614661) (lf 114912455614661)) (node (lf 16309182643) (lf 7453376426261984362564) (lf 16309182643) (lf 16309182643)) (lf 3309933)) (node (node (lf 270361) (lf 900803493190025240) (lf 270361) (lf 270361)) (node (lf 123709085573325) (lf 16376389748) (lf 123709085573325) (lf 123709085573325)) (lf 8255332411) (lf 117658683621392))) (node (node (node (lf 40133852274697) (lf 136352529055790) (lf 40133852274697) (lf 40133852274697)) (node (lf 1098979476296319124) (lf 9298275991627431346204) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827035) (lf 1703948) (lf 1827035) (lf 1827035)) (lf 3293461)) (node (node (lf 83417800140907063963435012) (lf 1135017068199903304) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 21475295264) (lf 7896107283534492270646) (lf 21475295264) (lf 21475295264)) (node (lf 7047258185) (lf 13960249412) (lf 7047258185) (lf 7047258185)) (lf 3162443)) (node (node (lf 14698127515) (lf 123151745138704) (lf 14698127515) (lf 14698127515)) (node (lf 15638012041) (lf 909832137216704520) (lf 15638012041) (lf 15638012041)) (lf 16980582645) (lf 3473785)) (node (node (lf 56628540203047) (lf 7379517368183718068248) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430134419) (lf 1004418178778546244) (lf 14430134419) (lf 14430134419)) (lf 1711436586065756268) (lf 878300893584719896)))) (node (node (node (node (lf 1204359) (lf 89620667023388) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 7896134288639582126104) (lf 25841409253391) (lf 25841409253391)) (node (lf 2040023) (lf 1044950569250971730) (lf 2040023) (lf 2040023)) (lf 2056415)) (node (node (lf 1206973497100812292) (lf 1008913530995081268) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3825655861) (lf 1135017065582231598) (lf 3825655861) (lf 3825655861)) (node (lf 1876163) (lf 134150351650836) (lf 1876163) (lf 1876163)) (lf 3326247)) (node (node (lf 5838675991) (lf 1008923977362178134) (lf 5838675991) (lf 5838675991)) (node (lf 13758931077) (lf 981896882375311432) (lf 13758931077) (lf 13758931077)) (node (lf 1639378441399517284) (lf 15570960488) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3539287)) (node (node (lf 778273) (lf 119860458373136) (lf 778273) (lf 778273)) (node (lf 114912724082885) (lf 1826858) (lf 114912724082885) (lf 114912724082885)) (lf 16712130743) (lf 107214463729699))) (node (node (node (lf 10000343173) (lf 1008895937198424092) (lf 10000343173) (lf 10000343173)) (node (lf 102816619602099) (lf 1008892084880785436) (lf 102816619602099) (lf 102816619602099)) (node (lf 16711950489) (lf 115457848393736) (lf 16711950489) (lf 16711950489)) (lf 3227907)) (node (node (lf 1224988445433233416) (lf 1116992774085738550) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136901614297241) (lf 1135043453861691438) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852630117) (lf 13288128554) (lf 7852630117) (lf 7852630117)) (lf 3522871)) (node (node (lf 84626873552489231146975240) (lf 1135043456478969976) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486430125394151096454) (lf 1135020369486250062) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852679219) (lf 891820483057057834) (lf 7852679219) (lf 7852679219)) (lf 3195235)) (node (node (lf 1826971) (lf 6641530511643681980440) (lf 1826971) (lf 1826971)) (node (lf 131405666967751) (lf 14094426194) (lf 131405666967751) (lf 131405666967751)) (lf 17249018101) (lf 13086605328))) (node (node (node (lf 11208351879) (lf 13691543598) (lf 11208351879) (lf 11208351879)) (node (lf 1387139475112869908) (lf 963882480913006620) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 68725718605853) (lf 1044949471886901256) (lf 68725718605853) (lf 68725718605853)) (lf 3260685)) (node (node (lf 12013723795) (lf 927851485340483656) (lf 12013723795) (lf 12013723795)) (node (lf 2072763) (lf 981896881033134132) (lf 2072763) (lf 2072763)) (node (lf 15638257863) (lf 11946262578) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 6789122479188201341064) (lf 810733698323546128) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14027399367) (lf 8265123247394833252438) (lf 14027399367) (lf 14027399367)) (node (lf 68727597867061) (lf 1044949475913433156) (lf 68727597867061) (lf 68727597867061)) (lf 3441009)) (node (node (lf 794657) (lf 981868287690653720) (lf 794657) (lf 794657)) (node (lf 114912791199944) (lf 1004410480989077554) (lf 114912791199944) (lf 114912791199944)) (lf 16980599019) (lf 123151745048592))) (node (node (node (lf 10268778629) (lf 878301994975412276) (lf 10268778629) (lf 10268778629)) (node (lf 65424633258023) (lf 963869282075574318) (lf 65424633258023) (lf 65424633258023)) (node (lf 1585320401457348640) (lf 884748) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3473689)) (node (node (lf 10182836931262867980292) (lf 117661435715670) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 614467) (lf 963882482657837110) (lf 614467) (lf 614467)) (node (lf 16712016103) (lf 13154222148) (lf 16712016103) (lf 16712016103)) (lf 3293515)) (node (node (lf 14698111115) (lf 900818886352863248) (lf 14698111115) (lf 14698111115)) (node (lf 12175328519692063694914) (lf 778252) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16980549861) (lf 3219847)) (node (node (lf 12282290311) (lf 9150404799263056248856) (lf 12282290311) (lf 12282290311)) (node (lf 2007251) (lf 945864786217418822) (lf 2007251) (lf 2007251)) (lf 17249050869) (lf 878304192119652376))))) (node (node (node (node (node (lf 155653) (lf 927831143637172248) (lf 155653) (lf 155653)) (node (lf 1908903) (lf 918844285347495960) (lf 1908903) (lf 1908903)) (node (lf 2007189) (lf 108858899685446) (lf 2007189) (lf 2007189)) (lf 974959)) (node (node (lf 1812045835) (lf 900818886352986164) (lf 1812045835) (lf 1812045835)) (node (lf 101717107957911) (lf 1116992771199516718) (lf 101717107957911) (lf 101717107957911)) (node (lf 17248821409) (lf 9932455956) (lf 17248821409) (lf 17248821409)) (lf 3490077)) (node (node (lf 10537345173) (lf 123158993305667) (lf 10537345173) (lf 10537345173)) (node (lf 1728707) (lf 9150512902146787754038) (lf 1728707) (lf 1728707)) (node (lf 16712016073) (lf 13288308806) (lf 16712016073) (lf 16712016073)) (lf 3457359)) (node (node (lf 18143888187405) (lf 1135006070465789968) (lf 18143888187405) (lf 18143888187405)) (node (lf 129206509478091) (lf 14966489108) (lf 129206509478091) (lf 129206509478091)) (lf 8121147507) (lf 3539325))) (node (node (node (lf 1597579) (lf 878301993364799516) (lf 1597579) (lf 1597579)) (node (lf 32439284441139) (lf 9150548914451132366872) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711868617) (lf 127550597431391) (lf 16711868617) (lf 16711868617)) (lf 1958111)) (node (node (lf 5301739535) (lf 837769597188259894) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136281) (lf 138552156323886) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892515) (lf 108862791794726) (lf 1892515) (lf 1892515)) (lf 3326251)) (node (node (lf 12282159251) (lf 1008926174237950042) (lf 12282159251) (lf 12282159251)) (node (lf 98530627489893313900199942) (lf 9150512912042392404040) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449731119) (lf 14093746258) (lf 7449731119) (lf 7449731119)) (lf 3277149)) (node (node (lf 778263) (lf 1008919572671741968) (lf 778263) (lf 778263)) (node (lf 13758972100) (lf 13154902084) (lf 13758972100) (lf 13758972100)) (lf 16577650871) (lf 123156241842243))) (node (node (node (lf 1006706695) (lf 1135014318951071772) (lf 1006706695) (lf 1006706695)) (node (lf 133602945163411) (lf 9150395794262824747036) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 882780298319052808) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326211)) (node (node (lf 1543675923) (lf 900827140340645946) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 7379535397975390371892) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 15570108458) (lf 16443547845) (lf 16443547845)) (lf 3440955)) (node (node (lf 10330428900450345582600) (lf 810731499300257808) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 40136939708425) (lf 1008926176989413466) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577896691) (lf 828760194145517618) (lf 16577896691) (lf 16577896691)) (lf 3178857)) (node (node (lf 8191210140627507527822) (lf 8043483061248158040088) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532684431) (lf 15570821224) (lf 131405532684431) (lf 131405532684431)) (lf 16712016057) (lf 102265520603152))) (node (node (node (lf 7305658333200028598407) (lf 123151745138723) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025331) (lf 8265069172313467502620) (lf 134702591025331) (lf 134702591025331)) (node (lf 1567320846489067548) (lf 11140382732) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3457297)) (node (node (lf 1220629) (lf 981894683016511560) (lf 1220629) (lf 1220629)) (node (lf 138550948823196) (lf 9298086853637220974644) (lf 138550948823196) (lf 138550948823196)) (node (lf 16577781927) (lf 13960151096) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 3959644179) (lf 1008892084880637968) (lf 3959644179) (lf 3959644179)) (node (lf 128107132035269) (lf 1564767) (lf 128107132035269) (lf 128107132035269)) (node (lf 13724918087124272316468) (lf 1044943972181180486) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3178869)) (node (node (lf 1335331) (lf 7379508360984463310872) (lf 1335331) (lf 1335331)) (node (lf 50033618214931) (lf 1004411580903374904) (lf 50033618214931) (lf 50033618214931)) (lf 16846250203) (lf 138546786885648)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981891931351760920) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908873) (lf 9150485864056349065240) (lf 1908873) (lf 1908873)) (node (lf 12618104422856248672278) (lf 111057050501194) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2105595)) (node (node (lf 2885902347) (lf 927848737702264884) (lf 2885902347) (lf 2885902347)) (node (lf 135801968418983) (lf 1116994970222805038) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 108861583835156) (lf 876647) (lf 876647)) (lf 3440927)) (node (node (lf 12147990677) (lf 981897979403911246) (lf 12147990677) (lf 12147990677)) (node (lf 11953940559313576148996) (lf 8043681238323460374586) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742763) (lf 115462277578826) (lf 7315742763) (lf 7315742763)) (lf 3277139)) (node (node (lf 10478164982626875817996) (lf 963872580610506768) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 129206375243915) (lf 891794096455729172) (lf 129206375243915) (lf 129206375243915)) (lf 7986896983) (lf 3441023))) (node (node (node (lf 1089541) (lf 112161126055964) (lf 1089541) (lf 1089541)) (node (lf 63225878454323) (lf 9298167903037351002136) (lf 63225878454323) (lf 63225878454323)) (node (lf 2040033) (lf 9127149576) (lf 2040033) (lf 2040033)) (lf 17249050849)) (node (node (lf 5301723143) (lf 112162401181750) (lf 5301723143) (lf 5301723143)) (node (lf 8120639513) (lf 1008923970718318638) (lf 8120639513) (lf 8120639513)) (node (lf 1990851) (lf 11140825126) (lf 1990851) (lf 1990851)) (lf 3162419)) (node (node (lf 14429905047) (lf 1135026963804553306) (lf 14429905047) (lf 14429905047)) (node (lf 118211393167559) (lf 9150566955237920948296) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449976937) (lf 16375513180) (lf 7449976937) (lf 7449976937)) (lf 3408225)) (node (node (lf 1319063) (lf 1135024762163740688) (lf 1319063) (lf 1319063)) (node (lf 12322848423038629232654) (lf 14966898758) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1693419988264583272) (lf 83565232717840))) (node (node (node (lf 2617368583) (lf 107214597963822) (lf 2617368583) (lf 2617368583)) (node (lf 8929061900174174208146) (lf 918844285615931420) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1126021967331868874) (lf 7305793433487435923464) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3227913)) (node (node (lf 5570224147) (lf 1008908582051905594) (lf 5570224147) (lf 5570224147)) (node (lf 1414197357163462682) (lf 7896107282434980642868) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 7047274567) (lf 107764085456946) (lf 7047274567) (lf 7047274567)) (lf 3408193)) (node (node (lf 12416393367) (lf 112160386777104) (lf 12416393367) (lf 12416393367)) (node (lf 1477220814650114056) (lf 1135030265090900064) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16577880243) (lf 891813887463702584) (lf 16577880243) (lf 16577880243)) (lf 3195245)) (node (node (lf 270365) (lf 810731499300438040) (lf 270365) (lf 270365)) (node (lf 8781650092566125265038) (lf 1826924) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8389615723) (lf 13691543568))) (node (node (node (lf 13745036271621) (lf 136347495284771) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416622741) (lf 9150566931048665137180) (lf 12416622741) (lf 12416622741)) (node (lf 778327) (lf 13153894412) (lf 778327) (lf 778327)) (lf 3178773)) (node (node (lf 15944596496389) (lf 1117002669690388552) (lf 15944596496389) (lf 15944596496389)) (node (lf 2621496) (lf 9298276004821570879540) (lf 2621496) (lf 2621496)) (node (lf 8121032807) (lf 12348915768) (lf 8121032807) (lf 8121032807)) (lf 3375433)) (node (node (lf 85232590957988797898440714) (lf 109955994992656) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15638077641) (lf 1004400582565707784) (lf 15638077641) (lf 15638077641)) (node (lf 16712114419) (lf 1099005866386817128) (lf 16712114419) (lf 16712114419)) (lf 3375481)) (node (node (lf 1368227) (lf 8264952076524132401176) (lf 1368227) (lf 1368227)) (node (lf 12470512451469747699730) (lf 1044940129259290680) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2072701) (lf 878287699444989976)))) (node (node (node (node (lf 1335429) (lf 1116999920173121560) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 1008918476918358040) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798001593970114710) (lf 13960208476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105535)) (node (node (lf 111061010333835) (lf 1008905279020367907) (lf 111061010333835) (lf 111061010333835)) (node (lf 9076653869361651826838) (lf 981894675969933358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 9932865556) (lf 1892581) (lf 1892581)) (lf 3211559)) (node (node (lf 1677910035) (lf 981902377450422358) (lf 1677910035) (lf 1677910035)) (node (lf 15369576645) (lf 8265069188806141919290) (lf 15369576645) (lf 15369576645)) (node (lf 137454927306954) (lf 134153975529546) (lf 137454927306954) (lf 137454927306954)) (lf 3424599)) (node (node (lf 270363) (lf 1117002666804314128) (lf 270363) (lf 270363)) (node (lf 8634004080183119200394) (lf 12819152934) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7986667575) (lf 10939293712))) (node (node (node (lf 1409392645) (lf 963877533110681628) (lf 1409392645) (lf 1409392645)) (node (lf 63225878437907) (lf 927827290380156956) (lf 63225878437907) (lf 63225878437907)) (node (lf 2039961) (lf 108860778528776) (lf 2039961) (lf 2039961)) (lf 3187075)) (node (node (lf 113259295359110) (lf 981891933365026870) (lf 113259295359110) (lf 113259295359110)) (node (lf 136901614297269) (lf 1117012562409111598) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315726437) (lf 11945787434) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 18143619751945) (lf 1135030262339436640) (lf 18143619751945) (lf 18143619751945)) (node (lf 127007486173319) (lf 9298276015816687157320) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990771) (lf 936857585284857894) (lf 1990771) (lf 1990771)) (lf 3514795)) (node (node (lf 1269911) (lf 1135030259721961488) (lf 1269911) (lf 1269911)) (node (lf 114912858300615) (lf 1704127) (lf 114912858300615) (lf 114912858300615)) (lf 16712130805) (lf 89620666875920))) (node (node (node (lf 10134560903) (lf 109955995164718) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864371) (lf 8265042150715703230492) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956382669815962) (lf 936857583271591944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178765)) (node (node (lf 10134659219) (lf 1135009371618508858) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078618) (lf 9298059832039456702516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6912794663) (lf 115460666966066) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 10805780617) (lf 1116976278524854288) (lf 10805780617) (lf 10805780617)) (node (lf 13490512069) (lf 8265123242996786741326) (lf 13490512069) (lf 13490512069)) (node (lf 2007157) (lf 936857587298123844) (lf 2007157) (lf 2007157)) (lf 3342701)) (node (node (lf 6509830169) (lf 112160386957336) (lf 6509830169) (lf 6509830169)) (node (lf 123709085573321) (lf 1004403883113906214) (lf 123709085573321) (lf 123709085573321)) (lf 8255266875) (lf 117660831105040))) (node (node (node (lf 9740205138888510980100) (lf 138549404860462) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499191) (lf 900818886352863278) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 14093533196) (lf 1827031) (lf 1827031)) (lf 3326229)) (node (node (lf 10182728842672787832836) (lf 1135017065582231619) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1597507) (lf 8265042165009354391606) (lf 1597507) (lf 1597507)) (node (lf 8121032777) (lf 115461874925636) (lf 8121032777) (lf 8121032777)) (lf 3195211)) (node (node (lf 12550627475) (lf 136347495284752) (lf 12550627475) (lf 12550627475)) (node (lf 8560226109437932765320) (lf 945830694914506760) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16712114405) (lf 3506553)) (node (node (lf 56628540137479) (lf 918834389742698520) (lf 56628540137479) (lf 56628540137479)) (node (lf 16309248211) (lf 1044942872669577284) (lf 16309248211) (lf 16309248211)) (lf 1711436586065756252) (lf 819744752580083736)))) (node (node (node (node (lf 1335431) (lf 107212853067804) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 8265069170114444247064) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761433) (lf 115455969452114) (lf 1761433) (lf 1761433)) (lf 2056383)) (node (node (lf 1206980094170578948) (lf 1116991671687872547) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339772813337) (lf 117661435084846) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876131) (lf 936849887495389204) (lf 1876131) (lf 1876131)) (lf 3162411)) (node (node (lf 5838921751) (lf 1117010366271782998) (lf 5838921751) (lf 5838921751)) (node (lf 8412634141899923931268) (lf 1008918480139583560) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909419) (lf 1704044) (lf 909419) (lf 909419)) (lf 3391835)) (node (node (lf 221207) (lf 123158993305616) (lf 221207) (lf 221207)) (node (lf 114362968260804) (lf 12819251250) (lf 114362968260804) (lf 114362968260804)) (lf 16577880279) (lf 100066497421366))) (node (node (node (lf 13221568645) (lf 1008913529384468508) (lf 13221568645) (lf 13221568645)) (node (lf 100617462112403) (lf 1116978477548290076) (lf 100617462112403) (lf 100617462112403)) (node (lf 1117015867253129368) (lf 9127559176) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3260675)) (node (node (lf 1224996691971784716) (lf 1116999922186387510) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12416622745) (lf 7379517383576880857140) (lf 12416622745) (lf 12416622745)) (node (lf 7315693637) (lf 13556596778) (lf 7315693637) (lf 7315693637)) (lf 3178809)) (node (node (lf 10330320810210796666888) (lf 1135043453861691459) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8486466154191170060422) (lf 981902380201885782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986896979) (lf 1044942872669356074) (lf 7986896979) (lf 7986896979)) (lf 3228003)) (node (node (lf 1237135) (lf 6715317487938654404632) (lf 1237135) (lf 1237135)) (node (lf 114912858267791) (lf 14966997074) (lf 114912858267791) (lf 114912858267791)) (lf 16712114409) (lf 98966985670672))) (node (node (node (lf 13355835527) (lf 113260637044782) (lf 13355835527) (lf 13355835527)) (node (lf 1387172460663054386) (lf 981896879422521372) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 68725987057693) (lf 8560235080896750436360) (lf 68725987057693) (lf 68725987057693)) (lf 3293453)) (node (node (lf 12013756563) (lf 963880282359513160) (lf 12013756563) (lf 12013756563)) (node (lf 16980074653) (lf 1008918478797406260) (lf 16980074653) (lf 16980074653)) (node (lf 15638257831) (lf 134152364916786) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 1269787) (lf 900805692213133328) (lf 1269787) (lf 1269787)) (node (lf 128107132035271) (lf 9298167937122211463254) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528306044981) (lf 1044942872669552708) (lf 66528306044981) (lf 66528306044981)) (lf 3457393)) (node (node (lf 10805813401) (lf 1008889885857529880) (lf 10805813401) (lf 10805813401)) (node (lf 123159329751244) (lf 122609506598962) (lf 123159329751244) (lf 123159329751244)) (lf 16980599003) (lf 123156241842192))) (node (node (node (lf 13490135177) (lf 837768497676632116) (lf 13490135177) (lf 13490135177)) (node (lf 65424633159703) (lf 1008905279020367918) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401457348640) (lf 16375513100) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3490073)) (node (node (lf 10182836931263069331460) (lf 117661435977814) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 680003) (lf 981896881167351862) (lf 680003) (lf 680003)) (node (lf 15638257865) (lf 134153572876356) (lf 15638257865) (lf 15638257865)) (lf 3342667)) (node (node (lf 14698373275) (lf 112162266054672) (lf 14698373275) (lf 14698373275)) (node (lf 12175256455500754599946) (lf 1826828) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16980549813) (lf 3375485)) (node (node (lf 15503646887) (lf 7379535382582227583000) (lf 15503646887) (lf 15503646887)) (node (lf 1728661) (lf 945864779774967878) (lf 1728661) (lf 1728661)) (lf 140754468946164) (lf 900809545872900120))))) (node (node (node (node (node (lf 286725) (lf 963859940656201752) (lf 286725) (lf 286725)) (node (lf 15637733513) (lf 7600959361861928157208) (lf 15637733513) (lf 15637733513)) (node (lf 16443285653) (lf 1099000917913403462) (lf 16443285653) (lf 16443285653)) (lf 974943)) (node (node (lf 2885787659) (lf 900827139937992756) (lf 2885787659) (lf 2885787659)) (node (lf 135802102669491) (lf 900822184887795758) (lf 135802102669491) (lf 135802102669491)) (node (lf 1153045214564843680) (lf 97866467393556) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3522845)) (node (node (lf 10268876933) (lf 136353133387896) (lf 10268876933) (lf 10268876933)) (node (lf 1613893) (lf 8265123229802647207990) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 127556637229126) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490127)) (node (node (lf 51129237020685) (lf 1008906378532012048) (lf 51129237020685) (lf 51129237020685)) (node (lf 113813212455051) (lf 747678908379611156) (lf 113813212455051) (lf 113813212455051)) (lf 8121147495) (lf 3359103))) (node (node (node (lf 1335443) (lf 837759151358033948) (lf 1335443) (lf 1335443)) (node (lf 30240126951443) (lf 8265123213309972791320) (lf 30240126951443) (lf 30240126951443)) (node (lf 14430052505) (lf 9126903816) (lf 14430052505) (lf 14430052505)) (lf 1958079)) (node (node (lf 3154239499) (lf 878304194132918326) (lf 3154239499) (lf 3154239499)) (node (lf 3825639449) (lf 963883575726948398) (lf 3825639449) (lf 3825639449)) (node (lf 1990891) (lf 111061815083046) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 14429642899) (lf 1008926176385433690) (lf 14429642899) (lf 14429642899)) (node (lf 98531217785703672605851654) (lf 8265105225299742343240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943823) (lf 134154512400466) (lf 16040943823) (lf 16040943823)) (lf 3342685)) (node (node (lf 778255) (lf 1117005965339246608) (lf 778255) (lf 778255)) (node (lf 13960323268) (lf 13154115652) (lf 13960323268) (lf 13960323268)) (lf 2039929) (lf 136350381572163))) (node (node (node (lf 1543577607) (lf 98966985670702) (lf 1543577607) (lf 1543577607)) (node (lf 6863008549520194945170) (lf 7379517370382741323804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357895706) (lf 891787497708011528) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3350935)) (node (node (lf 1812111379) (lf 112162669617210) (lf 1812111379) (lf 1812111379)) (node (lf 32439015923739) (lf 9150422829054728552500) (lf 32439015923739) (lf 32439015923739)) (node (lf 134155989721284) (lf 884778) (lf 134155989721284) (lf 134155989721284)) (lf 3506491)) (node (node (lf 84122774184073) (lf 819738698689216528) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729259986953) (lf 1117012568046501978) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846332147) (lf 828760195219259442) (lf 16846332147) (lf 16846332147)) (lf 3211625)) (node (node (lf 1318945) (lf 8264843990133075312664) (lf 1318945) (lf 1318945)) (node (lf 8781650092566125297862) (lf 15571083368) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9445854497302812360888) (lf 107214866432016))) (node (node (node (lf 1122313) (lf 123156241842222) (lf 1122313) (lf 1122313)) (node (lf 12148170901) (lf 8265105201110486532124) (lf 12148170901) (lf 12148170901)) (node (lf 1826911) (lf 344076) (lf 1826911) (lf 1826911)) (lf 3490065)) (node (node (lf 15944596496403) (lf 1008916278633300040) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564859) (lf 9150548929844295155764) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 115461069619256) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 6107127827) (lf 1116978477548142608) (lf 6107127827) (lf 6107127827)) (node (lf 114912455598217) (lf 666607518017028104) (lf 114912455598217) (lf 114912455598217)) (node (lf 13724936101522781798452) (lf 1044943972449714246) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3277173)) (node (node (lf 319523) (lf 918833290231054360) (lf 319523) (lf 319523)) (node (lf 63227757748243) (lf 945860937456959544) (lf 63227757748243) (lf 63227757748243)) (lf 16846250171) (lf 138549404860432)))) (node (node (node (node (lf 1106053) (lf 1008895936929988632) (lf 1106053) (lf 1106053)) (node (lf 15637880969) (lf 9298059816646293913624) (lf 15637880969) (lf 15637880969)) (node (lf 12618104422856248573974) (lf 111063493083210) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2105591)) (node (node (lf 5033517067) (lf 963877534721294388) (lf 5033517067) (lf 5033517067)) (node (lf 7010591510958326464662) (lf 112163608395822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942183) (lf 111060607123476) (lf 942183) (lf 942183)) (lf 3490079)) (node (node (lf 12147925125) (lf 1008919577168183374) (lf 12147925125) (lf 12147925125)) (node (lf 11953940559313576148996) (lf 8265042167208377647162) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181262891) (lf 13556744266) (lf 7181262891) (lf 7181262891)) (lf 3293523)) (node (node (lf 10537361557) (lf 112163608395792) (lf 10537361557) (lf 10537361557)) (node (lf 129206509461643) (lf 81370236551188) (lf 129206509461643) (lf 129206509461643)) (lf 7986896951) (lf 3506559))) (node (node (node (lf 872488965) (lf 112163273539612) (lf 872488965) (lf 872488965)) (node (lf 63225475784723) (lf 9298275989428408090648) (lf 63225475784723) (lf 63225475784723)) (node (lf 1843353) (lf 97865662087176) (lf 1843353) (lf 1843353)) (lf 17249018081)) (node (node (lf 5301985295) (lf 927841589735833654) (lf 5301985295) (lf 5301985295)) (node (lf 11511308765289750364184) (lf 1117010363385823278) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1990819) (lf 127554489745446) (lf 1990819) (lf 1990819)) (lf 3195187)) (node (node (lf 1253401) (lf 1135026965952036954) (lf 1253401) (lf 1253401)) (node (lf 127007486189767) (lf 9298140907827865796680) (lf 127007486189767) (lf 127007486189767)) (node (lf 24696963180) (lf 15570141288) (lf 24696963180) (lf 24696963180)) (lf 3440993)) (node (node (lf 1319055) (lf 1008926169741606928) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339945998) (lf 13557555274) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1693419988264583224) (lf 89620398407696))) (node (node (node (lf 2617434119) (lf 102265520603182) (lf 2617434119) (lf 2617434119)) (node (lf 8929061901273685835922) (lf 7600959364060951412764) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999919527894007962) (lf 936856483759947784) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260681)) (node (node (lf 5570256915) (lf 1008913531397734458) (lf 5570256915) (lf 5570256915)) (node (lf 1414197357163397146) (lf 8043681235024925491252) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 7047274535) (lf 108863597101106) (lf 7047274535) (lf 7047274535)) (lf 3440961)) (node (node (lf 10805780629) (lf 927825091356721168) (lf 10805780629) (lf 10805780629)) (node (lf 1477237857281687560) (lf 1135043459230433400) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16846315731) (lf 114361558073400) (lf 16846315731) (lf 16846315731)) (lf 3244397)) (node (node (lf 6509830173) (lf 819738698689396760) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 16376127604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389615707) (lf 13691805712))) (node (node (node (lf 40133315338245) (lf 136350381572142) (lf 40133315338245) (lf 40133315338245)) (node (lf 16443187381) (lf 9298140883638609985564) (lf 16443187381) (lf 16443187381)) (node (lf 778319) (lf 13288128524) (lf 778319) (lf 778319)) (lf 3195157)) (node (node (lf 29139004497941) (lf 1117002671837872200) (lf 29139004497941) (lf 29139004497941)) (node (lf 21475295264) (lf 7379535399074901999670) (lf 21475295264) (lf 21475295264)) (node (lf 7047274569) (lf 134152767569976) (lf 7047274569) (lf 7047274569)) (lf 3424585)) (node (node (lf 10537361555) (lf 13690585104) (lf 10537361555) (lf 10537361555)) (node (lf 14027399305) (lf 882810539452432392) (lf 14027399305) (lf 14027399305)) (lf 16980549875) (lf 3424633)) (node (node (lf 1466531) (lf 9150395792063801491480) (lf 1466531) (lf 1466531)) (node (lf 12470512453668770955282) (lf 1098983324787834936) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 68727732084845) (lf 89620398587928)))) (node (node (node (node (lf 1597573) (lf 1134996726496591896) (lf 1597573) (lf 1597573)) (node (lf 10994736874783047434250) (lf 1117004867975446552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1843415) (lf 115455097012306) (lf 1843415) (lf 1843415)) (lf 2056439)) (node (node (lf 15944059559947) (lf 1008905283517022260) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653868811560468630) (lf 1008916274136809518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 127553281785876) (lf 1925349) (lf 1925349)) (lf 3260711)) (node (node (lf 1677910023) (lf 981902379597906006) (lf 1677910023) (lf 1677910023)) (node (lf 13490495621) (lf 927853686846767176) (lf 13490495621) (lf 13490495621)) (node (lf 8389501035) (lf 14094565458) (lf 8389501035) (lf 8389501035)) (lf 3473751)) (node (node (lf 270359) (lf 1135017065582231568) (lf 270359) (lf 270359)) (node (lf 8634058123378647646346) (lf 14966636582) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16712130803) (lf 89620667195420))) (node (node (node (lf 4630618117) (lf 981874339434151964) (lf 4630618117) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 963856087935991836) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711950537) (lf 111059801817096) (lf 16711950537) (lf 16711950537)) (lf 3195139)) (node (node (lf 9346855575561) (lf 1008906383028650038) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639129) (lf 1117015860944044078) (lf 12416639129) (lf 12416639129)) (node (lf 7852597349) (lf 12348489770) (lf 7852597349) (lf 7852597349)) (lf 3424567)) (node (node (lf 31337759285257) (lf 1135030264486920288) (lf 31337759285257) (lf 31337759285257)) (node (lf 8486466157489772093634) (lf 981897982155374670) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986913395) (lf 891803991859052582) (lf 7986913395) (lf 7986913395)) (lf 3539297)) (node (node (lf 1269903) (lf 1135043453861691408) (lf 1269903) (lf 1269903)) (node (lf 131405666967755) (lf 1704031) (lf 131405666967755) (lf 131405666967755)) (lf 16712130793) (lf 107212852920336))) (node (node (node (lf 11208302727) (lf 109964249595950) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412501) (lf 9150485866255372320796) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057755) (lf 891787500258377736) (lf 68725987057755) (lf 68725987057755)) (lf 3195149)) (node (node (lf 10403094675) (lf 112163609141320) (lf 10403094675) (lf 10403094675)) (node (lf 1532085) (lf 927853685504589876) (lf 1532085) (lf 1532085)) (node (lf 16040927463) (lf 11946131506) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 12416458905) (lf 1134990677302771728) (lf 12416458905) (lf 12416458905)) (node (lf 128106595147973) (lf 9150593980134220103758) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727597867123) (lf 891820485607211076) (lf 68727597867123) (lf 68727597867123)) (lf 3285391)) (node (node (lf 270353) (lf 927825091356901400) (lf 270353) (lf 270353)) (node (lf 123709085556937) (lf 945847187588923430) (lf 123709085556937) (lf 123709085556937)) (lf 8255135803) (lf 119857706909712))) (node (node (node (lf 9740205143286557491204) (lf 138551552344110) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339772796967) (lf 112162266054702) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 753676) (lf 1827023) (lf 1827023)) (lf 3375385)) (node (node (lf 10182836931263069331474) (lf 1135017070347386952) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 565315) (lf 9150485880549023481910) (lf 565315) (lf 565315)) (node (lf 13282196222757368004680) (lf 13154091076) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3244363)) (node (node (lf 14698111123) (lf 138546786975760) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 74773166784520) (lf 1663051) (lf 1663051)) (lf 136905641205941) (lf 3539321)) (node (node (lf 10846928735012479320070) (lf 7600878297068635340824) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8929206034056095482002) (lf 107759388057668) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1711436586065690716) (lf 878301993096364056)))) (node (node (node (node (lf 1597575) (lf 810737553593761820) (lf 1597575) (lf 1597575)) (node (lf 1360147563759878158) (lf 9150512885654113337368) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 15101255881) (lf 127556167467100) (lf 15101255881) (lf 15101255881)) (lf 2023663)) (node (node (lf 1140973579) (lf 1116991671687995444) (lf 1140973579) (lf 1140973579)) (node (lf 66524279136309) (lf 119860458373166) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925351) (lf 11140415526) (lf 1925351) (lf 1925351)) (lf 3195179)) (node (node (lf 10268893331) (lf 1117010368419266646) (lf 10268893331) (lf 10268893331)) (node (lf 1630279) (lf 1117004871196672072) (lf 1630279) (lf 1630279)) (node (lf 909415) (lf 16376266868) (lf 909415) (lf 909415)) (lf 3490139)) (node (node (lf 221199) (lf 136353133035536) (lf 221199) (lf 221199)) (node (lf 114362968260804) (lf 14966734898) (lf 114362968260804) (lf 114362968260804)) (lf 16577880247) (lf 109962102112323))) (node (node (node (lf 13221666949) (lf 1116982328255512604) (lf 13221666949) (lf 13221666949)) (node (lf 133602945179827) (lf 1134992876326207516) (lf 133602945179827) (lf 133602945179827)) (node (lf 1794139) (lf 127552476479496) (lf 1794139) (lf 1794139)) (lf 3285391)) (node (node (lf 1224996691971784712) (lf 1135007172595253302) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16711622837) (lf 918834391621746740) (lf 16711622837) (lf 16711622837)) (node (lf 7852564549) (lf 1703978) (lf 7852564549) (lf 7852564549)) (lf 3309881)) (node (node (lf 10330428900450345598996) (lf 1135043458626453624) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8486466157489704943750) (lf 1008923977966157910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986896947) (lf 1044943972181000234) (lf 7986896947) (lf 7986896947)) (lf 3260771)) (node (node (lf 1564823) (lf 7379400274593406222360) (lf 1564823) (lf 1564823)) (node (lf 131405666967695) (lf 1564764) (lf 131405666967695) (lf 131405666967695)) (lf 16712114361) (lf 107214463729680))) (node (node (node (lf 11208417415) (lf 117658683621422) (lf 11208417415) (lf 11208417415)) (node (lf 11363716797751741530132) (lf 1008918477186793500) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1567320846489067610) (lf 1044909887320719368) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3326221)) (node (node (lf 14161240211) (lf 963880277192015939) (lf 14161240211) (lf 14161240211)) (node (lf 1482909) (lf 1117004869854494772) (lf 1482909) (lf 1482909)) (node (lf 16040911047) (lf 107764488110136) (lf 16040911047) (lf 16040911047)) (lf 3260741)) (node (node (lf 1946378259) (lf 112160655245328) (lf 1946378259) (lf 1946378259)) (node (lf 15638012103) (lf 9150593986731289870426) (lf 15638012103) (lf 15638012103)) (node (lf 68727329300533) (lf 1044942872938086468) (lf 68727329300533) (lf 68727329300533)) (lf 3482023)) (node (node (lf 15100813469) (lf 1116976278525034520) (lf 15100813469) (lf 15100813469)) (node (lf 123159329751240) (lf 945860937054306354) (lf 123159329751240) (lf 123159329751240)) (lf 16980598971) (lf 123158389325840))) (node (node (node (lf 900803497552822404) (lf 878304193998700596) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11437512781245968695318) (lf 1116991671687872558) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 193520556818464) (lf 882806686598234124) (lf 193520556818464) (lf 193520556818464)) (lf 3522841)) (node (node (lf 10268876947) (lf 119860458971226) (lf 10268876947) (lf 10268876947)) (node (lf 1614019) (lf 1008918478931623990) (lf 1614019) (lf 1614019)) (node (lf 136904835899593) (lf 111063962566726) (lf 136904835899593) (lf 136904835899593)) (lf 3359055)) (node (node (lf 8043618171440365453450) (lf 963869282075574288) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328513094792527882) (lf 108864469516300) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16443547829) (lf 3391869)) (node (node (lf 1035927981061849222) (lf 7600896311467144855576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14161584277) (lf 108864469696582) (lf 14161584277) (lf 14161584277)) (lf 1007735) (lf 900827138058944536))))) (node (node (node (node (node (lf 90119) (lf 963877532842246168) (lf 90119) (lf 90119)) (node (lf 1515657) (lf 7896107267041817853976) (lf 1515657) (lf 1515657)) (node (lf 134154513055892) (lf 122609506795594) (lf 134154513055892) (lf 134154513055892)) (lf 909407)) (node (node (lf 5033271307) (lf 112162266964020) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669479) (lf 112162668757038) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 101165002326036) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 12147957909) (lf 136353133650040) (lf 12147957909) (lf 12147957909)) (node (lf 1459221259681833026) (lf 9150593966940080570422) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1925227) (lf 13288439878) (lf 1925227) (lf 1925227)) (lf 3162451)) (node (node (lf 85837127537679366701088780) (lf 1116992771199516688) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129207314784459) (lf 860288693830090772) (lf 129207314784459) (lf 129207314784459)) (lf 8121147479) (lf 3383707))) (node (node (node (lf 1597587) (lf 900809546141335580) (lf 1597587) (lf 1597587)) (node (lf 63225610018867) (lf 9298140881439586730008) (lf 63225610018867) (lf 63225610018867)) (node (lf 16711868569) (lf 81372987424776) (lf 16711868569) (lf 16711868569)) (lf 9445859000902036996286)) (node (node (lf 5301723147) (lf 900819991971561526) (lf 5301723147) (lf 5301723147)) (node (lf 8120639541) (lf 1008919572671741998) (lf 8120639541) (lf 8120639541)) (node (lf 1925315) (lf 13960003622) (lf 1925315) (lf 1925315)) (lf 3408175)) (node (node (lf 12282159239) (lf 1117012565295038554) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821732469624815622) (lf 9298122893429356281928) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911055) (lf 15570108508) (lf 16040911055) (lf 16040911055)) (lf 3318163)) (node (node (lf 10551960966120767406094) (lf 1008923970718318608) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1695823) (lf 14966882372) (lf 1695823) (lf 1695823)) (lf 66528440295481) (lf 138551552344099))) (node (node (node (lf 2617319431) (lf 107214463729710) (lf 2617319431) (lf 2617319431)) (node (lf 8929061901273753084066) (lf 7896026204447548293148) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 120410684874907) (lf 1044909887320309768) (lf 120410684874907) (lf 120410684874907)) (lf 3178761)) (node (node (lf 3422724115) (lf 927843788759089210) (lf 3422724115) (lf 3422724115)) (node (lf 67623924949035) (lf 918844287226544180) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892455) (lf 16375513130) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 10268893333) (lf 837753097467133968) (lf 10268893333) (lf 10268893333)) (node (lf 57729259970569) (lf 1135026966556016730) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662515) (lf 9002839868166017318962) (lf 16443662515) (lf 16443662515)) (lf 3309929)) (node (node (lf 2214830105) (lf 9150287705672744402968) (lf 2214830105) (lf 2214830105)) (node (lf 8191291231262545068174) (lf 1564780) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056315) (lf 109962102112272))) (node (node (node (lf 13745036271623) (lf 123151745310766) (lf 13745036271623) (lf 13745036271623)) (node (lf 16443154611) (lf 9150548916650155622428) (lf 16443154611) (lf 16443154611)) (node (lf 794719) (lf 11945787404) (lf 794719) (lf 794719)) (lf 3522833)) (node (node (lf 29138736029715) (lf 1008916274136809539) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564855) (lf 9298122882434240004148) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 12348784696) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260743)) (node (node (lf 6107127819) (lf 1134992876326060048) (lf 6107127819) (lf 6107127819)) (node (lf 15638012101) (lf 12818907144) (lf 15638012101) (lf 15638012101)) (node (lf 13724936103172250566708) (lf 127557308317788) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3309941)) (node (node (lf 352291) (lf 7600869289869380583448) (lf 352291) (lf 352291)) (node (lf 12470512453668972421186) (lf 1004418177973239864) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16846119099) (lf 138546787147792)))) (node (node (node (node (lf 1138821) (lf 1008913529116033048) (lf 1138821) (lf 1138821)) (node (lf 127555698213000) (lf 963882480644571160) (lf 127555698213000) (lf 127555698213000)) (node (lf 14430134471) (lf 115462681124946) (lf 14430134471) (lf 14430134471)) (lf 2105583)) (node (node (lf 13624270987) (lf 981883685752750132) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 927851479636181038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 13959856148) (lf 942187) (lf 942187)) (lf 3522847)) (node (node (lf 6641530511650192507012) (lf 1135020366734786638) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1459221259480481796) (lf 1008918479200059450) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 127556905664586) (lf 16040943819) (lf 16040943819)) (lf 3342675)) (node (node (lf 10805813397) (lf 981894675969933328) (lf 10805813397) (lf 10805813397)) (node (lf 8634058124478226456770) (lf 1044916484390510612) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 7986798679) (lf 3539327))) (node (node (node (lf 1409359877) (lf 927831143905607708) (lf 1409359877) (lf 1409359877)) (node (lf 32439284424723) (lf 900805692213280796) (lf 32439284424723) (lf 32439284424723)) (node (lf 2040009) (lf 101164197019656) (lf 2040009) (lf 2040009)) (lf 141304157634784)) (node (node (lf 13892706443) (lf 963877534855512118) (lf 13892706443) (lf 13892706443)) (node (lf 12416639157) (lf 1135024762163740718) (lf 12416639157) (lf 12416639157)) (node (lf 8929278100447367282850) (lf 11140956198) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309875)) (node (node (lf 13745439023113) (lf 1117015863829921888) (lf 13745439023113) (lf 13745439023113)) (node (lf 127008023109831) (lf 9150593976835685220424) (lf 127008023109831) (lf 127008023109831)) (node (lf 24696963176) (lf 134155988795496) (lf 24696963176) (lf 24696963176)) (lf 3473761)) (node (node (lf 1564833) (lf 1135026961187029008) (lf 1564833) (lf 1564833)) (node (lf 12322920488879339913230) (lf 13556768842) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1693419988264484920) (lf 83567380201488))) (node (node (node (lf 4765048839) (lf 109955994992675) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 7896107269240841109532) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868826) (lf 882780301003620360) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3293449)) (node (node (lf 5570453523) (lf 1116994973108994106) (lf 5570453523) (lf 5570453523)) (node (lf 12550824091) (lf 8265042163909842763828) (lf 12550824091) (lf 12550824091)) (node (lf 7986798663) (lf 111062620389426) (lf 7986798663) (lf 7986798663)) (lf 3473729)) (node (node (lf 10268876937) (lf 981868287690473488) (lf 10268876937) (lf 10268876937)) (node (lf 1477237857281671176) (lf 8265105228598277226574) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16846315699) (lf 1044936275599786040) (lf 16846315699) (lf 16846315699)) (lf 3260781)) (node (node (lf 2214797329) (lf 837753097467314200) (lf 2214797329) (lf 2214797329)) (node (lf 114912858317001) (lf 16375513183) (lf 114912858317001) (lf 114912858317001)) (lf 8389615675) (lf 113260637044752))) (node (node (node (lf 40133852209157) (lf 136347495456814) (lf 40133852209157) (lf 40133852209157)) (node (lf 16443154581) (lf 9150593952646429409308) (lf 16443154581) (lf 16443154581)) (node (lf 1843423) (lf 13556596748) (lf 1843423) (lf 1843423)) (lf 3277077)) (node (node (lf 29138736029701) (lf 1135017065582231587) (lf 29138736029701) (lf 29138736029701)) (node (lf 2621472) (lf 918844287360761910) (lf 2621472) (lf 2621472)) (node (lf 8121032805) (lf 108864805060676) (lf 8121032805) (lf 8121032805)) (lf 3490121)) (node (node (lf 10537361547) (lf 117653515911184) (lf 10537361547) (lf 10537361547)) (node (lf 128107132035209) (lf 891817738707189768) (lf 128107132035209) (lf 128107132035209)) (lf 139104933028069) (lf 3449251)) (node (node (lf 1368103) (lf 9297969744653746339864) (lf 1368103) (lf 1368103)) (node (lf 14698602707) (lf 891820491177246788) (lf 14698602707) (lf 14698602707)) (lf 68727329366109) (lf 107212584632344)))) (node (node (node (node (lf 1138823) (lf 1135014318682636312) (lf 1138823) (lf 1138823)) (node (lf 10994736881380117200906) (lf 1135019266484961304) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761481) (lf 1044950575089516626) (lf 1761481) (lf 1761481)) (lf 2056431)) (node (node (lf 15944059559941) (lf 1008905279020490804) (lf 15944059559941) (lf 15944059559941)) (node (lf 1515577) (lf 1117002666804314158) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 9932996628) (lf 1990885) (lf 1990885)) (lf 3309863)) (node (node (lf 3691192343) (lf 1008923975214694486) (lf 3691192343) (lf 3691192343)) (node (lf 15369609413) (lf 963882483865796680) (lf 15369609413) (lf 15369609413)) (node (lf 8389501029) (lf 1704028) (lf 8389501029) (lf 8389501029)) (lf 3490135)) (node (node (lf 270351) (lf 117661435084816) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 1564714) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712130791) (lf 10939293742))) (node (node (node (lf 4630683653) (lf 981891931620196380) (lf 4630683653) (lf 4630683653)) (node (lf 92487031319405306755432466) (lf 981870486713909276) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101141145) (lf 13959757832) (lf 15101141145) (lf 15101141145)) (lf 3219847)) (node (node (lf 18143082815497) (lf 1008913531129298998) (lf 18143082815497) (lf 18143082815497)) (node (lf 16711622839) (lf 1135030259721961518) (lf 16711622839) (lf 16711622839)) (node (lf 7047258181) (lf 13153894442) (lf 7047258181) (lf 7047258181)) (lf 3506487)) (node (node (lf 31338296188937) (lf 1135043453861691427) (lf 31338296188937) (lf 31338296188937)) (node (lf 7896134315035445444742) (lf 1008919579919646798) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852679251) (lf 1098992669428711462) (lf 7852679251) (lf 7852679251)) (lf 3162467)) (node (node (lf 1564827) (lf 702645107840745496) (lf 1564827) (lf 1564827)) (node (lf 114912858300559) (lf 1827024) (lf 114912858300559) (lf 114912858300559)) (lf 16712130745) (lf 10939121680))) (node (node (node (lf 13355786375) (lf 13690585123) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864341) (lf 9298059818845317169180) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555816989) (lf 8560199052099731406856) (lf 53332555816989) (lf 53332555816989)) (lf 3244301)) (node (node (lf 12013707411) (lf 112163609403464) (lf 12013707411) (lf 12013707411)) (node (lf 1532061) (lf 963882482523619380) (lf 1532061) (lf 1532061)) (node (lf 16577798375) (lf 127555295051826) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 12416393353) (lf 85764994203664) (lf 12416393353) (lf 12416393353)) (node (lf 110514274869385) (lf 9298167932724164952142) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528306159669) (lf 945870284111102020) (lf 66528306159669) (lf 66528306159669)) (lf 3375473)) (node (node (lf 6509830161) (lf 963853888912736280) (lf 6509830161) (lf 6509830161)) (node (lf 1008921229322191048) (lf 1099000915765919782) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16980599027) (lf 119859854393360))) (node (node (node (lf 10268778631) (lf 819754099167117364) (lf 10268778631) (lf 10268778631)) (node (lf 30239992635415) (lf 927840484519739438) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 15570108428) (lf 1843297) (lf 1843297)) (lf 3424537)) (node (node (lf 10182836929063844724740) (lf 117661435084835) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 581699) (lf 9298059833138968330294) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 127556503011396) (lf 136904835915977) (lf 136904835915977)) (lf 3260747)) (node (node (lf 12550627467) (lf 819754091852234768) (lf 12550627467) (lf 12550627467)) (node (lf 58829979639883) (lf 1564684) (lf 58829979639883) (lf 58829979639883)) (lf 16712114357) (lf 3187075)) (node (node (lf 10847144912192639614982) (lf 8264961083723387158552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728709) (lf 1099000917779185732) (lf 1728709) (lf 1728709)) (lf 16980599029) (lf 837759151089598488)))) (node (node (node (node (lf 1204363) (lf 878300893853155356) (lf 1204363) (lf 1204363)) (node (lf 1360147563759845390) (lf 9298086838244058185752) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 16711950551) (lf 127550328922204) (lf 16711950551) (lf 16711950551)) (lf 2023647)) (node (node (lf 1140973575) (lf 1135006073083625524) (lf 1140973575) (lf 1140973575)) (node (lf 3825655833) (lf 123158993305646) (lf 3825655833) (lf 3825655833)) (node (lf 1990887) (lf 101166210285606) (lf 1990887) (lf 1990887)) (lf 3244331)) (node (node (lf 10268893319) (lf 1135024764781297750) (lf 10268893319) (lf 10268893319)) (node (lf 47834058006599) (lf 1135019269706186824) (lf 47834058006599) (lf 47834058006599)) (node (lf 909391) (lf 14093615186) (lf 909391) (lf 909391)) (lf 3178845)) (node (node (lf 778267) (lf 138552156323856) (lf 778267) (lf 778267)) (node (lf 114362968260804) (lf 12819300408) (lf 114362968260804) (lf 114362968260804)) (lf 16577781975) (lf 113260637044803))) (node (node (node (lf 107762072748165) (lf 1116999920441557020) (lf 107762072748165) (lf 107762072748165)) (node (lf 102816619585683) (lf 7379508363183486566428) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 9127690248) (lf 51133398278219) (lf 51133398278219)) (lf 3293443)) (node (node (lf 1224996691971768328) (lf 1135014320695902262) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16711622809) (lf 8264961099116549947444) (lf 16711622809) (lf 16711622809)) (node (lf 16443580645) (lf 14093533226) (lf 16443580645) (lf 16443580645)) (lf 3359035)) (node (node (lf 10330428896601853558792) (lf 702645106632753168) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1646665) (lf 1117010369023246422) (lf 1646665) (lf 1646665)) (node (lf 8255332403) (lf 111056849027114) (lf 8255332403) (lf 8255332403)) (lf 3309923)) (node (node (lf 1826967) (lf 918820096091324440) (lf 1826967) (lf 1826967)) (node (lf 131405532717255) (lf 778332) (lf 131405532717255) (lf 131405532717255)) (lf 17249018089) (lf 100066497314832))) (node (node (node (lf 13355901063) (lf 117660831105070) (lf 13355901063) (lf 13355901063)) (node (lf 1387172460663054356) (lf 1117004868243882012) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1567305453124927516) (lf 1044909887589253128) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3375377)) (node (node (lf 14161436819) (lf 963880284506996808) (lf 14161436819) (lf 14161436819)) (node (lf 2072757) (lf 1135019268364009524) (lf 2072757) (lf 2072757)) (node (lf 16040911015) (lf 108863999754296) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 3959660571) (lf 963856087935844368) (lf 3959660571) (lf 3959660571)) (node (lf 13490512009) (lf 9298276025712291807322) (lf 13490512009) (lf 13490512009)) (node (lf 13724936103172250681444) (lf 8560199086184591867974) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3506545)) (node (node (lf 15100813465) (lf 1134990677302951960) (lf 15100813465) (lf 15100813465)) (node (lf 123159329734856) (lf 1004410481391730744) (lf 123159329734856) (lf 123159329734856)) (lf 16846315739) (lf 136350381572112))) (node (node (node (lf 1138699) (lf 900818886352863267) (lf 1138699) (lf 1138699)) (node (lf 11437512781245968597014) (lf 900819985864507438) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 17248821457) (lf 114361557778444) (lf 17248821457) (lf 17248821457)) (lf 3244315)) (node (node (lf 10537312403) (lf 123158993305635) (lf 10537312403) (lf 10537312403)) (node (lf 1630403) (lf 1117004869988712502) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 13960265798) (lf 16712016101) (lf 16712016101)) (lf 3408207)) (node (node (lf 1286173) (lf 1008905279020367888) (lf 1286173) (lf 1286173)) (node (lf 12175328519691862294538) (lf 12819005460) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 9298276040563618513076) (lf 3416479)) (node (node (lf 1515687) (lf 8264979098121896673304) (lf 1515687) (lf 1515687)) (node (lf 2007237) (lf 108858027245638) (lf 2007237) (lf 2007237)) (lf 1007727) (lf 112161126023192))))))
set_option maxRecDepth 524288 in
private def p24646 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da617a8dd28ecb00dc6f2475d8a1a376a3adc4691b891cce17b8d928e4f00dc6db421783ce085a10ac1e704291c760ea8d7e86430bdc190432785ee0c9a0fbc1e503ed07d60f281f486fb0be41be423783d208da36ac03706110fae17d83ea86470bdc191432585ee0c92194c2f706510f9e17d83e687d30bec1f4444588d211121d6c46d075919fe36a867e8da71b5436946b98daa1ae233ec6d50cf9199e36a8666834f1ccc0d346838e661a0a382c7330e091bbe399871c8ccb1ccc33246c78e661bba33dc7330cf5002e363800a8cbb1b1c32e46518d8e194231fc7270c7d196e393865a8e1b1c9c38647558eba1d6a381c75d0e051ac63b786b08e271dbc38946ed8ede1bb2068c77f01a11d063bf877c8e371dfc38d46c18efe1b0239bc7870e6d190e3c386428e231e1c38846fd8f0e1bf235fc7870d7d1ace3c386b28e7f1d543b247238eaa1c8a0b5c76902d51c863b487208deb1da437a46578ed2195a345c7770d1518c63bb86308e0f1ddc38346098f1e182239ec7890c111cee3c686088e731e2c30447378f0a1822248c73d09211a3e39d84908d1b1ce4248468b8e6e1242343c74109211a0639f8490834f1a340d3467f8d1e069a334c68b034d190e34381a682d719fc0b540d18cd20342005c643001518fe31f800a8c7718ec00546398c72002a31ac635001518c6318800a88f70734233847b0e561dfc340815f03121df42e785f30e521e1c35f8255059538961cb83951c470ecc1d2444388d2110a205c46b08151036235840c875711b41d543b188da0ec21d7c46d075d0dee17c837a86ff0be41bf437985f20de21f6c2fb07d938860ec8dde9af311c46bc4de78a1a379a6ebc5511bad368e17a8da28ef30bdc3bc4dbb85fa36ea1e6c47507990c6e17e831a889711c4225439786020e5a1c8c30107210e3e180838e878f11d41e343c588ea0f121e5c47507950a3e173828e85270b9c149429585ce0a52169c2e505a507f60f581fc848b07b4122424983da09221fac30307e90cee17f833a882711cc209428d85ce0a32148c2e7052109360f6824c848f07b4123424b83da092a19cc2ff06710cd617f8334866f0bfc19b439386020e4a1cac3010729114e2388452889f11c4227444d88e21132228c47108a112162378484867b0bfc19e4e0d857238326dcc1ed1b7136961738da49c3f12fc2bf4ddd818e08d46ee80f89c3b1cb433bc76f0ced1a2634481a69c3700dc1864e1981f2378c1864e17819237f238bc7330e2d1ad63b786b49c2b158c1868e138dbe1d9a708c0c71bf9383e3388766867b0184272833c861b0bd41864e0d85ce166409082909c17072c704c15f0311381e0e6873503121a1636a86849c0b076423c447d88ce11f2701c2e702420a32700c72d0edb1dbc3b64dff8c1a18542fd4dfd85ea00dc07b8de3061911e623384791b7e0bba6fdc1a903660562351c50b010a124410a874109c71b1c35144df89c6137c313423583d208d23abc4cb009213d403a87470c9f1c9c32746a58eae1a926fcc0a1043d37de268853d04f212440fb86450e8137d62ac85f29be712dc27a4df183ce021410b4def868e12dc1864ded810a363a560c395072e0ed41d249e19af6278414f82ab158127866bd89ed054227826f5c2e50a8a151c1694d8f85f214346c78de69bd300d41874de783ce023410b430f89760c3a319c4bb0a160bd40f38085006a18ca36fc7270dbd19c639386709bcb0bd40c28da31b6e378e37086738d8e19ca2f4c49d093e17a26f0c521014208726efc46708f50c2e17a84bb06153776355866a9bb7023410a46ab8eee1aaa6ecccf9097233ea6ebc0df07e9375632486d89ba700c41854dd18052360c12182909b9f1b246e6c7870d49372e3bf86809b9317642eb84ae9b8f143c2944dc582c211126e1c5210a5d370623381d91ada11ec6dfc6d10e631ccc3984dbd8baa05a41654dbb807a0c6a6dcc55101be09226d6c4911b5a14626dbc255018e03e23bcc4d3009e0c9a324c7790c9136d636b830c9b6704f46d8c7110f0e19d26d7c6e30dad0c1e17a83069b5b1d243bb87369b5717bc2b24da985ea0c3a6d3c30b0a321d3636d869b8ed21d3231ec63d0eca1592319c2170d3618cc36b830e9b4b168c09582909b4712f401b830e9b43032407c4d9f839a069c23c86870f0e1ca2337c7550cdd1bc637887770ca5366633d87330ee535e62ed844e81ab16d42df862681a7035406981c28d2313d46cc86908d3307b41348d78879311d41e446458c8a1a62374c7270dd136762f78c748df31be434d47578f0e1d5a6cdc7770de11b8e31986e29b331ddc3a14cbb8a16142465d4d978eee1a6a6cac5ef0a311bce37286f29b23142c6c8470b8c7a1c2a6c9c4cb06491d1627a86378c6e1d12372c6370dc936463a485189b1f0df432086a09b1b14646c5c6f10df31ddc3a446938ef21a4a320c6410df1362634987790d39361e63584c118ed36163bb86908d3f1da434f46638e5e04a63ae8662824b049409480289b07049c0918028823b047c08e80289b03176c0b8844e9aff028405e4d7d8d7e1e1c3bd4d7b854e0a6415289f89af3035c2a382489aef12d42d4855e9aeb0a041604d7383d6127c12081fc9ae30a94153881286130bd41844d6f9ade35c40168c609ae3309c6b7c02f006630926b6c1d905d9) (q (ReplayFast.packedGroup 6 0x3d2e1a28c1c9e93186c0db8f4787ee113a7a2c2e71e87139403081fc9e830b9c1c78391093a005c0fe4f3f9cfa062279ec4cb06413cee02b833a9e730234286837e9e6f021c04d455185ca0b9c06fc0df0aa2093279ac03b06353cce09a87569e6303dc70785629e5f151c1234f2d810a026a795c50b1be13ca62de82c09e4f061407c4f258b4a0b02791c345099601241934f218c2618841ff85c49e3f0d042658df29e3b1b7c6d44f1b89b20cea78ccabb053e278a78bc5210a593c562e787369e27046c2c98223053209f4788c2ed0d661b22735c1d51cd53c3e369860895a3153c5684f0d8b9e17d2785c5870b552b760568adc9d87075c0518ec308f93c26023803100ea37541844f078232074c782c13d1e0719dc396847c9e0305ec2f3844e9c7738ec1784eff82be173c1654efd8b420a5277dc311080d3be60eb847c9def04642c3840a9deb1ad43614ef38d821cf2778c45516893bbe6c1802904760a42776c4f315d93bae15181170b1209fa774c12b0825272622a89c89dcf161c2d64ee5822e046457c4ee383a20a94176438782e20e1c2284ae980e22ba2521ca4302da00a2722c16f015e3912757c11b1d5d3b86282820e9dbf0b3476d82ee9dbb0b3476dc6c10d953a5674a830c9db307641774e5d8baa397276bc299130d3b560a8814f041d3b4e0ea8de11b9a3b4636482f09d9f0c441c0839a8d6f046c2c981a70d6e09f207ec0fd020a00a273dc1d71cf602f26e2c4670232371423e4ec79d8e05d41224ecd808e07da765c07102813b1e6dc8ec7048d3b2607681c703113a9e75381889d8f153c2274ec5807201f2761c3ad1d831c0c397416d82da03fc0c84ebf833a0b2a75ec2231b793aee11182ca8d73046c35c4eb981ae09126e9cddf1ba617ca35cc46b0b26088c13e86b90c113ade05180a115513ad61fa84069d670c0c180844c9d63068405e4eaf8b2609f2756c07d1d530064087470187023aa2343c6870e01398e08c8e630e013aae03280bc9d53182c3078451036a0f22753c6830d8939860af85cf1cc2062a334c6770cd13a9602384cd1b6911ee22d847a9d471afc32182cb022208841484ea18c6e1a32320c3af075a132c320837e9d3f058c1654e9d81323a6e32e86e09d33085c0238e778c7e1a82074c0e91ced387614d8e1c9d2f1bd431c4e9589ea3a4e31b86d89d2300e46db80289d1f19dc746c6cd05e13a2e270833a9d1318ac2424e878e261cb2742c2ef031639f634186d0888b1dbc222489d82be2272575c16d02de00a2574c11702811bfe38d86fe95cb39f405e4ae18a321d4e32e87528b37166c3134add8a460eb2568c54b0c4d2b16291821c94fb38941d146418c821a024f6c0350135260605080ba913b173c166489b85de17d434ec7410d9513462688adc8d0f1c4c20644d195d21a74268862b1caa26040ea8ae105dd13464c081d509a1195603880bc89a32bac34e817f05de1b4436486cf0cca37343aa84d113da29f42908e6d0e3a37846fc852d0a5e01ac03880850a2e133404d84f50c6e1952268c69d15d22bac17786cf0eaa1b246e686d10cca0b5c56285cf02fe227444d843108422b44572846b14fa1484736871d1bc237e4296873700da021410984d10a2e162c04d865d0d0d2b8636787550da21c143328ae09c5b38b42964ae995d22604740c1d71c4f39fc1774e1d83ae01c423e8e1d0281290e08481908d3b260456e8e8115d21a743158a431c7e1b4433287050d9e1d54713848503be27b43648dcd0bd60b645628a7d0a4239a438e8de11bf214bc0388213099a12cc28c84f50c6e1d2a713c1c915c32b847134e8386ea0eb2740ca43039a38fc73fc6d10e6211f273ec6770cc139ee331847c9cf306ec0ac4e2b85da38ac0a04e679b060a4a34fc0ad075d1a765758a4305c6260453e82c308f22ba429080a11c7e1b246e6821f043a1b3c3aa86d10e0a19940e5889d1136399c736852f0e3a145428b8df1099a011c56e869d0d3e2b84349868f03ee17242c68bb50e6d11e60e5845b08f1114e2f384529cef05740c44e75863e39ce2c9811b081939c609082909c6f147c71b4ae187aa0f445688ae10a3e39be05183af068a14ba736c0a11cd70bbc71d80ba9cd31484733ce3f1ccb38bc2964e638cee04f2730c5f50d0b1a143c14e5f82d217541664e5d82d2111272dc121052539661c0844c9caf04640a04e5583ba1212729c17108a139461c083ef0895393e28f83ac9c9b139419d4e4b82c21164724c5cd0889391e0ed8103032139161c280929c870e04720c17b0bce114271fc1cb05dd38f618883a49c7719943684d8188e60fbc6c04e398c6219ac07b4e3781460eb271ac129017938ce3aa852e9c63147c18f83ae9c5f1b4c3b04e2d9c2a11f2715c67b0da138a618f834c9c4f02f40518ae107a22b7270ac7310ebd1bf637e865e9bef105419d4def8a46087a6f2c5cd0885376e004809a9ba71d043954dd18dbe1a02271c4e30d0d371632187289b6f014402981c29b6b18fc3404dab834e1cea6d3c6670ec1367e25e8e149b2b1cfc2484d93814602f26c7c0df0aa2092a560c5f3097217d23c7c4bd1b691a8e0f386a28f1b0c04560478b85ce37423c4c4671b3d1e1e17a8da68f0b07946fb4757868a1d5a3bfc4b91b551df625c8d948eef00c46f7476f811a363a187c2f5061d) (ReplayFast.packedGroup 6 0x1b6c16187070cba1a6c134809b0a322e7422c8f5c9d273a4c6f9455f8bde157a3a6c2f516e21d346f44fbf8a6e158a7dec01f021d3eee370865d17d53ee606b810e9f573eac6d44b6f868e2dba7dbc4cd09963ed65ca833d17553a6e74d830c9f67055c21d4fb194be115c5a44f938e0a0eb2781c47308ea3e4a602c1d31e0604ea5f6c2a917d92f5e239847517ae0cf46024faf81ae092a7d6c403170509a62a380d704d2092a7d5c6e10cba026a7d4cf2d1d360c3a7d3c5ab0eda1ce27d2c5371c1e368231dc70b0c753e8e31c86f51ed93e8607184069f3f38042d74f9d898e1a2a1bcc509087e0de231ec63d0db9290656d8a4108ae2b627cdc3651e693e6625283f49ecf3d9c37040ab8a8e092a053c0a7015618c27cbc47308e2375a707ce0f0ac9289e1488293047a07ec25749c393863e5c512845b144d3e5e22b845914552b160568ac49f2b11cc2388b3b08aa2d027c9c35f1f093e4606485371b693e3e32b864a9f1b147c7c5c1d51f1338cc1784e159c2a14ba7c3c6570c713bce2ea8ef31d7938ce71986ce8d3b1a742f94dd78606375a7c2c057066d3e0e17886cd0cee1c4c3b68141081a0d142d74e4d8b9a226a4e4c0611c99270e4e189c913893e0615a82929eff061461d4f7d985a09546134f7b85863caa7bcc48f07d9196633786588e1b03240c2843f1e5a0fb438386528d5f1c343574f778bb6112a7bac08701313dce0aa814b03853dc62f7845c9edb021c7b64f6f89960d1402483249edb14241be4f6b899a3b327b4c4cb068a13d27b3c67301ed3d962d18ee88727125424983b30672005c1c94d8d810e14246c6837c9ec73d642d64f6185de190c3644f5f84da3ca2742c1cb1d093d76067854107d93d6e7a8873a9eb31b4c3ba4f578e7e1d3a7aac5ad0eea1b4c1784f53887e0fb27a6c3fb17713d2e33786dd1b513d1632286e09e8318c43354f1d9e3a3d02792cf251e831d4428c4f1185ca0b9c7884f258dbe368a78fc49f092e1412788c54704ce091a4e6c2a105562732750c3470ed12fbe02b8bee9bfb16a42b14b938022006403e4b718a161df2258c087087e0dfa02acb93040201545b3802d16ed01565bb8bc700aa12c45d18b7117862e4c7a28ba9172e142c5d98399036e186c228808503ce12cc265820103fe2d9c5cf8049068a37f4323874316da0aac27a4dfd85ee1b8c3458631064e14cc1f280c108120fd45dc46f38de60df25c4c6a10cb63cb2258cb71178612dc5c98f45040212c418686d90c6e1b8432881ff17522d9c5cf8f1f16da16a409a8b891799374606480f680ab2e4c10180549b3316ec2824c1d818e03245cd85511771305e018830d1baa01ca609c6e90d01303e36b830c981b18f437344e38a1a138c6f34b6f80621b8436c86510c6e01d41518df289630d041a38b6e80ab12c402a8bfd978612dc5d14055896201545c947158e061c525fcc0cf0c612fbe01c814f06da01f25f6c1191dce2f966cc813c97bb1d1c36f83069713100c5bf4b6d809201d23bbc4a50afd098e0968f2480ab2e8c1318f4500aa2ea43bb8bc68eff18dc78f4777978614e41008b67099607a417a8b970a162e24340405584c62f0c7a28ba917362f1c2a8834109960bd417282e7177214dc02a81fd093e093406b8b7f172e00dc0f3850b1ba20c3202ac34105ea0b941738041002e006402a824d16ce12943bb86d7172e079c3bf426385ca0b9c5ee8bc316da2e6c1318019049a151c5e6426397ca2e6c1318ba297c3012409a807484c70b9417381fd093e093406b80c1049e2f345bf82631bfa2e7c09a8be097cb2e6c17282e7048e091424f801903f92db67a28be517de0d145b64be59e8a0d041a38be497bb2f745e14beb810a02625b6c20116d92f961008b6e97bb2f745f0c20116cd2f767a28ba917462f1c0188b6309960d1402482f703d22e5c2858b890e8e1a0427a85410a7e14f4295873b0e2e0c3436b86e10dc619441938ef700e92e2601883450dbe0c32507c42907b11dfe26582f717b912c65c98f45141e12c426084c305ce124c0fe82e5092e00641268bc317522e5c26582f703ce2f345e38b9b17121004285868b16fe2ef43b182550efd2f76371868b0e66143428583a7072630325c4c5390a6e0fdc5ee4b879d4213d25bec50b0d152dc61018b9295f3003418d4a0f941e2df42188a0f16fa283c5c98f4506d20d840e0862507960fdc7a4842f08523d0457c8b7096fb0c6c01d8b66966b14341be4aff942a0a7c57f4afb849e091a507cb931e8a18940e08a0f06c20f2c57d8f491e812c5624e839295f7283c1b083f708623d242178429175a2be61738af914222d0c5a28afb03a60a84584cf111dd52be6609843f181d283e5078b931e8a0b9431281c1035e06dc1738dbb0636003400783f71e9207f40c8849d09b60e541e68bad166a2be45848a8d15de2c645258b15023605a40e58523015a3d44354821e966b06bc0db819117fa2fe45be843f14b52be618f8345166a305c21f8c1c941f2e4c7a281af036e283c2188dbb1e92106c216819116762c5c59e820314b22df422b8f4a941f2e4c7a281bd05ce18841fb840107fe104c57c8a0f053e080c0ff8b8696fb2df47a68b88970f2fac5f28b8717c22fb41a284cb0192012429b832707d61c2c3734f5188da02b40d34f4f854225127a6c18517f9))) (q (q (ReplayFast.packedGroup 6 0x2c1a45dc8bb102542ee8568a909ec73d8c0ca4e019c023b9a7f9cff32173066c16550b782e2391a85ac5591dc63d667ac85b0a16705846e250b1809e07da09fc071027d1bae03884f30b0e046437550af88d6161c6d54d7d9afa2272856c55903aa42ae15390a985da3d6477350a783b211f2851d0a3214b0a941538952a147134415589429daf3b5c15382a112ed3b5e76b84d0a143038c138505585aa41526f9c04f1be53d3e85082ab1e9d42864a9829f130d40de285878693770a844dd502585421fd245dc29f1175188e31286230c3a0a540e190250c4a188c06c9036a13f088c57e509d9b0a3daa84dcc9704aa336284cc5470491425e6298eeea12b137419a4529892614a200bc01b002e00340fc8d8300c52bc608c811715e11e2e629878a9ae335c426882ab0fe141be08c906ea1270aac15389e2a123043c2034d63854e2bd2294c4950a51356e25d8c1698bb13cc62e8d630686356a3c6c78d0745423e006800f0165423606d82cf048941262c3831f20921032845c3e1081542261118eae9bd737ac2bf4f8385563e0a6becd7d1e19421e0888294a10b05840d346858b9a11640b0868495b3115456c478988ae05843c447178e2e1b42811c1170b12408a841cf591ad9420638286d0a0ff006c19c506b856241aa83ec49f094a14a27c1c1190b0e07447c1468583121a146fa4be5822e16245f2507b854a134283cc2ab1dc641de2ac8f62a0cf0734833507583d607b4147506788b615648338dde8ef73c542e7877b0be541ce77f815f1d4d135626a85049fbf149c7ef5071854a41ba1f9c3f31fdd41be0e8906ea0db13cc836506f81da3f02836c2a1200d41ae11e8e709abf17540b484429aa334141a18cf698a331446af83471aa141a60b88190a0cf1cb4395876d0e8216b42fe8df4a0cb02b4343c11b0d0d418e08c902ca0af1db43a090569cff0aac73f50578ab2415a343c31f0b261a1a830c43b07de3d9282ec2af20b93e1e7c3809a97cb2f942d64ef388d23bca82fc01f003202ca82ec2391b49416e0958294a053414c81483451611381e7038ddea0a732548298d2ea0b33474647825519a1415e2f885fd0b5941561268270a0a7095466b46878d0e0eba6b0cd611a3136c66d88140a0a3116c6e04d619ac233c2827c1171fe5192603986358c9218d2826c5870819412e19e8372a09306841d75047868e0d146775045986e33c41a38d18a087162415185ae86270c4c820c57d098919a6334813ca07f15f481ec317098940ee0e8903981da3a3c09f503781b6070a81ac5ed0e6d40ce1f7843a9be7134c1944d6581920faa6aec12b05251b1e363875e98bf317c6ae83431ac91c6e06d9024832b072c17641438e361b2a09fc143032a04fa5eecbdd1be540c650182ab163940be6968c3f068e33e2816c1d11c5540ae12a8c82a053342464582551999409e01d807c9efb05ec1694b099efa3102388c1d1161118e661b871119e105ae0b58638a04b0b3c1254e1d822e3872811c6770d6a1db47f9813d04aa16b2810c5590b59407e2c481171b5540760e9847ca03734741298cd0a02b337480a8c2ea03334b4683834119f1405e2e687368ef31a5c3748778a01f403c61f5003801e400a714cc4106863422388c34319fd1bae18f8e29081a1c4437550158686337a809c3f71ec940460178c30a01f0d146834e7f83a239fa7cfc1d91f3d40360ec8e7ea017035c12440d381a6043a6aac345068e355273fce7f1ad94026215842f07b93e7e7cf847ca00f16242d74dd59baa1da2700ce0108f940163b68758a007005c03e500181b209227e3cfc700e53ffe29c80c7046d3d167a2830c9ffb031c7e94ffb8ed616b23c7c2f50f1d138e17c84e28d6f11ac35b4dc583a637123c6c50f0f191e2e255878a8f0f12ec3c34dfd896a37f2626c1d51899157e25c855e95d3073c5744e6d83aa39b27fcc0351b5126060ea898098a7049c62948078b46201a7c0c1211f0137a617a8de88ebb079c3ae470187a21c02750c4b71d413fde042850b04293fd626a84d70c4d3fce2c4827c9fe30fbc7f7c171089d3fb612b8c409fd7128424c85049fd3017c19b4fe7836606ac0c84d598a1e0e5a6a9c4dd0671316602d81c298a707e414943ab81460eaa626c2e91b9e37e2625cc4b189a31641a28d58989b314c6264c4b9aa6314c6254d5398b2354a6b0c34119fd31661a383431ac1314e62c834118a53f96568824a9dd3074409e480787f23ba2402c805100e12ba7f1c1cb03aa074449f4fe1956a02844d8425d84460972737c51f01461b4436786650e0a1d5473780bc9fbf1494257470187021c0424281a9035a114430b83c89fbb028c28f83ae9fb7183c30b85fa9fb307340c44fd785420a7c5144fd58e6a1b4c6b64fd38a7208d27e8c25517393f3e22a8a169ea703247a94fcd84022e527e5c5470afd2f865f083ff174d3f26388876a97c32f840ff8b9497c32f8c1a084b708de11d42018b83006e0c34370865117422edc1ee836d17c22da27bcc43f1ef212c27dac02f17c12f8e23984751f692f4e239847517c60cf45e94fc79b0a191a7dbc47308ea3eda7e2c47308ea3e12140c281048d2df60f384b316f93f0e1528fc19d1e04f25cccb8317962f145cc8bc11f8210045d34fc18a16021425982f5006a1d345e883fb177637a431986d70dc2) (ReplayFast.packedGroup 6 0x461649284531199460e29088689cfb3b2473e8ee29e7f3cfc8785181839605840c4517f8b9a17ca76dcedb1dfd21e643c8f65111945f62158898a2f7166414746ad84ea1ab4067474f9b0a42c2356c6ad0d2642c22b2c5650e9d45de8bb8846a2f3007400a807ca2ef02843de51758a4221c28b9cdd500e942c626990b0a2e322fc7b289208faf116c22a87d6a2cb075c05d475b8eb6459442147f99016114c3fc516f85fe0c0c08b811922db22dc8b5cf65123145a63e08f650fa51f5e3da91590fad45968b28934a2cf208c7b28832a2cb115c49651639a5633541298ce6a2c331cc21f8c6e9eef0c041818f76a2bf147c716475b8eb6116422d89248eb720ec22a88368dff393c37f875aa2bb042c2034c5b887e316a8adc0e31f8145660b88eb2a2af3b6c6de51558156363c06d8d78a0d3076c8345153854e40328a8c40f080d453e27085a31e7545360bb8092a1bf18a486f439387320e4a889d11319f515d62ba84c48eef12543bb514b811e144a1c6c0af071943468688cf9096633da74ecde9006a3a7211bc539046d452625d8306871b0e341e4514798ee061464a4e19806e38626d8c1191b623b2a38ac0a31c623b0477c440b8b0e046428f80a3075a1c54205505b8b46416a749c3471d263a825c4cb891e553bd61118ebd1dea3aba87fc4e503fe36940fe50e1876634e258ac08f076e0e421c9c39307660c6c006800f162a0ce2842c36307bd03d633880f49b17028c0e5846d05e23e3436890851b150ae62cc82b89b171b3c3aa86d10e0a19940ea91050a3e028c25983ad0176142404a85191b163a1a7e9c58721c13cc63708da89d071aac0f28539018e1a2c31881f31fa5166e36887050a3e028c74183a0849b11cc2cd419795a2093205fc53701923cc205cc0b9032e02fa2d7c6cd0d9e1db43aa90ff0b5d19fe08b867e9d0b058422c8e849dbb028c7354e159c7e057c76e48018a42385477c47ff90021ffc0144235846a41ec50a4235854e0aac4f240cf819e08d2343c51f0d0d451627c84ff095d450e24e84950a0945062cc8290a27f08ec1464e3983ca011c09a8e38a27b07440ea8950a2770aac6dfc1d91b7d41962919064a273142c28c4dfd860e384c6fe513783ce021431846598cb203da86ac1e521a944d674e8768a0af0a9c17686cd20ae1b2a7f9c53707d905d60ba80e08d670a7411185890b9e1acc3b590208d671acc35f8ff2a267116c0e68dd29b7f3be46df82f08ad715cc2b584aea263136419a4b3b82f22cea897ca53141203b4567512d8f0644ae36982ee967705d401445e388d611a459d445382f6114a2efc5df0bc612ba894c07113350efe30e83bf0825449e12b8dfca24b1c8c890512386be447601c911c8f1f3cf4371878ea2433dc45df511f8a6e11a423583e69ee311a42338f70a23b053c03e4f3d88da11ac79e511b8832141288cc18508bd0fa6234846b01920fa288bc37b1b361c7a88acd970116085c0b18630846b150411a4e878a120dfa5b7c4cd008e1b5c5b78d851d99399623e8e87081915be0568e648ad315a42b78fde9a770b9c2cc86269a73018488b4c439a7234ec1a28c42a08f06147d24d51a22a411c6a8511789ca0ce288acc3d18620d046195113991209546654ea795a2091a2a6c15f1d4e22722a4c54d0a92189a888c1c70392252a2a1c5450a86189a854c1d5215137be0568deea21f13cc2cbd0250c0616ba2cac5970b2a12ba6d3c71d1b4e370a886c2f103421b34885c67709f944260ea829f1d1e2ba2883c5211bf1441628f852ca09b075482651038b0e16ba15cc2b91cb5413671d80bc9d97046482644fd839e3b2a27bc4f709fa3722880c6290bf543fe301852ea1fb318412a8c66a05740ac65946b985321ae287dc2a52075425619a909521f313843134ff59fea141287bc51f0a422a3a76fc1ff1dbd43d60ea90d8a1e7148481250f183aa0bba877c4f30a42401478550ed83aa39bc17746a58a42087c35290249ccb148c56e8e65043d412628f84f30a5e1d643af8713209143ae71d80baa1bb13cc86e50e982420562873c20b04120562770c1eb0946126c77050498e0a4122872c4d90a09438e2908736a1c313cc2d7507f894641fa86ed0dd0a5d4016802852ea1731b3436486b50d7e42e413e50df8ae2171276fc20102b11a9e0ff8294832714840c9821d032e067476f41938d4e373436086c9059a064c1774e658e0a1aa25f0cbe1178903ee73282ea81eb03ec00180f4a1bb40142d5504f8546413a34fc5230d3d41ae2ce906a87e7177c1f94d5d8b4635721c3c5e3070d3b3e1e78ece9aa70ee46a94fbb882610ea7d8cfbb06192d167d88b44a1b7399417850d99cca0bba86bd0d718752cd60468b34a1af31046188c25184e1d946164fc7808e3f1a86ac04f1b69434e02380491945434625d84b71a59159639f85370ac927d615089f49b8f0efc6e350cf806e367a570c50b010a2b8404c50cd89763762699c049008e34ca865c2ab142543267198e3e97cb057c7424b0b82c2057c5854a4985462f924ddc9bb1491431e0e890bd85560bc27accf5905e126ee15589baa04b13cc2974fd79fae42f415589f69177409445d50c582c2115c7ec50c385420aac4f9502585564092860c1d91c4d38be71782ee944f0abc83a8a26a17f0fc421d4a4994920a7c4e350bd9fae)) (q (ReplayFast.packedGroup 6 0x8c216810b09e619e443488991b861d643b682a71fa5042e17e830107461f343998ef90e5a1db4011810b067e10b417e82ff06063fac1ef8c4b029e101c2a9873989e63c2a399c2fd06020e8a33cc2fd060615ec083840682170bf4180810b0746235a085c4310047042c013801d00460bf400a830107461ffa1d4c83b0fba05843ad8642821719e41d486770d9a042c85e43a981520ea408c857b05fa0c0c1558fa11dd119ee25a8c0d0e650ea608c8679075202a47bb8027002a043c40f88910cf622648bb87888cf70bf418184070852154c44290ef108d19e61d480a908f61fc46b88119015211ec39c88990852221433c84fd0f7919e644286790cf61d543b9910e8e73046417e830303a6380478285531f4111ee17e83030af645721d4c0a905c20ea4127802705fa0054181810f0fd6101c2a98587049e35c47b143a98232161c0e882a905fa0c0c1768fc30d9a038c3b687390b59042e0e381cf0f6902a608580a9114224f41d488170552244425584990afe0bf418181d122b6101a1d4c0a9021624f445082a7085a403449a410b905a0ea420d842d0216454c23d892908aa381223dc3010606114c8ac88d108f620fa375c4f31151042e4988919021611ac8c186eb0ed60a9c81046eb86020c0c39b8f150b9a46121d4c7ef105a02a42558499094e12846b887e910261bac810876b1016203c20a880508d6148439b8f150751202e37590210ee61cc483387eb22b2202c22a8e208fd3206c054882d1ae212ac24c857f1dc61b3433b88310fd220fa418cee30d9a1db42ac8ee71065206e05484ab093215fc40d43a98b9a0ea23f7c7ef10e11fa68ac87e9125224c422a8dc08fdf20c43f7882c90670bf417f8301060641e40e88581080e038c7e1811108260e8c47d47ef8fde41e42c38589106d20c6416841b085a20c4438855910be21a48418ee690630a9c438482d89561264054857f09a220b4423841b111a11ac2168899106620c443e881f08b6073443c8dde90fb0bf41818103080d21e68718728905b02a441687f090670c0418185cf0b9a21f4229889090630bfc18185870b1221e2416c0a909a20aac41888991faa20b2418c0a909a20aac25584990afe10a420a8885111a20c433d87731fa520c617e8303080e105407187d7111920b6710845520a222448ac881e9037009c17e8015060605fc84847e985fa0c0c203841501c624743ebc1191dd11bae2558499094e128417f83030b0e16244028f650fe902a6054842d0dd51cae34e8e3e8dd702a4375872b0fd21f5c70247e9820e0aec3f484671df21ca4397873502521b4c38e8e3f00ca37ec75982dd10351fa674087b88e571bac49e80a90862106c490810705fa0c0c39587e91df21cb43b68f0b0e73154c203472b89e623d2375c0a9086224c437588e909e620ec8c190c88dd724d449880a9020e0bf41819159124a11a42e684070862154c474810b230613cc7d3410b85fe0c0c2c3858922d902a605486eb0e5620ec085882d230624d4498880f05fa0c0c8ac8407082e24942a9891910ea17342c387390eda459a416d183126a24c417e82ff060623a42799159080e10ec49285531eca11a42e68fa70b1222da375c4290e56007417e801505fe3fac03e8415120e0b743f588290f6a20cc3758c4b10620f4441649078e560b7441f48bf8fc20284438487588d611a448a48438956126425382fd09420bfc1818805123a1f4c48a807109e6316c62e47a785fa0bfc1808c508e5702a43958935102e071c49e88170fd2244415582f108521b3488588f48e5702a4395880f12621f743ad91830f4d1fe615581948f4f071c8b782ff06020c0c3d389251d66112c0ad81b30c2a171c20990af12311e9e0e3916f05fe0c0c23485cd02c2069c80f873b116e161c8b5475b814221a2395c2fd060210a420a83a3004e00740118015120e1ffc46b8f8311f50ea618083030ff102a60548479075119263698e3e87c70bfc18191688753374c17e8303075245743f543a99ba60bf418183a922ba20fa1d4c3a90cee1cb480e43a99ba60bf417f830307523d94155915d03a60bf4181883302323e8409e43a99176074c17e8303080e038c085813d022e208a0c3c8a900e21f02054c817122224f40e987a71ba611dc23382f305fa0bfc181840701c6042c421901d0e5a1cac33b87131b9644cc1d481870eb604f409d82a3005a22fc43a8f65124210ec3c48ef7067e029405080a907c61922488c2ff0606046408b91708eb744cc17f8301060624b4759844b036606d430a85c70c2e104c1e6892112223d6c43a43a9908644cc80e872d0e261ca423b846705fe0c04181875b1d66112c0d981b50c2a171c30b8413079a248448885871d9637141d48736a267056c0b08eb31259374e2a98dd3102e24f480e872d0eda0aac17f83030b5a3b9c2c491709ba70b742a9847706020c0c6e9844b0eb60764710872b0e6a1d04369913322fe24a28b3c2ab0b5944ce176917f0556202a41bc2ff0606212c7b2885e903720fc40d883722ce17348714dd38aa611dc2e391331d661d6c6e9516785fe0c0c2c3858922cd44ce30b85c70c2a119c17f83010606056c0d981b508260f34899845b0fd620fc40d88331062074c7adc1190b0e3d6a899c5c70aa6374a7adc5231eb5374e8998dd303a61faa8c3c51f21b1) (ReplayFast.packedGroup 6 0x21cc2d988190cf2134c16a884d02f603ac15d87ec81d703ac157884881d7072c17686c90d7e227477f85cf02be1b2c3a086d10d061b3435a879703c608bc11881170d1203ac34a818b0bea2b040428ff70d461a842c8863f03e609fa34ac45b08b20614432885910c21c0442d8edd0f6d1a260e58fc082f7072c17686c90d7e3bfc36886830da607b40f5827102f6038c4328e0b08b22164430870110b611b428f8f150b020a3c4248279193d19e626981ed03d60a5c13881070fda0aac14f867910d916ce2d9864905ba2112324c1eb054a0a9c14c87ed10da0ae442445b385d61b4439886cd0eda21cc16e82d7109a1edc2d98ef910c916ce42281ed03d610ac43686b31092416c42e8fd308522142269c4d30b66192416e88188cf345ec424464989a621cc2a9867910c2192431a467989a616cc439855302ce21342e786790e55192632487828cf3059c42685cf0396116c43288590e0215dc42d886d08da147c33c88490b120a8439b8ed08cf307b40f5905b10ba161c39b86c9032a1fe414b8e030fd916ce256849b0afe16cc21588648c6b11648bf45b390e6211424d84ad0afe154c0f681eb03b216cc40c82d7109a173c2e586cd0d961ad43a085f308aa218431a88490cbf0adc8bd463582e2391c3f682a52112106442e45cb83da07ac1768ee3052e0a643f68e03109116ce23c887289a70b8440c82df108a16cc432915309a516ce422842d0fda41c42d9811910a2107442e45b3854a40ec03887b689a715c4436417b88b61e0c0f68e3f0da21a0c26980e304e2154c8bf85f310c2173c426816782f6059a269c45b039a38248628fd9109a21840ad8166895707740c844a7838e3bfc22d86c50e62377a206cf4521610f968818fc91d950f8e2d985b90c4d0c0e5988a5308b22ca2180d14f1cb50bfe34e82ea85fb134c86a42f38a16061e018878682cf07b42f382d282cb221c47c88c51e2622aa098c45b0be903467f182e880d307447e04023897a0c3200ac0230856008c03483010866203c8b788e9002a1f743ad8071039e2b9427e4069a01a005601184330029009e274820e802b008c21580150f620754713880e802b008c2178014803b1484375401582ca0bfc18181671eca01a400a88c30f92215446f80d1039e028423581190c86197c05e401580d2059c139801d002a04b403e829700460bf409885bb040645ec6188c4109560594013824b049e008c2d282ff060612f40c385630a6e30e20c3c7631b0a30a48588c3282630bfc17e801d002a04b403e8d5080d301a43dc807110a901a6034801d002a04b403e813105fa0bfc0b1c2031aa104de1a38d3c826301a40f78131026e0bfc18181671eca059446187c911be11ac0508521043e1aa40d380d182d2057c4719159105101a6011801d002a04b403e829700d201c442a820f09d2200421588e880d312ac0b2802700460a5c0b3917b0496093c1108131026e04d4139801d002a04b403e82fd0f8a0f8c3c887c90f7201bc034820f09d216ec0688163068632820b1c2ff1945034623582f3030e084410c84a701a23b342c7840d22561c62068c46b0046169417982fd05fe1a5c34a863f0e7e058c34480d119de34241f284bd0ac5129e29090b10d2e14bc31f875f02c6069a0c3c2fd030e0d0c65b418785fe32e20b3c165053e22940c387c11096129c38e81d10046197c094872f1df222dc20f88af08d60464321816902be22cc8ac882282cb0a7c0b287c11096059c45b8301030e114e77c86630e390c06217802282cb0a942e586790c6a0a9416a816482cf10ac0114165908e008c181830108a60bfc7b28875111a0464448875902ca059c3818ac50d521cc439947038586008c381872f0e651c0e291879905e604a4381876b11323b0c6f3871d0d42019c035863e8ed7008c21a8e3111091d660e880230c861ca4399cef922f91bae0f7821e8cf318d4152829705aa211c44582ff06063d9444681190602114c43a80230dd606ec25081ef06060c04229889103a20bfc38a86a90e6219940d38161103e19e41e2860f1df2395444c47158a42087a375c6eb0da243c2375c30105fe0f1c39886650cf3429c38e889900e20f4c442467582c23d8231ac2a50b96028416a88468b970b543de44a7909602843e044a18b320a4a24cc03122e511ee2e585c90d190ea62c482a10b590b6e31a80748217074417840a98c3a104a011c0230216204c3f081cf10e202a4498842911da0bbc03886d10cca1c72054c023117e008c085881301523ddc49482ff0606403445d8d711eca11ec48e90b3107d042e01187e1015210b4498843111da429c39787550252076420d891d0bd63fac8ba87150a5a14bc45f84f1017a02ec6c68065068a1e9a011c10b0836008a085c3a905fe0c0c0118f6505b6042c45d82ff06063d9417e90a70e5a1db424c8553080e038c25087f520da1ff2250c1d905fe0c0c7b28f050222045c20986eb0b023e7a24cc5ad0b62162437543a9882e008e011873311f50b6e25384a1004610b424c84ab082a201421488df09e645e4054842d0852105446f8feb1eee0c043e9884300e2315a085c0230152246420d880f05fe0c0c7b288b70546045c7bb89250fba073c085867515d2105c474410b8fba1d6c2348643075205a416d88cc8047008c216810b0cf210c447446798152)))) (q (q (ReplayFast.packedGroup 6 0x1f477082971fc614ea38cc0eb0fb624bc47284f30a4220621e3c3c7085e43043ed88e501d61484050865f116a07ac0ea82991f124134274806500e2083c15f880c8a7738ec29d46a18176193e1e78e3c8a7703ac012801b0042004c3e588d50dfe1ffa1e3c01b03d6004c21a85bd087216ec03e820e835317dc744841507f20ffc21481a9035a0cec22783c7074a0e52291c1c90d09107e2c09087115508be79c8d9b1b2103a636887311df102ee86080eb0a42078c074822f014214ec20f890d0f4624cc23690f51cd6075487890ed0a2a1b4436486650e0a373438e8e371fba378410f80bb005a011c04385230136193c0d3441f845e03a4350841f105d1a86214842d0a760b7416b822f01d21a8407590f121da1b4440186650dff01c438e46a181d6028429081e311e2236446088810ff61e7487a8e6b21e211b42e782a50a2e14543648ed3189a413435f8f15042200b4023809b0c92193e88a86528a7703a43db853b05c220ba29dc22f01d20b8420fd0f121da1b4441387051c6e0dd4415827b87aa0e82117c0e90f661f3c11787da84c70b843f2422f81d6006c00982dd0f7608bc368870515ba0dd43e5842d07421eb41ea81d10f8e01f4215841f1dc108be0f681eb05d63b8c14b82990f5a380c3df40e981d61484074822f0f9e1f6c3e1826304f61f92267c5870552408213dc15f01d602b423681ed03d6072c17786d10d923d446e68f150222087c2c0827b052a1efa131c79302fe03ac29081ed03c617ac16f81cb0f761dac8648e6905de1d6c25986d10d921c146e68add0d3e2b1428684cb1b5a08ac642422f81d6028429081ed003607ac251822f0bd60b7c86490f51cd643c427484b3012e1b4436486651b9a1c746f0821f00ca011c2859139099a083c3a487510e96365c6c2864f0c6e37c40fb827304620cfc8768345067222241118ccc846313d41318074845f03a40bf82e301d6028429081e303d6432487a8e6b21e213a42598095012e1b4436486651b9a1afc38e8de1043e0194023850b099a083c15e82af0576133c29d879f118e22b477f822f046236d229dc0eb0142148487886c91b9a087c36886650e3a011c6f087051cd6025c04a90f50392078c23690ed1c6e3f7417c853b02be057473b8f2a8a7703ac05090f10d92373410f86d1034e148c3fb88230fe5148e08b81190ef1133e0e480eb0142078c469890f0f5236b449c88bd102a057c23685d1203d03a607484cf05b224cc487890921e243b447884e387aa166a267c2d90fc903a607484cf05aa1eea267c0e90bd605fc16a8523111103a60b382c301d614840e580e90f9e1f5423680ad02c2173422c8e4d05de1bfc28b86d10d921bbc3828dcd0e6e379434f8ac5099e138a074c16702fe03a438c8459121623f487890ed0b360f5447040e9858603a2271c53b09c503a607580a10a42078c87a8e6b21e2145404a80970da21b2434186650e0a3734074871d1bc2087c0238df10d4218fc17b8fdd0f3d20a60b382d91255208e3598f148a4703ac291846d103a072444f82e30586059c71f888f0da21b2436585cd08b2393437787051b9a1cdc3a085f30972392c34f8ac5099e14d4271481f8a423e2240dc05f18b120661538f8a902f1f4c0c848138fde0642407c0b10051202e6098324900b03241f647fd8946136c26c80630051183e30e860f0b8902ee05e80bb009200b404380751f1e026a3bcc77921611fe626e90f88feb0a9c83b82ec802b00548a2456b802a15aa2efc0150bbd1fc600a8b3a8fdf005457544f7802a13da2cac0150b291fb600a8e668ad300542b447eb802a289a00bc015002d1fa600a90968fc300547ef47dd802a3bba07ec01501f91f5e00a8a428fa7005474847cd802a37223e4c0151b05047600a811c824b00540924029802a00a2257c015095d1f1687e8c7a8f830b6417088248f7b2dc47ab855e8f7307b40f582b322f51ede17088388f6b35e417147b183da07ac1588e028f4f15dc138479980c243fa3cbc5db0bf51e0e25687828a4b076489e4393824644fa1c6c52507190d461a883928f230734703478b853a408a3c4c2ab20dd1e0e2ce878a89c7079c2714711853e1c423b9cdcd1bf11dae0128013085a043a3adc0ed085a1eb23acc1df09091cce76c8dcf043d1cae16282c68e331cac22d87188e5720d422a88388e331164491470388b23b22375c8a30cbe233a2f8c6bf0a42173c1658f15042617c428b87848d671b246e686d1014207546fc86a384f6069a34ec46b08d2244a34ad0f11c7e1eca324c2cb0c920b3232fc1ed03d6197a344c429085610b447889391f06205233cc0351e59192610987848beb325c1288cd88b970c441d142c7858e09dc13c8daa8b67160414a459181464132269ccd119c60944647441f8a3e0a5c7c482f109e61b343ef8713056e107c3df8e750fa109fe27990c883e70754178417b83aa461a075c0eb02f60b8440c417b81d60b7c422817b01da1fb421688650c9240320bdc8450396192417686cd0d6203ac16c884d04b22114111884903da07ac82d885d0396192417686cd0cee03ac26987d70fda04846ff829481d721cc2d9881901d621140bd886102ce0b8a0bdc1cb0b961b2c3a086d10d061b3435a864903d6058422c85cd0c6a37d473e818910da1fb412a82b9084e2124757885c81d7) (q (ReplayFast.packedGroup 6 0x9c00d80eb0142221c16e82d50a4220ac46281c91c7e057c36886c90da637346fc8bb50b9e07b40f58f15034e008420f4027803602ec01383cf07a6221c48082dd08f220aa013c0270f9603ac290801b03d60594415888711aa072486482ef09d213cc36889050cca0af438e8065041d059616e8886804f006c05d83d1004e1f6c3dd8e0508b60b743d9402783aa03ac050801b02ca1cc433280bd08fa0194075852103d6225447282dd00e220e440690c90576009a0b2c6d105dd01b619d8c4a804b1dbc72540218d46182200dc025058603ac290806d045a06a401080a10036093c05d81d505d63b4c62686d10d921b2c35f87410336067c17181650f3622f42e788ab034622c42348169034e3c5402686490aba17c20b2c0250586093c00d8021035208b403682eb0d921afc0cd819f05c6075405d8ebd02ca068c1e382bf1012008421586a11246387447041a382e20e0422683f707450596161824f083205920cfc2e10c52208475e87971069066e0d482eb0d9e1d5436486bf0da203ac2908021189a0754161822d0142006c127817f02be0b8c314819b0f3622ac3cb88b108d217540d38737009a192435088a709e2370a0cdc15f0446067c165402581d6148403681a9004a008400d819b05b21f0431486eb05d6068c3cb88c883471b24075846902c21acc39b819f8b8e17ea0cdc0eb00da08b40d480210142066c45e88d303aa0bac16b88290da221042348161034e045c08d8815084e247a0cdc1a90042093c0cd82e302fe068a0cdc06d045a06a401080bb074e059c16b819f0336078c41a84790856248a0f1c161034703ac7698521014239b487a904d005a2e220cfc0eb1162208417582271da5066e16b816700da06a401080eb0a420bac0cd86050d65066e17586cd0d6a03ac2908c4d03e21b243688ed30142078c0cd81a308d209f441a87a11cda43d4864904d0a2e08920cdc1d501d6148405081a70e6e045c08d85cd1226109c404406d845a06a4012802101d622e4290806d0336233c0b3892708d20b6417589390d921acc80b419b80da08b401288b90352008405d822301d602840ea82eb0d6e1b2448d86bf1d7a0b2c49385c71ca22412036c0eb004a148411688b90f4a06a401080a10336067c0ad829b05d63b4c62686cd0d921b3c0f886b50eaa0b1448d827f119e088c0af827d0b1a10944758dc31cda43d48268b7d00da0bfe3298f2c858b07b42c987372112171c16988ce853722e412782c1078e233c13fc16705ae249c0b0883c845b06a401280eb0042028405d83a703da07ac82d865f045a246c290846b03aa0bac76986cd0da21b24358827f034e056c162815f059220f439b8581052a06ac0c880e304b109fe0f581ed20b6197c48d811102320a3415a8810845b09cc075865f0dd6059c16b82d905d63b4c493883d1272089e368845902c217343778444835300940f681eb052e06a48bd8e03054a20420d4c2a503520a643f941a9804a10cc14c88b8804b0a9c01081a9004a09fa112c047005a0214285822d1ed608941138db4845b1a5c349863f045a1a32118c6371ed609cc118427f81d6148413f90050b6109fe12784f30b4a07b40f590a905fe416c20d82c0804b06a410482070b4a008400d80bb074e07b42ac80251612414c6b7827f09e603ac290812d05d6313436680470e2601d432386e31b0a3dbc7b58e7308360bfa13fc55b0aae169412781ed03d60b0482d827f05b20b8427984eb05fe0a6c3fd8dbf0852203214dc06705350bfe46d8dbf0852245a14dc119039e03ac0f190711da63f0c3ca88250422084c0738db484ff156448f900d0d1224ca012c24f03da00940f5801301c6054408782c105c2416c48f881503aa098e08c8fc2835306a465a81ed199233ac6348255190e098c3a886df1bd2100466e426396e2339a0d4c01b19d900860f681eb004206a43ef827f0f7e0a3c70185810f5a0aa4254826284ff09fc3ea81a90fbe03ac290829d0b123bcc3e182d705b21ecc3f285590b9a116417f427f83521f7c01081ed03d6059c3e1829b1c061efc14e827e853700840d487df02ce1f0c0f681eb0f5a0a6c15487bf04c60a3c2c084a985c241e43f2429b8446006c0f687ad0536098c6a382e11a8a1f942f78d42835310cc3d680210352197c3df82d70f860a6c1e3c1ed04ff088c66441a9804206a421982638f66093c01280130f5a043c0768c868353197c14c87be80430a5c17586cd0da21b2435a868300421f7c32f82bf0f7e1eb40d487c302ce0b6416b87d50fca1ecc12ec1610e0506a636686b5211210643e84021852e03ac2908021056a1efc2c481a908361f420d4c46b21121cdc3e1816705b21f542e687e48043169412781ed03d61eb4160905b0fa2161c3c4907904c61eca00dc24f095a126c1e3857f05c2093c24d84ad078e15fc25485530176006c01084a304fe06a435087cb120a20ac29d890101d607b40f58e0508ae23f40b388c521e239b415390ab0d9a061447c86b104ba416c45541a987a606a229dc1d7039220e213fc3c70aa614ec075827f0f8e209c47590f11cda061415386cd0d62097a13fc0eb0a421c643ef827f0f651c66075852121e21b4436786650eaa1c7481280711022430421687188a77093c24d84ad078e15fc25180bb0036008425480131c0a1c640d4842d07a2) (ReplayFast.packedGroup 6 0x1b5c6c290b117563c0c5b4402180420e445e281b917422e9c1ff8bd104222dec5cc8185224e095c07a8766804300841c88bc5096e06fc01b8b691f5a06c47e28bab06820c1c709838e83630e445e284b7067e06c418341bf87222f1425b80211b521b7439f822716d23f145d58341071e2f8420181be871f06e45d08391178a1844237861f08e217145e885a904222cac59784551aed0b1612a8e10844f0cfc1c88bc5096e36a40108b690362038c7e681bf83722e840108b6907222f1425b8da90db218dc37086730dae36147db84f50b523c0c5e88bab07f242c414e82c4836306e45d0833f0db218dc1c88bc5096e3edc5c184f50b520e3a010c39100422e0c5e281b9080206fc5ef83471d4200c478486e103622f4a0dfc39100422e0c2008bc51f6e06fc2d48e93174d06fe1c88021170610042018bc517ee0d1c75080311e121b845eb81b18ca22db20d4c4d10b522f420cdc3910372184430f84030b8900861c881b90c22187c0718445033600840d883f90b8900860dc8ba100420c4419f80e3088a066c7cb802f00ca0e445e281a90c9a194433786e1044e031c12880f6835300bc03a8fb5035106c607181b1037e01940dc815908de11cc21d419b836206fc03281b902b20e4420f8be703360ffc5f8444581c606c40df8065037205641f0841f03720e445f0842783de083a20fc39103720084308846f08e6187c2e28efb08750f1e6cd87071ef10e462378475176e0dac1ee438f88062f42163c1b917410b165dd8dd117050ae601b8f670da9043e01c810e84ff061470c41e39f320e5a0dcc1ff08de11cc0dc827f03c616f47d941e396d22e5413f81b908de11cc1ff85bd08762e9c09682b903c62f1215ccba7172a2da415c8bab06863c2215cc47308ea44c213fc1b90b7a09fa14dc4b717b909fe1048bc5172a0084188833f037209b42188207058209cc8688ba7060e1b5c84e8b6882cb11c423981651bae2eea13ece8700123fca108c5370a7209f45dd41b9841206c40dc827f16f62e640c280e303222f4401086190c2211c45db83f7073208442fd8bcb0bde29b213fcbd1174e2dec5cc80e30eca101c13ecf971739098e4b3896108aa258a116c4b7006e36a2113cb6b1d422f62109cda3006e3d9a0f1c3471e11066e5e28be116de3a820b4c04505b5059e0e882628043084c23881d902d2008417686d10e623be44cc4021845a066c170802108e2084c0b382a50866067a0d1c5930532088c85c82ec82d3066c16b82e10426115458881690baa11d459c8471045a00847ca81670a3e1ae458081e30a3e02b46e28733033e07bc15c419b82ce1864308829b0335059e237847103462d14109822d22a6059a0d1c213045a11c4170802122a6068a109c46f042609f4587421388de2a7c161822708de08b456d8471168611d459b81bf0c3e0f6c608843f180e15bc1c7839103de129400f824b04262f6a113c46f1f2e09f45878473167a089c13f8b490b0e0b1436482ea858b11bc2388b430baa11d459b84650a3e1cda13fc46f045a2b6c7cb827d161e089c13f429b8ae217ea13fc46f08e22d0c0b48475166e11cc59e8ef515fa3834509811903a23b8c3688f51153d09f616c82d7033508b616f82dd0335089e0df846f0c3e0a5c113829116922bf414f84331425089e0df846f0c3e0a5c150829115f9089614f8afc84270a5484f4211976210fc5dd41f1933e11544cc41e39546115454e41a9808e2f8a0d1cef11699067e7e78a10833711bc238818983122d2c5a1845914b906260c48a6108aa296a0c4c45708b62d1a010c46f08e2008456f416788de11c4520416597063f445e84131896a2f42075c2a9216902ee05780b101f9009e12b8135017d009625e85ef0c7a0c3a010cad915b5006e00d8021004a1f9416f87ba804b008405d802505ba0b5416f88d31082057c0ea80eb014207b40f585211c7e1b4436489091b9a1afc6fc8de1004e24ac2348dbd0baa069c1638737022216cc45e40278e02430449940258036008407580a10176227c17082d9103a21ec0ea85211c7e1b4436486d3110e37346fc8025111e1c048608894804b17540cd4021803603ac0f680210f261eec16e82d50f661a543e181cb0d9a1b4436486cb0b9e057c35a86830d7e1d0470a82cb0422084c01385170f9600942f98be50312154c071803304e22fac15e82bb055e194c3ef87ad0f7e3a0c77540258176116c22c80250fb5009e2e780bb02623c343ed84590f96009638087d4804302ec00d802702ca059c16a82dd074e03ac01088251c7e11e436886c911961bbc6e687011bc20094464402181d6148405d801b004e05940b382dd014207b40f585cf033e075417786d10d921b4c6e68df9034620d42348169034e1cdc01081110b020a5441041a381d614840ea82ef0d9237346fc86cf0eaa03a436986d10b9e02840af81a3124610ac49381a90d3a409420e88e0835307b40f581a70e6e00840888581052a22c20d1c15f05de1b2c3a086c90d7e1b4437785cf01d6148423484590cea392c39b8ac1009a0be4324419f804e05940cf80ba82cf03ac05083a70a42075417786d10d921b4c3778dcd1bc237e40b382d710f6173c0cd888f033f0e041d0419b83da07ac23481690e6e069c010858102220a5443b41678bd60b8c40e82c302ce1dbc725888e82cb))) (q (q (ReplayFast.packedGroup 6 0x26a2455c4151d6922a602d80b290ef21dc014486190c22d82453c52114f522960188037184d1e8e3bb87a30581228e21582c09143148439d480f815e203a44fcc77184a3dac63141978ffe065a44cd09d0dad03ee29080fa912b04646d98eca91230bd417d8d56911f1f2414a47178e2e3b2a446c1710899222e6378f3918c9222630a861d0c42093206dc0db0491067e0cf8e04910f134415589e68c4f189c5974885836a07043b54881948a0a8452a487d830a2e220dcc021037e06e4057802890f70a641538b0690f32bbc1508b1c90ef047403148758e1a396a406c80d09a20a8455d48738b5212d401340f581ea1c62436c01901661ffa40ad093102a13423f2c1bb0fc921a643682a510d121c68658b4890db134415589ea90d30a9c514486585f60324413486188b22d7242fc56d0af212ba42ecccb04a633ea42dcc4104a630b22b3cd390acd216626c83cc90ab1c3414945679aba0cd47f484e105251046147841105191586386828e8573031c15c44898ace12242b0479d821a1e72428c459135921362908e2c90971ffc12548359e0220d2421c84306751a8e8808fdb0d4521268a680288f871f0c668484785060b3c0df48459a5e17bc69348438bd211c23c9c61d0f252106125907d083d1ffe06c87fe8b8b188430985c4907f40ac663483d991a344c12a8cce907719747984839a01a2b3a3e9d0990a8e036e06d80d90fa6091a41bc50f072920d67f782e28a2318a42e2450f8a1e1442419cf47072920c6155907a8e8f0b9c3a347dd8b321f723eac0350fa90bf606380850a160bf2417c7e1079520b638687ec8ff70aac83146b9a0fe1ae2254c037095106a601981a88abb00d47d4454f8a9e1fea0bcc1790ab920ae00d8028842307bc108482983923cfa413c02f1c71209601891349047079c88a482183a23f0a3eed0750fb90ac61588e5a903b197c6714685838e1a1240dc29120ea1f223d2c7a503d60a3240bc631181d1fb683a87ec902b0a94505481196660aac506480d8532358a404c80913d60a644fb4809853e0a9455f48039e320a6415289f0844b089450947fd95e60a7c50443f189ae136421d812508260fc43fe47ff81b606fa126c24d03851fee16882468ff310ec1fd8f648fef0b44130841e8fe7046471547f19b9a37ba3cac26f04ce1e548a0421180aa08423b5c4710ed50c0e1a28c3682ef0c0c0bb8a5708ae2cb23f4c7f108991f960d980930f911f7e08b902c8fb7115c58d47d5806e31823e9c2e5037d1f462b891008f9f0ffc1b947cb84ce3f2a3e3c3a10635009e017802685fb0bdc17e47c38a7234723e0cd39066a3fa477e47bf866a0cdc2498af88f772c6c58f8a4b08b61ede7028b1a8f672c742ac8b1e8f5b1eb450582a113e11eb614f82ab15e91ea68068b1a8f4f430c57f47a58e1a0a423d1c70d05291e8625e90cd1a611e7e25f85f7072117862f085e500291e76080802885a7178416947938c2a1e4a3cdc69520051e5614487a68f27144c386477f81be101a2f3c5e71ef91a1607686848ef30e141e4476b80420cea3adc01f01651d2e217843105811d1e38681c28e6733b46648255190d047e08f80628e4f0ac4738459f81c200a2126c24d0b3e12ba38cc943053e25da386c5a10b3a12ba288c51103851c0e66e8ce90682337a378d11316120d1c82945b78b6e17040e1441180be1042375ca83053e277236ace0f01f11ae60928fe88d6f317c6aa8c4f0682315209bcc430d6e04dc62246b786820d0c62346b3a17e3eea2cac5950b8905360a3814d037d1a8e27387cc8d4310644e4469d8c2a182c2e2465f8cbe323a34ac14902a606fa0fec21103f91a4e63b85a918f51a3e3f781be8c23330c6878c771a42184469346898f9a17ea33ac091037d113e3f8844e8cbf095c68e4659853e2c0a326cf2d0de22cd2313c2a115e5187e6d38aac858b0b1412444498892186628883968c2300cc38645f18192061401983c70cd603e213ec4b90a120be421f85370d1e124437a870b04f916ce01986591ee9164e0e185fb05ca0b8a2c6cd17030a31c22bfcc6919ce0614643455d871211320bbc45b08aa29420b9c17702e600a2208c4111d15048e09180e08a9306b473c4543815e0f7229dc3ef1e0101760e180211aa5016602e8059037d13c601981851b41137e25e8e1a895b09547fe44a98e4e378c0114475824a04247f34473855e1fa2010c021103511c601087f888df008440b43e380420f8a232c0211d4d034e01080d281ab008406a444580423dca0cbc021032d107e0108fe4872300847fa438f8042152219cc0210a850c1e0109094858f008469d42c580422b42116c0210fa5089e0108db68423008426f41c38042189a0dfc021038506e6010881b067106c60198c86835303140c080f8804300845e0419b897a0b120b2c53716f904c60068ea881eb0a644a2402181ea100c07a819b072200840968bc508de11cc098840107f610ec19f8165058e2e9c5dd8bd10a6e37f20b2c1b917420084096846f01ea066c239843b067e10041c88bc502623edc15484f50e8e1b7c1838ba681eb008409680f5083e3e5c1f083910c3e06e430885c5058e2f140b28271035103d60108b83058e04d41ff80f505462da47818ba707222f1411686d90efe2eaa07ac3ff058e0e445e28be100422e0c09a8ba7045a) (ReplayFast.packedGroup 6 0xbd40248343102d02261a38088808712e429c802f03c6137c86785ed00861b5a0e3c2f9011a3a92044c03703c5010e254819b038e1aac484815f095a14e406381e9006e0bd42db82cd0a161a2c02185270992407a021c043011218c22dbc5890d861b043b6873d0a56410a04ac15f1e1a39846be8781226e010c0d3400b812a019c00545278cfe1dd482141e383c6008a272c12d08ee10ea270cc8f005e30da0c0c2b70a9e16da022c08509760bd40c18181005a1da441286d7016a365c7fb85210a5e1d7c0d380c3008a44da0facd8903e90e7e3dc839e89a70bec4b044a38f621faa237c3530f7d11460d988f087eb18ac3cb42c58c3a0b121abc03b06ad001630d8004878b3f2c3d14291a0ea0a421cfc59908e50c0e68c830319fd09266b984af03f609221cdd0c116350cce01d836900f90cbe0ed8812818b03147a081a8865b13cc1f241c1853e01a2057c39b08660cb429383c506660f240578207073e13641cd832f09c207047628b930856437c2498f35093a128c0d681b509b2127c23783f50d3a0fe422689071a2d0fd60da888508a20fd42dc8406873f124c352839e87370e6c29383c903760f1426c84e5065a081c24e84930946215426986a580761f1a269c39f19c6019443c84d3154226742298b4889a713cc68c439b8a4e0f14199832d14220e6c1968527078a0ccc88e85270792233419683c509ca1364249849d093e06ec251820710aa1a942698249085a2e4a352c4d1158e25ec3528a74919b149c1e4849d040e124c0dd84a30e1a10b44664a11807610b403e49f18bde0dda46fc1db11bd0026019830d0dc219cc48e800901e526b602384bb1d420d1c26686d7182e12647498d85039e29247b5422f887e08ba4d4c99d12963e0c4cb499f958e0a945014999a28e349a4c3c1b5035a06424bbcc7f030a326a4b3c1251111214630b8fef1ab1116e22d885092c307a45fc485989aa21642824945824e0a32118c6d70dc21b646c28651046124f60b286d68d23184c0d784848ba31a447b542338ba208cc74f487583f621d249cc0351f5503e601b8f4b01f124d61b08406909307ac3ff86751092212a33ac1eb0ffe0a2433a8028858b183414282c48d4b13cc0508da711a21a92499c2a10b123c3c0f949318852292a3f2c7e50f260a4a3ccc799139124be26c892d897e3662109c2570425102e7b48f6f1e46102c5b6435780ae0d5c03e492ba2f6200a494cb93079523d61ac90e08a231664288479b81221e6a126c24d11e9231e46382a7054a2772493c52505e120164c68b1721522c7200bc0170581175e2fd87530bb2175c00a47538d3a17ea1d6c5671ec90dde79687532271029e064802f09961b8c38388610d163dbc4028377014e0eb2492c42b07b9248e79d88d88e5f36e47808ec682cb0bec0b246d58b5e07ca220c72f034238d2164c539018e1b520b5c1d10b0e03361558f5481170aac2c385210142073c08c846b218e3b4c36686d10d9219dc38981a70e6e050477b808b08820334164806700d605aa490c1cf00e20aac886904c923f133413e42178a16085a48ec0351d3627b248dc2a52059246676d8e3e922f38bc6e1491583b20744509491394260a9456d4911853e0a9455e490f9e362362486c3751c6d242e0e1828508c9242612a8ffe920f29f40c44711931226d43888954862b0c5401f49058fca2412143c401074507f60e1828703f924163c982949203130418d48fd8a424362363c4dd1b8d0d2627990250d8e0d223dfc4150f7d23ee69383451a05186630c83a282372bc4503811b13e107de26681f68c331e5c30c85fa91f3184464a48f588e20cea478c49f0e363bf2476c24f05c523ae6cd80871d0d238628588e08b6313cc2d848e996660a8457b48e5a13634c23d0c7a11bb1238e8608a529113222420948e189723c923edc389074518f60648212888f1edc52587db1631078e25e863c81bb0374048844703c5237e0818fe702b11c9e3c9872691b7106c7c247b59e021ed20acc40102b123664e4820e91af353c62483451a9522d63fb8d2d097234ba3fbc4b5096634c23f7d059107116be27985ae8fbb0614231475b8a5640d2336d11103b2297232cc6e50cd90b1645a82c48c47092c3ad86228b3f119c235846d169d11263f7859e83e307c44cd437f810a021c69f42b385561962015c2b30fb9001630587f6800702442244001805a00c463580651ade31dc6388363080a31ec1fe8c730a6e000c0158d8706360e646378c75087e0fb43858001000a31e413e848b0dee0dfa1f8c4a307e11e5615987948c9317f4324480b85ee202a3cfc5f90f3d1fde30b87f68fbf0a7c3ef48618a361474345445590c229bc538845514d523560078fbc91a7042407f802890c3218422d845716bd0a463f2829091a3019421348cf8402080c82548c7918e1342444c60d111123363d38ce28fd70484386c70d0fd5232e1018d5c919307ec14944fb89f607ec10748c78556272a353c6a7058107060e08625079122160d68884865b0cb429383c4918b1c6c0c848c398e200cc64748c1859e0b8a45fc62d1ca9089e0c7818d044d22f623f862e91772ef40c28b7e91730a1416881c28797203c1e548b78dda0d2a45ac2e5048922ce1af843b07a23e123bcc029101e1de2458c4dd1e7522be20a8b16915b25cc4c389a520ca)) (q (ReplayFast.packedGroup 6 0x339a263cc7b030a34aa196cd1f030a3242093c3110802049c196842b100618ac2fd854f05c217743cb82c10e66200c7f18979147e2b344f18abb161611a417681170da2069c0508a72824f049c263848107a218ac2fd85dd04fe049c315831700361a2426d85fb0bb208242b044c78c560c5c00d868909b637fc24281ab04120a4a093c62b062e006c3448fdb1bfe049c1a981fb09cd049e31585fb04e60b842ee831700361a242638fdb1bfe17ac18c8127036e363c19c8019172610540fd84e7066e0f442e886130fee188468d8cbd22721d246c281651d9a32a2310cd6f184e30946158c3b030a0ddc61f46139a5a30f425c86132272330a309c7491b0a3b3465645d1988234bc3fb8d310ba244e46a045d18e9236147668d36824f006c0fd812709cd0cb600d85d1063237fc31585fb0bba0c5c3448fdb0bb207ec309820906590f966128f7f184d0cb6315801b062e0c646ff8fdb0bf617642ee8689067e10ac0fd8613052e0b842e384e7063a0d5c0938221036e10541968c2707ca18844e384f318790f961f28c3d09e625945338119035d0f967f180ed09a236c4279897d1b4e29e2196c32d0c4a134431084f300e20f944be4625865a188403880ed01a2208436481190d7e186c4c5462181a21b2436786bf0eaa186c4e790f31401186e0af82ca865b3f8c19689c7136e13cc40f432d80e22594196895e824f241477e905b111e049c1c283368c2720b4147801f0671174631585fb0a9e184c104861b0c420f4480485d08c43100482c45d193c233ac63485eb080220fc2e884b919d9186e309820905c210ac26889e10c3610042bf46138c5617ec2ec831705c2184c20088a3003616544f084d10afe186e4dc892112b1184e31585fb0a9e17ac21582c113c233ac634840120a620fc3fb85d1836217162bf837680fb080403e4181822206fa03ecf8100f9000600081808b6f000433a45b380022122113c001044d169e000879a849b000412645938002242a2a8c001108d07f600081fc8a7f000445c41978002065a0dcc0010371143e00088428a1b000442544c9800220da238c0010ffd11960008840888b0004287444380021daa20fc0010f3d0536000814c881b000434a40598002016202ec00100b900860008020880b000423843e380020f8a1c8c00108c9034e00080d281ab000406a438f8002111219cc001083d0c1e000839085cf00041c742e580020ce2159c001060d08b6000822c838700040e141bf800206fa0e0c11b15de070450142ad8092126213fc0011082007c4364215839e1952109c9e5053227ca0fac00103b61a3a0e3d13705fd0046008823f103506f61e783a480130614004406d867e01b20dbc03d1f71062e22c85cd02c2072c36886cb0d061bbc3a09181031639242218df5019216ca0d7c1cf1d1e13f20acc4cd0ba101561e88484801716a464c400180160ffc0d781bd085a3d240ac800105be0b7402a8bcd177a11542d48bc2835f002c20083ff0c36189430981af036e18840c88592837b002c2008159035e06dc173819100aa26ec45d8b7680ab01545cf415980aa0004790800a819f021c2848ea480ab01541ff800a80ab2f340008bc3096a015426682970016079430d8613178e2ecc2fd8bbd0bde033c1cc8bad05f2142413e8bb90aa22e6c29c8dac819f033c58f84f3169a40342158b4a81e314340e3409b88560f7a000cbc70136082c00584c109d2033c02a81e505ca0b9c3488209173e2ddc5b38001008e03c418d8dbb07b200445bf83a7183a05645d68351172e2ea404282f7104e093c12882451735056617c80871f4503c61058691041206bc0de800b02b22ddc5cf82e707322ef42158bad08020fdc6bd8b7f0be22ee204dc20b09d2033c0058b7717662d9c00083df07ba0e641d38bbd175a021c7b685090df6366c32e874901361df445d84051799039615989f51439033e5d9836100150136076855c809701dc03c8028801707d45e1804b040e002c5b3404b973e2ddc06784c900f604b402a8ba3096e0bd417282e7006a053c5b18bc7172e2dfc295850b183a084c5e68f11173609d4128804b055a13cc2d38eed04fe1dec3c3404b810a015426686bb0d7a365c5be91370ce2196c10b853d0a7e012c02680f117d6057c0e48daa819f2e8c0fa80e516ee00d402a81ef041e13341738bc7019e2f342e285a90f4e149c1a08bb3175208544598b7f081e368c5dc893d172d033e5d1824f16ee00d402a84b705ce09bc1338b7f173609d42bb87a7019e2ea41a0840c819f033c2a0c8b30749033e204840f1772033c2a086af1ac903965d18b7701ca22ec2db8085172d16de25b89388a4f12dc74a40e583ea0b9c29389e080172ddc5d181f517fa2f0c03284c900aa0d1c266804700620bd40f282e7178e2e5c6ad80851d423a4c24c891d0dc21694096800b01ca0b041358b7e8a4f100c2e244c983ea109c02a421586822fbc5d441f5841613242db8b9b17462ddc274805516ce149c02380b7172e2f1c10480850a162e7c13a891703ea08522dbc2e505ce099475c4527806a2e5c2938beb097a20ea293c03500aa0b945b38b97179a011c0428beb04d2194c5cd84d31e9913261058209174601545bf8b67183a2e7c0238135178e12ec24c8213067e0d0c5e6892f175112b63d0836711690b366ed80f283c7) (ReplayFast.packedGroup 6 0xdce490895c860f10848608a5c858f16a4013428187320f32134cc9304ae34aa131c0510799092e1e386531e6d07b61278834835b098c22d89af08ae26ca06ccd0719f20d0c61f40cd9b9a1afc75f871481670b646c7407b891601ec15a85f905b217dc133807b0b26151c125846b09160a142de8281052e0ffc06680191b1e0b842a98209040e06b405980d918963d9440240d9880a37da059c24b01b200640f080b30d6506b603d820904ce081c2fc82d90bee164c2a38281019a092c06c801905c2122c3e7842903c202ce23883c30c4501ee133807b019a11ac2b8823519c501ee03d83ff019a151c13382d908d64554170871b0bf217dc3ac840d016612fc2dd8306816710c4822844680f70ffc066854704ce0b64125846b01b2455413482e109161c6c2fc85f7035a121405981ed040a168c874807b21ce110c6b0844683db06b430e8edf052502ce2fc80cd035a12142a3826705b2092c06c8019003e0ffc24581ed058e187414980b3040608041e1856906e61aca163c2e11fc617e406681ad090a099c16c846b22aa122c2fb8553058e081411a858119ce3d545a240cd8a8e099c16c824b08d64554170848b0bf217dc0f6853b090e11c458a859f0bae08142c9851305161684066820e8baf0ef413f459f86da2e4a29dc46b085a10c41ef448789020782183c431060d11ae2bc854704ce0ffc1d181ed0bee17e4245846b090e0e9416c83dd090209fa245c26705b23cba243c3ff074a0f540de82670bf20b8421882d903c209fa236c9771a9911ae3f083830e8d11a63318ef888cf0ee419a4007800e2282021c007008502560038094808b001c0224423800e24ca1f4c0070eb50f6e003872a86df001c6d5435b800e19a2195c0070cfd0ca60038fa68647001c78a4321800e3a8a0d3c007034d0c2e00386428613001c30442e5800e1cf2118c0070e7508360038736840b17e42fb81c283eb076c0c88fe7036a07d46fd41a58c52175a0ccc047099a08c207ec0531d89033625f82e5095d010600d80fc800f2de4185803508d2119c10680070082061422f871f0e461c1c36e83e91bd20c2419f8199176a300c1908c1a808303345da819909160c2c020855317160ecc1ac90e106462e145c88b65135a2e3c20a9130800f2de4185848b034a001c5c78b911bd2081436b400796f20c2c236846908d6119c0c2845f0e3e1c9439186e30cba1b747fc84870652001c4f64323976a0db40668199076610547c2420d89162e341858b7900820fe460a83e90e161b746f48c20840b1b8c191836f16ca08145c241a5861612dc5bc803506821a54186419996f2122c1ad8b80819b11a4233819906562ca40668a6909162de40d2820d030a2e02195c46908ce0664357420d976a11a4233846d03322d4c1d9830b08d2119c2358b590082201c5828bff06820d0c60f8b750832106c1068b5d144a0a8c5f441a586160c141d1846908ce2d0c0ccc0cd09162ed4303846b08ce06641ef83db167a297419581a50a76108c5c5453b96f2181c0c28bff0847178c86441a5891614ec5bc4199819a122c5da8b7908da119c0cc83810d4a298c1ee89a3067e0694211853b97220614610442388da119c0668a6316f20c2c01a86010f0e142c70a853b162506962368467019a298c2458bb516f201042a986070c0238fc36590f521921d042f185f3030a0d645c5419986160c141d140cd83320c2c18283a308d22ed4066819908ce0e041e78b290d4a01042a986070c0a106486e8b5c8333122c02085530c0a11a40cc81a508d6119c5a18b3d20d2284c4cd82ef0da2199410a8b1b08462d244388f54819b11a4233846d16a6167c24580410aa618140cc9069143610640668b548d5f11b45a98bb5079e2d0a352c46908d6119c2cf8b3d07022d622f1cb79061600d41a086ba86b72efc1ad8bae891b05c4255430b86162e92245c40300810c2e1ff804196f22ed40208bcf179200d425c8da9224a1b72020cba507ee122c5e48bcf0082302488f87090e423dc46054041974a2f241858bcf08d6119c1cc83510d4a12342f18b3d0082447c38487212241010620d841917f60dbc5ea80411832130426d8504808311b423584cb1e460ca45b980410665178e20a83f517922f3c1cc846b168217bc5df448d8732178c1cc841509191a96373870b0e46447c7b88c14891b11a42338b4289172f3c5e4846d1eda449437b436f88da11ac6f9435b810e11b4234911709190c8620783b3066e167c06e848100410c2e185836117ea0dac3528c2286170d845d286bd06b62f3c19f803506161b7439186af067e00d418586db0d361b5c3718bcf0d7a0dbc236846b06420c8c245877d16e91af65e7833f08da11ac35e8bf3006a0d641858c010dae1b6c371869b0642122c3be8c1e8d7b1a945d246bb8d2a0c2a352c359067e2f3c01a86bb0d4a300a35dc03506161b5c36e86e30e463cf4357cf7117fd123623484672231008e25e80231b3e1b6424687448d4b0d043c746959b5e3cf2348c03506150c8e236846b00920d0c19145a7811e169a347ce2919f51a261dd86248ceb07cc8408fdc8cab075487541f5803601e403b81f48c4b008419b462187a23952309c7151b9e06522eec337066a00640558efc83fb07ec0fc87cd03f917661038d6e824f0ffc21682df024d17466708ce5087e))))) (q (q (q (ReplayFast.packedGroup 6 0x252c0ea842b142a13cc48b89d2819b10a4501409b885e026c21984e908560c1448a90c11636284c17786cd0dda44a41a7409b819a10041ff809b08663cd401d849720062e4c1cf905481370424066843308323cd424d803b00ca0ffc307840101960c1404d881d15ae279456381d308fa1cb4376834b063e24a456a410988560ffc2008109033e2b6a084c0cd083210ac59e843314263cd424d83ff00762c6c032860f0802032c18282710212245417787df0d9a2bf4376823b06960f2c18f8b3682130334219842b07fe1004065827d044a09c401d860f04760a02066c3ff0d3a10ac20080cb0866440408482710442430458d8b4b1426245417786c903e2235c1128239041e2c3c0f785cf019a2a7a0f8c1f10bde33ac61f8135192d07c664c8ced026a3102084c42b08020ffc0848ac7033f0f7c40e410988020ffc065842b08661a748808109081a0fdc41a81f112260a940cf41f199d633b446b85ef03e201c450b4109a1822b6a036c257192d007605088011df213a400e8728807b02840ea90f1122e1b24274801d9b9a007410740139c0616747d7400d821a041411a842f020a043411a809b020a043411a842b020a043411a821302120a5c01c803d001a01b4009820e80db080c0fd84030832144403687ba802710ac01e83a5021200e4009800d0406357478d8403034a18e43dd42139222084a212c38307bd003e009800f001a234a14fc9fb053e2bb20a2c25318cd03f62128c31005a31aa048c14501f900a6407802901220f22058c2070416183a057c0b1078202bc19d41b1836231a21ebcc750066324a131c7d5065a35bc1ff85d9086610ac22e860f08be0f5c21983ff0c1e0e84131900887af1f541968d6f06d2230c1eb826384c60cca22fc42b0faa0cb46b7836908be0f7c461445f8faa0cb41cc88c288bb082c6b7428180360f7414083de887f075417486d10cca364c38e8a76865b31ac0198c888337132c293412583aa0492048c091037d060e2cc87ec81f30cb43454095818e03e2021c2550085022629c803505ea09543b280c70112137c254819b0dae060c09786ab012a2422204c2f9019d0cc62b881a4824b44b48bf40a9824a00a4407833101520f321f6c5590b610f9e0af8eba878f3c7c70f439582ee13cc22a435791b60d5a148c7930521098e02b826286f70f741ef838507990a064078280819f00b425980ce86f313641e3437391323a821b1c12120010ce64c2829f12a10cb62c185c90aaa08347fd4133873204ca18dcf5d19c907360c6818f037d070e01b9010836b40c45018b1d162e065408c858702d61b342a987132116101a099c13308564212099c36307be08241b184c10a0a136c1ec81b50636003c6dd8133228613a421681c30bfe3f8c71982ee83870b5418d80131b76070c2a982670ac23f8c48b8fe306e63d6455041c39fc609c411081c305de1b2435f83070c362a1a0e1cfe3122d06d61048363098236ec18d800f07be0f64099842d060e08d42bf41338a0a127424684ab072a06d442c40f383860b4419c40f183ce03c2065c3f70196348c0e680cb06a60ffc20080f3139212146b78c79192e30fc6988caf0a6e0794023837901920bec043863b1ea503ce1ff80cb039a1004204848b1ade31e464b8c3f1a620614064853707d61c3c38486730dea1c840798133065a0de668883511a350cb6043843f06f6457c22f424b830a0c1a0e6cd290197122c20083ff0196345c6388d6f1a3a12e42f78c8f0b1a0ddc65e40cb865a0d4c2008d6f08e20ffc1a8846f074e118c0e680cb193203240c2824b1a25032e18e80cb0bde14dc25c82fb186a32346878873019206146708fa5049e20f41bc8409083610641f582c11aea1c3c1398ca50c8a3daa1bcc4b9139232940f284cd06f232ec2484379830a17bc39f866f0e46157c07987dd0b4a13920e6c31d18de31ec065c5ef0a6e10fc1bc86f70e7e1c2c391855f07da0f9c22e84610b0e032c0e68e6488c735bc63a82fb116a349c6498c3b1a56343406485370a12021c7b686f70e160fac20489c919560df60f28ea4865b0fdc68f83f7065a34541a88d0a865b0fdc68a835307fe0fdc2008c73010e1424692832d0bde11bc1d3837d0dee1c8c231847707bd11be1a9846f07ad124e68b83511a19122e1a983570836121679a84931e7511c61a984c109b22404282800d08323c6a235c793051d116e2f080d4859b196c338818505990d9605080bd0dfa2b7213ecc6907ee0ffc6758201041633b413e839919ca339c6748c9f19c2079448f427d99d633b425c8c8700660d94100820b1f36125424b8ce519ce15fc6748c9f0bde0c1c0f284cd1f4a09f4127873319c21c6c1a885a710660e5472384ab0d3a41842a744398066061412544378de63dba1d8c705076110d600d8493093a21d2212c03500623092206cc2f1fda309a1e3c35d12590f0e0fc894486e72734375430786e60f1c1b983c3081a26fc4ae81d505e21b343b6830714b23f4c21b8a4a881b0f0c1838a591f0624c21b9c3c3055626fc8608a5d086e292c4ae83c3146213cc0ea8916860f0f0c1b982ab060e26fa1b9c373078f403452e4373878610844df83c706e6292a1e3c3c312ba107452e8425227626fa1e1d0c114ba297c4ae83c3086a292a1e1c439137e01c40e88a3102531c7409486cf05dd) (q (ReplayFast.packedGroup 6 0x6c014445b8036116a235c01b08d507f600d81fc834b006c0d24173803605ca197c01b065d093600d824c89ef006c3f2445d8036117226ec01b0ac1136600d870c8993006c3f4444f8036113a1e5c01b079512f600d8778896f006c40743c580360f12258c01b0f3906e600d81b8895f006c3c944a58036204a05dc01b0175127600d856a88eb006c27b4473803611ca226c01b0fc108b600d822c887f006c3e44425803612ba204c26d0eed0ff618c803e87e70a9444343ef9382287c48c89fc876311141cb83d109910cee00d849d094a0cec417842507990e1e6f486d7096e0bd40f388e109d60e1a13ac275009e07da1d5c0e3025e178a1cecae118c10e2621786a0870f14ac07c435783ca102207cc51501f10c7e18f89bc85db3f1c7b54045810a12ec022891c856707542984293810e032474b84b08007000c15942398bbe2cba0d5cd1d186e323c0218cd082f30d94468856e82e3385c1fc8d14804312f41a18dd51f6900560bc83fd070e42dc0b883891c7a00847f7860b0c2a08e44288f0107e60e9400d831706320ffc20089671fce10ec16e801b095e00542c981ab0b2900861c390b702e20e240bc8e3d047234e416e83f307fa3c044288fef074a0c641ab831709b2100410782970d7241fc25783ff060a149418e86150356164c01082ef0ad222dc36641ab852e0b0412382930fde13742708071087d05e61fb83a482e322341fb839c804317d41fe90b702e210ec8198ff11b0200842268615038a06ac1ba8413063a0b7440a883902f22cbc598899105da1fd405186d10c060ec20bcc179132639fc4a441799df23b041d5402187de05e47f8861502e2006c3eb84750042104a2fac23907fa430459043fd9caa123430583fb1fdd08e61c0888d04720e741fe89868bc702d40c8815b034d16ce2d98b30892b0754050849505dd17662ec82df1019176647487ad0bc6176423c88808bc710b431345e182862caa2efc47914a9176616e880c8baf105459345bb882a272208ac95b132a050c4c741138226045431f45b393222cbc56790ad1649066e1828d611a3a34646718cff0b52066a2d0c0351f61167e6ae826120b507360df81cd11820a522cec2cf037d136626c911b2261164e15b88c88a7714ec203458d85061f4a288cd5d0a2210ea298ce2f0a6114ee20c8dd68a0b28344de90511411138680689ea89b7074c076830689af3f6c1e6444180e21102260c4c10a0913562ef844e831306241888176897f12cc68d446d880233c21d4c2eb0d9a1db41d444638ec63efa224c6971d99107e1538a1c87e334bc67d83411a110f1e2fa8cea836f09940db434d9a32347468a8ce310e6323a194c38307990c7e29d8a0c851f006c42f41b580361122070c4e101c103963c38cf081c324b426d801b0b76450c25f841f078e038415784350ac1038607083ff036a0fc407085bb082a10b414784e906523f8c0728b2313261eb47c640e5915a3adc0728a1d14461a1c4fc40e59d6e01c410a86610cee1bb41a6861f1cae0c7c072441f8b76107a147c0e1082a03841ff81b506520a3c1f8c3d107490ca62dd82e105ba0f1a147c0e10aa613a4147842d1fc63d641558a0513aa43bc50c428f925a13a414782491fc638bc08e428f8aa613a414785fd0b561dc43aa858c851f147c08e83290ec216242c386d31c7e291a08ec51f0a5d03862dd84bf125a0fe41bc84030036450c104820b051e13540da83ff074a0dec01f83f1023a136c070428f83761524444843a81c321dc6fd843501c1070e0e18c88836b138423182dd09c216ec49684db08c609b423684bf07be082c1ff826f09ae10d420a842d051e154c274830703a644443d381b50b3a01c4617446d89c2118c136820b125a09bc26d892f07fe0b74183846d19e218e42c9459d9eb226722c9cd1b186e323c25d8d33026a1262270c36b06e20d7419f85930b3a167c25d840309c20c343708651186e33fc7da8c8e8b3f0dac1b38cf08b3b0dac68d459386d608246714439819210e22c7c067038d11060eb901d088230122c6c5ff0a5d15a6174900d0da21c142b4869f134601c450d456993b625c44908ab485a735cc16945558b8218ba29dc91913f5139621d80cb2025134e02484d286ab13041aa90e489bf0a5c206868f04ae322c1a18c8889bb0a5c806897e89531e24045435b822e0d6a24dc1d10e2e0bc224bc0a1039238fc24ac6d1007a199475540cd885a03321b7c51f1d85089e0af85cf06dd043e5c98ec5044e043a0dac1b5060d124610488ca8917346c6388cbd1a2e34747fb86f916e10d3e80d8ce284a31ccc1a78250828738fc0a18e4a843b37e474c821c87d7163c1f544638b76118a242c2670efd07d608181f488ef1fe416044719b7e2652237c4cb099a34d2149c2bd00024162009c0130525119e1d983a283d317bc82340cf85f207a406380ce88c7107c1e344618b523472196c7d5065905b60ee816c88bf1374233443580f61f2a008c01f0021092615a8434814f0bec05341eb83d6092206dc5b301b511766ff86a2818b020c06243c98f621c9a1cfc6290ea50d3e129825719090c6e18d8cc884a3326466d82510e6508e61e486171ca50516634814518f508961ba83a0842701c482681a1035d07c61e88d3883a703348608a12833f025c28b87568213160c10640cd819a) (ReplayFast.packedGroup 6 0x7f621584d083bf08940a141379c06396c03d8dfe824f0a3c1868cdc803f10a400f403786e632ba00fc42d05c2049c7f18037003e15c42bd830703a608d417886cd082a100c1728c8709b62b5a093c01f0ada15e40ef803707b211343158571085a15ec16081fd05c2154c03d820520b616041734037803e15c42bd842d03be0b842f5812707a20b640708037040e0b0486881ff04e60b3407e835f0d6e084409b435f858209cc14b8fe321ee0cf410890da867b30ac64e8cc306e632da108c50b227211a43a48cef0e9e328201bc01f01c2049c2b8857b085a18ac17085eb067a205401b8210851f1b6c34d8cb5227233aa108c0e10bd6083c2fb821101fa0a3c2838cdd0f0e33aa01bc0650a8608cc8688c87006e32d4634857f06ee33aa19ec01f01c210b41708fe303be0f4409385710af60cf4032841511660e8c1ba870321460bfc1b288c6867b007c07081df07a2049c20a820f067a3542174c29705d20d7c50589492152281a1afc0ed09a205ac56542e994aa293c0b589bc859b10547f482cc85cf3f8c18381d3046a0ba47aa86cd05ca2cfa00fc01f085a077c17082e707a610ac20a8fe305be0c1c1af81d286d3056465542e7803e283c0ef401f83be18ac09383d105ce007c30c42e7824e0b9c0ef83d1024e10b431582e105be235430c41df83be049c1d242e78c560fd47ed840705ce22aa0efc2e1060e0b7c74481c503be074c2158429082a0d7e11a82f10d9a0b9459f8b171242265a172c1190cee1db477480ed158e3f4c26842a3837616320cdc4590baa357c72e85370ac61d8c6cb870710c21a2c3ae889d0a9a1b0406483eb05c905c664a82571a5d00d6103835f06da0da41b8833f19e231c401a90d119c608040cd817119fd0a76127823484eb0ed46ac4171994e038468c84cb0a4e0c3436b8d8504ea42c46688273053a0a8c34c8171191d16b60708d6085370a6c2668201194d00866788c8f186e33fc0108d1c8b430aac0e941e38972078a254ceff1c120884850447188e22cc4254842d1419165e6e69106895312a40968471166210ac40844a9895226540e7847116621fcc2eb44a99532265403388f311de07cc36687130eda12a4127859716661684593816b093604640458ef7220614dc6c5867a8b4311c420a8b308b2f11c42158b30895311c4598842b15a62a644ca8471166223cc4778b330952175a238c99508e20a5c2cb8065003a2a622cbc9951cf6028454c4595874a0e8c1c083dc8b270aac08c816b1dee3e44034452381c2170c12840ef81de3e1a27ece23074502de34886db0d361b8432e86d71b2e12e43a685a11e563cb489c80b720e513c6076891c845f32446418c8d045e325a234c4bb1e3910fe21f828c84d310041348ce6883f346c179cc371a3a32f468b85ef05e501b60368d3087e70e3c278432b91f630ea05ec2e90da21994806902d1d62266a04fc09f0179078e0c285ef03c50bfe1f9841f110d09f604788a88467337410ecc2f043a0fdc20083ff04160c2210ecc2f080209f2019c18500663cb202bcb1f131a2c742918b1880530f2c02b802883af148405081d708fa39ec426880108d21ca439a806700d637346f08df90a16021410e815d9046057417f421d86560c2c7b581130d2d0576050815c818b04bc07680c5061505760af815d0439085e2858085005a01d416d86471b2e1a2c119821689c30dd42e54241884a090426e41a589e606943b087750b2d0696333867d042a068427e41a3886610ac1708fe309c20cc414b900d034a15c43148419144217ec16c85c713fe068c15b89f68b13039c0e344e1885601c419f81d108ea0694152903888eb430417081a514a6258c21989c500e2271448d8119083229920d2c2df085e06948608ace834b0b7c2b881a5052e0adc15f84e1218225fc8848abe873f15c431485fb08ea0e7a2b4c06b1711126e155849a8a8700e4756440b80ae448a1e6c34508150b3669c85dc859300cc16641e384aa0b220edc03103c5031601980c482af216c6174001857a000208fc2e102ae0aec21681db020605fc219811f07fe08241e685430732064415a908d067e0f741d382971ade15a42b5c83f107a19343e2456989a216bc17545438206076c0c8833f0866047c10482bb07fe0a5c15a908d20b213442b484f31ace35a42f78d6a879b0cfc21683df01960c0a197c3dd0732261c1e6411f841207fc0ab833f085a040c01f904507be0f744c383a3065e0ecc08f437b8a860dea054ce45015111a6234916489ab04341fe41d98396076426a456995a61b544c14545830a002a278c487037d02be1dd80ae89930e0426443a999f6095c64440f58e320a9407a42a185420ea2230c0e1041d0ca62a285e508490c26184881d191e345c68e8d151a3212d47df87670ce213c4638430986123462005c00b190d0c262308ce2846f10942268328828315ac3ba89890ad21f9c4da87e30b261c444aa90c70d9a41b435a904f0cee045c0e887750b1204f40a0878b200e16b40638047005e133425a853900e6191c35588610d1608dc2e983088b2715ac3ba8989136a10c483689948ad726242b489b50da635b486389b3085a25522b4c2a1136913560ea8962838722940e141ab8356346a00dc01b09a9012e00d804a8ac3006c43b429180360a42198c01b066102a600d80a88053))) (q (q (ReplayFast.packedGroup 6 0xd0e6d486d71b0a073c1a190b11851073e65c81cf1a0509fe3d0868f01b232dc67a81cf8bde08420c7c33f001a074c1ef84150856063610989a882c701040078fb90442100401680e3074a003406886cd0d620962007c0410176038c0bf800f041207fc20184011aa2020e07e8083184a30fc61d8c4118621d3461540838f420a5c08290d3028e0c3460b84990dc219740418c63033231da041c1cf123a19e405a8083198632741ad8372828f32dc67a8cf913e231aa082ccb119f634bc4d68d30801f100c20082d702fe010405d802d01c61e8407e800f19da01641108faf0a66339c65a80ff020a352463e855906ed041607f87bd1a9103fe61780fd19d6405405b8c6880b305141138939010a32d2007c2d7008202ec016805909d2003c85188c7100221a421488151e3e3ebc1e0400f8082003c02c820301fe0b5c0c780bb09fe16d42df8503020a03cc75c827f030613dc1c283b50c72267a082c02d078224aa02cc18f031a010405d820f00b2354400780ff1056041421784292146231c093c01d10d1041640a860f08560dec1d2839a817700d408740418862100405d8203020605440a78147080610b4219841b07f6238c020847108f216ca020c4c5020a040c2f58dff1fb6049c2ec8c530492010400d837b074a111a093c0fd024d051e05d814f02c502ee0a78151005a051c05d8d5101c20f0205dc14f02a2083c219814701ae3c7c805842d02a2396c30e814f020a18e41ee837b017615820a3c3af02a2051c00982d9075e3b542198f1f20161244216810308e216cc23c88e28027004c75c43af829e054410780e102a2053c096802d02ae089c3d083ae8783055c11383430d1e40541298ccc875f434c24c4127a1a2049a1c0c35904090dbe1c0836f13662d6c51581cf1cc638da1b7c36f011a3c1c4d54381943e2d5c20b8f0716a10dc61e8856686db354419f841911b10d961928806820f041c016435f81463e32193c46d10390c9610283a486170b54016416985ba00b2061c0b5061604bc061816886470b7c01640218042338a053d0d107fe22d2039c26d04d609846978c950086335a017c12d0a4a0cfc3ec842f082e26c44d382ab02321fcc24d816b021601a402486cd0da200bc03987130eda1c143238ef7220614dc25a80a685cf0f7431c42e598ce336466981e919a90b6e06482da859b1b4436487310d7e11f45948e5f161909f615d802c845741042be84010315089e42e8cdc844b0f7440e42178aee00b2102c3df08ce0f720fec701155107ce016810f172601b405583c680db01b467541df896200b20c9c513098a10920c5c27104a200b20aec1dd094904a61ee838107bd04261e0827c815b28b400f8a28811b0234056842b12a102b60568e04811b02b4084893f011a253c4a98129214606540c58955003e37044a8412982520b7c4aa412992a60424046894f127e062c71f40ad811a253c084893f08ae11644a8801f12a9023609489551282148421e8109127e1eac3d7815d12a2064c0168fe31c7e39a448b86d10d92145c28a87051b9a1afc0e98701129a02b45628add011a0b5432089470b920c8c29e861a8327042449f812912aa05744a889410a4210f43d587af1fc638fc73489170da21b2428b85150e0a373435f81d30e0225340568ac515ba0dd40468e410c82251c1158efe82bb04a44aa810908f224fa094c01f12a2176c3e882df21464032084c10921822542084c01f12aa0b74016842b12a6428c2ac82eb0d9a1db421485b1129101ae0ea82f10d9a1db438986770232395c881849b1dee01a4024806b09d60c9432c8da0805b04a4016810903f9028e051851f03aa1b4436486cf0cca1c143aa8d93075e441403384cb0a2e14545c384f50b921d0c10686e30b160c9a084c02d085a08140ae81df1592028c28f887f1106064c2d281d5102a278c0f985911f1219d486d86550d9a1b44364806b00ce13bc27585150e261c1472780870b263c8c372847b02121a320efc15d040a00b4490821713ce412420a89e883270574102802d003e11c45718921209227bc2108ae682bb0814016801f02ba11c4490842d13dd057610290f10d9e1d540ae892121e6085c4e5415d805a10b4016815d158e1c041e881df159905764f1887f1106081487886cf0eaa1b2435f8dcd0da219941128ac30b9e29cc2908dc31e2e1c7473681931bf20c8c277851500ce0574324422593c608141618a7321e21b3c3aa86c91b9a1b443328f170e3a39b42b48de0842f10b40164205840a10ac0164205805a10b4851894309a2042c2d78979025310a4016d0c10059044e01a82010876081c6ae402d805a044c4f58129085e21a208bc52103aa0bbc47e89170d9212cc0ac8772822710cc268843112fe29ec0ea8acf09e6245a016ca7b044a25fc0f986cf0eaa1b2435f8dcd0da219940ea8205067e224c44b852101421c747698dc31bf2260401680850a1612cc2668047042e05741858117022611220aecdf9008e0214016815c844b25fc0f986cf0eaa3c5c53d4205844a25fc102904c844b2b3c113897f00e227ac15f84d109e60754112422792fe089c53d852103aa07cc7c486c909d237342138df8844f00d41138433025227aa113c035159e1344279820b19d108964538f88840b028453d412994f625fc5678071039e04a20e4c1c9044d) (ReplayFast.packedGroup 6 0x28c4e890c10852276a051c1d50205027e86080b502fe04cc08c842f0b4a027c54a8a8d109e214c316842d05ae18844e880d721ee43c40518e32813f02d409981190856219c43180d113b6027604e82d701790276038817f03aa173c87886cd0da21b2433b86650d7e085405c809f033a068404e82cb05ba00b4152822901de04e2068c0d1016b10ac09e80bd085e02d40998a9521da2a9c51c8a9f03aa0bbc36886830232390c558825d027504f651c813303aa02d417786c90d7e04642e783e702be246454082210b320adc1908e0d034241c44ed40b5805a10ac51c80b5027710cc4ed40d38b9e034a05ac133023238fc36486bf0da2199434186cd0cee10bc54a82bd03aa01c410a80b9016a15dc16a8185095202f2099c42b12e104c620a896e823310bc08c801f12e2068c54a411988562ada030cecf00c22a9a07fc42d01fe2754490810588522a3a07fc42d0e02276449084291525035e06b80f701fe04143808a33085a22fc4ea89211551041651b842d117e27644908ab281ff02f487886c90d7e36f411080ff085628ec490842d136d040e2798559054e3d6207fc42d117e39541d2860d060a11b416e8fe7005a0ffc353834e81ef2a3c51783d1117e2a5c16e8415217600b206bc3d1151e10b44ea8921124a2aa2069c4a90aa617ca068c2bf03e902f606880bd139d0346860842d151102f64b480bd15164304544892108522a1205ec42b017902d60d080b5027502f68608a888177000c6434083883a2a6a030c90d0b95009e1b3802680bf271c5168919140101660c5822105ba0b5418f402781c2009c63d820301c20164127840104120fdc0138c99041631046768cb1198e017c692402787ee08242008059049e080c105802719d630fc63c8caf192e3314691805f810a2192013c401041635bc02c824f004e3094613805b1875009e25c820b080235bc1048059049e017c6348c6118ca31cc013813503ce142c17d85370192169407b84c11f3a19aa02fc4b9041610046b7820900b2093c101805f1906324464985ef0aca2dc202fc4b900b6347c66081e7010a339c06482fb004e04d42d280f706aa19ac869863080b712e42f7818503d20ddc65f405988020384104820304160c140168d6f081a01b41938133197609a41fb8057097217bc117851904ae1d242e88ce111d631a202bcc99196231ec6898d2503ca011c17c829280830d8c873401385020f2a006c62905be0b641c840058a06080c10584910942017c4874003800a10040018381001a0104098800500b60534201815100c2017c016834f059e004a020c403000a102c02081510862106c487404187f6000c20083a5001a0014205831d01c619b46788891008210642178f1b208a107a020c02d03a6010402b82a921822c6c0d2899a80af2d244ce8441163901060168417008243045a440418552225459e88f7132e075c245400d800610040168103074a0034007c1d30a4a0a941cd900d225202f2006c42f082e100400183a50206038c0e98525046a0bc43668677027a046459e8dbf132d000e2148401000a003423f8481082a003c14384fd00061892007c415001a0104081842b005a038c0e9823503a20bc40b3800e8083120400f8005085600b4071842d082a04c419b83d10776034c0e983070396063c3d98b1d17da2c5a006c42b080200b4071800d074a10b40e982351fc60bc40b38415001f1b3458b89970cee04fa006c401074a040c21580e303a608d40e882f100d21b3408c8677082a2c5c09f8996800b010401680bb08061004002800d04fe0f02006c005008202ec20080fd08061e841fd802d01c600341138157028a0c3436b800f19b6331c6848d25010a134a007c2270f420c340a2800f04a632cc05b8cd8801f1b5c38391630f420c6c147845900b1003614b8041001e3f8c01680e3001a074c06886cd0cee04f408c8057115e1ea202bc0e3082e10a40f5400d81c6010405d800f080610040028297041207fc02b80fd0f420a1c1ba800d082e10bc3a58429037a09cc19e8179005a0b8c1b785e70ab2115467a8d2708de149a006c041001e0a1c1ba84010806082426281ff052e00b4071800d056e117420c842b02362084282400d81c6010405d8209000a003c201840103fe020c16087f9003e0b8c2f3800c80af0414620400d88e200b42ac85e0800b010400783fb0802100c05d80e30442035c7dc8163090e09d400680ff000a073402b82870482423c80483dd0582007c2a882e2848301041e883b5000211da02bc02d07be0c1c00f842b106a015a0e6c0d701c6010405d800f08061004110800d01fe0b140ff824102c6121c7dc87a1005a105c3a58429050607340f5c1d32182059c59e41cd84e603f40de833d211e07340bcc5eb042200de61f8cf9006e34b2006c041001e10042018241098a09d40b18fb901ae3f8c09880bb052e0034107828706ea07ac85188c7102a05e40de82fe83d70cc480482e3070607aa120c27502c601040078fb90442100420180bb01c6080c104836b01fe20540068803066213fc27c85b50b7e0a1c1718445048103fe6768cb501fe337213ac0410176100413a901504ff08246a842758082003c7dc8163031e0a1c05d840101fa100c3d08d51040609d4139827f0d1e0d0c06c427582c6010400788d51d721cbc4f0827508b5)) (q (ReplayFast.packedGroup 6 0x4bc034813280e734b463c8089187d01a601681ff04fa0984135826d025e01840168069005a09b4135840680d3105c1ac826b1ade09b445a8261067e0abc7f1829707c2435c03990d3026204e417a830d182e126436b86e10db21b8c328863700d2172c1ba83cd18da322c6668d090eca340a034c0a1060e3b9471f86131cd601a436481e5018904e66448ccb18d633ec0f18cf4825f0d841a98d6f116a04ba099c1ab19e104c663c8089992e34c466c808919f104be3e18cd118e2329c6478d1b197a0bf467f41259b3a31ea08eccd118e234746478d1b03c6345a02fc08d0142271c02f89f9145a2804309852104f209dc0e44119811a271c5168119143901ce696807319ed026e04d80b4822b01c42d7899c8217242410d821907b504260e981d1122d041652a82a1148903ce0a5908d02aa06fc1a980cb0212106c34483a080bb0a1400f82e3059e0b4407983a1117a121c02e40f382121b1c2a884830a7d0056065831706a611143638351084a093400a85e8815303cc23283bf0151040e1718f0103110296141862f05c60b3c168823f080a06e204cc0a1014a026207fc31f08e20a7c3fe84a711c503de17782ab0d921fc41f740ef9e9e00747eb40eb9c0a282206ec5bd074a0e8c06e815509023d7c1b2843a81bb01ec1fc85bd0812099c2a3871b054606441f987b5076e023c1cb40d7851611ca02cc2df00b1034e19283b3081e120406e862481a339ec43440c3874601541cb40bd83a643ec18340b981ea114c40440b58b4212544ce409f862e027a03ec3ff07ee0c22025d06b00f201dc100824900fa380c1c986150c3a099c02585a70325028e15584950119027e2578c52813b0dd424a8114812f12547a74083876e0e8a035d0c1092a0ce2033cdcd0e29001e050852100ce01ac35486c50f02001c10f8ac10c9101ae34181a7025e3822030c09d010601ac041809d013e040c03090c112e2028c51c8e3f0d9e1d5436587410d921afc36886830d9a1db40ea82bb08622a5427982b3204a180c16a80bd01a617bc2d540618106018486089da8107018404e842d01060b744db408380c210b421489d1010610544eb408380c210b4046801f13be38fc366876d0106074c0ea84f31cde1ce415989d50bde0f441d280271acd020e030809f085a2772030c0610106007c4ba809f157224842148a9881070274030806b85be035a030c09f21820744035810312e2219c43182ab218e248436686d10d922a5433b86830e0a2a7c0518a3900c22ac422c816102863a148c08087012e105c0618e5715550186030897080d7074406880b50b9a01ac71f845902c2050c74286cd0da21b24092889b10520dd417c8509010e025c33b86ef097203ac15589210172047442b80c31cae020a05cc27b01720e841e88a8e81d70274127809f10d6066c16a80bc80d7034404e809f00d62484077406b813a027c077809d020a034486382ab016a027412780b900d603ac051841d145d03ae2148a9081731b242e6851f0b36083421183d50b0e29fc0758a90816b034404e824f017203dc15590c712421b3436486cf0eda1d5407f810b016a161c0b5806b22060fa4882410b81720274082c2dd060d03fe04e82dd146d02e6068809f1c7e03fc5598a9d124202e207fc0d11c7e074404f80ff067e248473781fd023903fe07f8429151903fe0688e3f01fe0aac366876d0d921c0405a858702d6440c1f4817b020903fe04f8aa1152e1c041ea859b155103de04e809f01df0b7451d40eb813a0abc82e8da5017a08848ab90f081a3027c4b981311f0610a44b540a385ba027604f80a3106200b408586cd0eda0344075801f013a255c51d8a3d1242133c517841d14690276075842901d6007c051809f026603bc435886f1572027454b40ef826603ac07f81dd003e034404f80a31062042c36886650d9a1ac40e8802d12422a6407b85591dba03bc6c9413381d6007c04f80a31062042c366876d005a25d44b983ed12d503fe07f896d0146047604f8aa112422a3207fc42901d503be1d5825e81d7034404f80a31062042c36886652182074408189711472248454a80ff01de03ac36640ef92e2364c08e40eb81de027c05190c1020625c44908a9510c6219c3b6883103a200b426787f501d6415c2c1858509de145434086e91e4619d408ec64f154d03fe8608a9e81a303fc04f80a3218200b40818789155605fc0688417152903fe016809f014620c408586d10d06007c07f897310d621bc55c825d15422acc3808aa921da0d7a07fc01f014600b4076809f1062042c36686770f1203fc4ba8aaf027e107454c40ff814600b43c480ed0d0a04c407f8415153503fe04f80a31062042c3668677027e02d405cca9307aa166c07f40b58e02105454884e31549028e016809f016a02e47f189b7118e02344ee90c105e2276c365801f0e82277c0e98559014618d44e889d907aa1c042cd89d4817310b405c4119a1e21b3c3aa86d10e0a19940ea817b1dba3f746c9819f023902e604f80b90207430455a40b9a18200b405a80b901a30a9c0ec84f301a206543688731214e25c44338863103214c47ac851b0a3a156c2ab80a31b5903468068a38816b02d421680d101df0b8406bd0c1156d0346216802d013e430455a8971014602e62188a94816b00b404f808d13ba43044ed801f13be) (ReplayFast.packedGroup 6 0x1bc1ce8c8280f701c415b8031049e01c4019805d03c201fc01b807b208a354479480b320120ee4000407b8b7a093c17182c3052e10642e083f71e0201ec167854f0002110c1958303138606b480483bd030206ba03dc83f0f8a40a482c8351201220f41d38dec80e3017403f8033006e00c41278297058207fc03080810bd610ec038905b1aa201ec8a84071860a3f8c21d83f70256168c209831d0a420bc480686cd0dda0d241a580ad00e226c2040c24f03fe0b040f080a5007e3544040843a814b093c0ff82c103c2139421d83f7063204ac2d184130103029482d405d80fe00cc01b803103fe10ac127801f05c63f8c14b82c100ba41146a88415090e11fc22f853f0f8201540e982f1022a02f202ec24f058209cc00f82e3058602040748061003e0a5c17586d10d9e19943aa805d21e626d437f8a2c80bb0a5c17586cf0eaa0184290852d0112095412782c10bde031426d88fb00ba3352074cd2f188234c46588c7b198e3dac2858d891be101fe03f8037006600c414b80f301d2106415b811b08ea0bac368873120e2023477c8a0881d301fc2d28037006600c414b847103fe249c36686c90d6203a46138c97192a320412f82590966056413c83e881d3093c89780e9011a03b44ad40f3885601fe018803303fe00dc03f8297049e0b0412789270d9a1b4435887310876416c1108259214e44ba03fc031049e00cc0ff8037052e018403f80b705d6136c36883a507a21c141d1837515ba29340768a0480ff007c238824f0102105403f8089192d01fe45a829705d61b3c3aa80610a42007c238824f058209cc07d852f018a0ba403f855906d102062618080806700c41278003006503961718f0100e60182045c10b18e901fe23885ef01f500ce15a82bf03fe00dc018824f085a01fc6dc8033080e03741ef80748067093c846838f1b720184216841b025a0a5c1ff80f30e5e22d4019830307ba0edc19580730bd60b6411782470a6618448078cbb0a321d243a88d9b05924584445407383b20e5448b4033849e36e46b788e300e6022c16c824520be0e9c01983e48117238c12784710b66419c11c407f885a07fc096808b00fe031e82283811aa102ce0e180310de2031a045c42d006e00c412783ff0f8a22d4472806907be0f741cc83a7107a36342f5883f05c60b0c3b7407f8062093c00480b6806f081c01b40639fce261c031815c8087051c67d40378062093c21881ff085214943a58273000602cc19f83150086022c71e835901ca0fe40ff81190aa600c412780b7006e0a5c19e807f0442096c3588e8c80ff3f9c4c3806321a235bc0bf81b5001201fc0738104823330cc6518d0506e633ba082c1e705ee04142ae81db184904166188c6b21a6071a072c0b30062093c0018431011638f40ff874b04e6010c01b89351ade05fc12782d7067a363c3e2855d0271022e218842f052e02cc214841702fe022a04ac55d0f89022e0e9900d120623fc4cd8b49167a022c0304043849e000c6b78429067e0d841ff831103a6345c2568d1d1a32329c61b8d1b0bde056417682e122762d2a004c0fd21a202540828009186233dc67c8043199632841648223008e1a5c0fb40b7a1a235bc6138c81192e32546308c8903321a42059c031049e000c0ff833f01ca08840978431016e02cc1d284da816f35bc6138c81192e32546308c89190602dc4d640b388620d64018824f000604bc86880e503fe0cfc3a58429085e09cc01b811900f602cc49a4119849e09cc2438003007e35bc1718555058608fc2a8853f096e14a421a833d04220464044812501da2e2208cc119020a15643198cfa825f00c41278003023b0d84188807481cb00c40ff811d0862434412780031ade0cfc0638f5f04e604bc2f58037067a0844285835901c904be12780031ade0b8c16180370086452419e86d70c66361444f40c7849e1f1488988e5107e031c34885eb0dae0b8c6cb8f7a823b00c4127800306c20ffc82c410b9a5236346864105984a318c7848c6a819f1674286404380863222063d11311ca40dc41f4095987632ac7848cf481030f140d9808080eb345c638824b191d00ce86980750c8e192c37186571ede340c6458cb9006631b2040cdeb05c501ce6b78c3d192a32b46618c771a420794023808505f60b6a021cc6b19ea21f465b4031840e010a012c031004a17bc2478186808700b415e82dd005a09b4021802d04c209ac034cd6f0239010e016826d005a0204021902f04c209ac0394043805a0204034826104d60b7c07e88b50272041486b834708e2022402184c7012a336a021c5ef00863352040c02d116a01a413e82af1fc607fc14b826104d635bc0408c79195e34c466c8c971a5214e406381851e4e377433586ab00c2042c6624081805a0b7c6b78081020a04c4097835105aa018465d80cf028201c436a805e826335bc6208c27184a30b40f18c3a825f04141a288fb18da342466681e31915041663b8c951a5e335c0f18d26810335bc040847106a2145442280c5019f0fdc0928089019e015c69540cf8bde0b9465584930a72033a040cd6f08e2211404481250102031662085ef1875022664c85ef1925020629585150102131c0824081a1a617bc2f68d031956335423782f703ca14e43c280c706fa0d5c405823101023e4a034c02d04da09ac130833f03fe)))) (q (q (ReplayFast.packedGroup 6 0xc2c06f800900ee080403c820b064610b4317830b02d20184001841b009e0f7c1ee802d0992143a027c001061100b645a800307be0f741cc84c9074e005c039808b1976049404483d71a06349c6558d1f1a560dfc17b84cb03ca013c7c84009885a0c8c0b4812d0002000c6fd800901c201c4230879907fe434401f8d51005a03ec1fc812101ba07e43d2812310560e2c3dd4009885a05a4030800909d2076448b409381d2062a016c5d900650026000818b0a9237ec191842d0c5e0c2c0b480610006083c004803f098a0254145802d01ce111404940959ade3d0c6a880358bb2008a004c20f031637ec01a81fb012a152420d83f7124600241ef83dd207a08da01ac0df1e8600bc181832b07be0f7472c8072805f17642bf88e2804317646438cc9057208ca000c2090001006668d82f319e1000e01a800300ba0082001c00300420404281806f08621404101806106d6338c01783c309ba11ac0ef842907160062010c00301c20404001802706d60d7401041018412000a018c24f0061015e127805681cb093c08140d7849e0392067c24f019d00b606b802c80b301640164041849e010205cc24f017102ee12780ba8097012c01640fb845600b207bc24f03e503d626a802c81e7093c17f40f18b3e00b2075c24f021d03a6242802c81b7093c06d40e7894600b206ec3c90059034626c802c819b093c40440c9849e2052062c2710059030e2ba802c805700ac01640c1a0aa00b205bc2b1005902ce127854e815b1e5401640ab849e03d2054c3930059029e1278ed6814b093c7e540a188e600b204ad06b0059023681f802c8103093c38d407f847a00b203dc23b005901c6133802c80df09940164069820200b2033c10d0059018e137802c808f0a6408b4003806a000a018d0a30142034200ac2ef0da219943828d7f15ba02344d087fb1349000e00a8001073e000400a85eb05be000c6b78031003e0184218805680630cfc6758cb519c6142c1b0878719b900562178015049e0cfc0008429008e4344030843100ae32d405d8c690062337404284f080af049c851404780020c141ff8361064d00562178014806f30dc68c8c8f19fe12fc7994015805a00541378001041e07bc16e806107fe10c47f1803719c60e942d082ef133a165c3644037808e0f541e7803709c215ba023c0b50afe0c1a01bd0c114c6125c4d14031a1a20cfc67183590065005601682dd0002083c0f7801508621004262802d04ca018419f810d08520094017829106ea00c41d2801880633f8c030856f00320f3c86080310556286a012cc2f19d633b466e802519cd00ce6178cdf055a337200ac02d05aa10c42148014805f025c03040159ade00040c588b5041e00b419f8313062a047420b801509f608f406b8425004600bc1c688ce805f3f8c030820f03de00641e7802f0063018417790c10d923f84033402f9fc6062c11080f6801700bc09a800b192900be61e85a91881008e6748ceb196a33b46348c8719ba0e1c011401983a6430424a802e802b01841078f4301be025c6178cb518d2321c6728cdf19ba079c04280c903b500261a68c368003081c00a80090856031c018803700de002421585bd049e000c00a8019060601a400783a10d8e000200cc3f7006200dc019800908561064127800304c60b5c05385bd002a16940bf83df07ba0e641d3801703fe0adc021801908be00042b54019849e40a419582470a66006447c4043984a03146c68c34803332ec1a280570f7a32e200ac009006200cc127800304c6029c2de82d702fe005420380431b1e239404a883e802b00dc019800905c216f423880151a3a345c2f78d1a802b00c401b806f00660024170801507ee093c0018263014e16f423883df0732005c28a8845011203140ff80190bde015a00cc0eb1a56330468f8d0d1956039c29b80f0802b10ac004c06f006600dc018824f052e0b040ff8009002a0b5c21d812b0b46416c6c784130032081482240198876168c095824f05ae363c209831d00c20c142908349201a28a410989b0802f325c6948d2318f210e46884015806200dc019806f001207fc1278003091a0b5c00f80a705820a5c20a84ab02de114400a83ff0812354471283a3031a033200ac24f000600542038d8f0de1005620a824f000635bc0bf801507fa018c19a83d11a36345c68e8cbd13e231c200ac24f000612ac0b78061091a077400f82c1052e032c81483030656088414288c5117a0ec429982eb01f61b3436785af19761ac43aa825b1b8617bc2af84ed127624dc6ca400980de00c412781ff058200cc01b82970012000c21d905b002a0ffc06e800e802b10ec2d1812b05ae363c20980031ade0184170862f08e214940bf840709ca0ff405480c10032090c00a888d124e03ec80682cd018a049450488e70b1e2642004c037006201bc0ff803300c2093c001848d003e029c16b81dd058209cc14b841502da12ac7f3898702b605bc02383ff08120fe4055803f016e0a540da80090c1a005c061831d163a126c58b404788e20bac07d86cd0d9203143b686bf00e215647739021196203a446e80470c9101c608b899280df0afc01982e10066106c018824f006e047c21685b3052e403202ec24f000500ce018824f000600cc03f803700620174038807b0bd6068c2b8808d116a11d40768c27192e) (q (ReplayFast.packedGroup 6 0x4665a8c69017630bc675805d1ade083c7a18ce919be12cc17b8757009215fc2c4400f819a0074055400580121494030802b000a166400c8001001e0044001800100120b84238801900ba1694006806107fe01b4206802d011204d4023894880230ffc1fb90df01ca09a2007c00d0002083c0fd80190022000c004800f00ba00042ca83a51fce0e8c1ee91410706127429d4011801a006402e803f0002083c0fd80050b32314c00481e10006166402e90df11da00440b9882b05a6004c2dc857307f20ca424e81ed088a05dc1d187b680271a7430782510326023c06d40058032017400680010026009c0708005009d004e0008019001a083c009805d0002000c1c48d5106060ffc1ef860f065d004e0068001041e006400185990712437c6a8830311da0ffc1ef83dd0022183c18c801280330c8c01080090a4a018418581690832085c00c80310056008a018c00311c6002400084010afe00c406240238006000400688e30012008c07181c1004a16543fe817716161e42011c00d01fa00240008003018a008c018c22101fd006603080090a4a0064015c4e9122d006600180010042003420c859918a6243c10b860f005610040ef837b003100ae0068001041e07ec001802102d2085c307869d08321664629890f0012078447185a51ade031403d802b0afe00dc0018030805701fc14480c3007e064c068802b229616da010c02101c2009c3d084ff09f213a42d2800d00c2002400180fd0212010402180d90d1e18e41ee806900ce12dc11b85330ac61d9c36f830f196e1ef467a4043804e0c92020c0210006009c000800d00820c2c07080928083080c27f84f9004e12848bd8005037601fc31c82e7046e0f7a01ac043187d00860068001041e018400480211e8601ac0254021801a0004010840106d90086000800d041e02b4307869d03f6031403f807b0042000c1c4830300630f7c07a8280804341146a888f503250036006800900ca01840008113012e33ac1198c69196a021424a8e9c801b0024006816903c20c2c001900304022e4c0008031083200840718039045a10040c1817d0b2a0702010c26300621694006832302d20c2c0048003172601940008217018a088401080c101fe14cc1198d9f19d90086000800d042e031400180090162106401885a502d2400c100820b0b320284250807f18a600ec0dd80c300820cec212802109cd00c6004800d02d2078418580032006082c5c9800100620fec205822d00c610040be869d1ac204a4225403180620024006830b0006082c5c980010832085c06280b10182037c24f892300be00ec01a405f861603a2018c2630b4a00340018009200608040008599014212848bd80f1007604440018009041600340b4852500c200c40109018806301c411080310067320c6308c891932142c2ae86330e9a41cc2344031a1a2000c018830f19ee32dc67d8cf109da0f7c2ca8dd719e6059423140318dc21b74339865d0e7e0bbc36886c9006231ec63b8563091214d41f44031835202640d3400d80ca01840048001001a00c4675823318d232d4019817f0ab900ce0068009000603ac100820b00ca0184000811300ea35ec6758233017631a465a81b119d200cc285855d09e60b0c23480ed0bd6017a006c009000603ac100806500c20004006807702fe0b5c07b8079017208cc634855d196901e60008fe70941003610080030012082c00085710a2202c4006825080ef002400180eb04c6400c100820b00ca018400088ed058600cc05c859918a645ec19982d121a202f42ca807700da0ea46d486d71b2e01e412b8c7b0c66331a03ccc831e56318203bc78d07c50026219800880830f7468c829b19e100ce675823318d218cc65a400980120174020803304160194100807580060184290800100520a9c6758ce90466327c0d88c69196a13bc27582f50d22079428586d701f21e1a020c42d008200cc03c820100c201dc001820b00ca0024000807507fe0874128817101060fdc7c086150a96113c0408e4704d204dc1ca407580660804030800304160194004800100ea020c381820519c5020e43d8453014d01d60a481530006380c7c083010a96358406783df01060f72020c14f0067002402e80030012000401984e901c23c7c030818b0082071448b404f89be4052019c001006610b42a480030012083c20d89c91aa20c0c1ff83f711be0f7c1ee826901ae0e6426b4033800610b40308001001200a4153800319d633a4259820f025a106c0fa89c911c600cc1ff82690afe26642a286928013041c004404b99d230bc1a28cde805b33ac67685ef19cd00a624a8992801310cc0044021864a081403a400986460c2c0b48061025a0004001842d001201941058079040201dc01680711c06008400183ff02a60524317841b07f2012c19b88b10a1e0e040ba80288097000c2d683df0b2a01cc67a8d270682340a010c071004100b6004820100f2082c2168001000600b402580a9016e0c041fb861d006b0a04184402d8012082c45a8001031601dc0a98323085a18bc185812d0006037c016832d006a013c045841b066e22c4057819681170fc404585a9012a0d0464580bf1a01025664480bf19e5022e67b8c950c7a3482027c32d116a33a46438ceb19da32d466e8c6919ca0e1c05f4035865a00d2016c0010316) (ReplayFast.packedGroup 5 0xd14697805b1929006e6808cfd0be2322a009c013184900560038011004e00041078005000616ea009cc35184e17c461c4011800200240308005000e08042158003204e014c028830500ca08cc01d90031726009c1858169012e028421f83f70c2a06dc03e8305046612040df817d08960e6404d4007801a004c003805d00060014004800100220384027801d1af60a741b8865e8023083c6a89045002234e41e8829c80270034100800904160194003805d000a000400990a5053a00546b083d121da03ca00ac0011af60a746ae8540800f000c0008005002a001c070801b19ba31a465a8ceb19da1d34673401b80360fec0378003000200240308005001a005400380e10f42080c07e809704e6104434780d90686073c6508cf30d5a332a00dc00300020014006801502d2001c07080c50442006c00eccdd190e32d46758ced005a238200dc005000600040048061000e03843d082031fc603f404b8273016a0e941d1840701a61a3c06c8343006631ac0a3818519e900661e880b4800f10540034015800600248018201041600340308001001e00e4037840b087e025c381400f80ca00040078013846631a465a8ceb0afe1572007c00d00c20024000800f074a02d2007c00100c200240068169000a10547f1806508fe120405a805507460dd400a400d88560012003c20f13923542002c0090002000c00680050026001c0648ceb185e003c013820f19d2338c25983df07ba0e6418b83a719c231a428480871b1a10dc2f5802d19be02943cc400f802600240018005000e03240008cdd0176000400280090006004c00380c919d60034030800f18d2013465a4007800e0c8c0b48013000a00040018019080200ba003c16906460c2c00980030f7611c4000800900c2003400780050a4a238c2ca8b0b02ee006c6758c2f19ba31a465a82f5010a18cc28b88250b9e001a00dc0290556003a009c013000a003403080090002000c00d802700ba015c1ff8d6f00da31a465a88b5005a171200dc43b00ba015c675901519ba00446348cb506f23c7c248863304a20b0c57d4013801a00040098027041e0c8c0b4800500c2002400c80ef1e86012a00cc0010012001400183ff0802031401388b507ee10ec006820f00c207e40fd807b00fe13941d6808d06320e9c22684bd00360e64039803519ce34ac6938d1f058e324a009c009000a003403080010006004c274843b092203bc08480432029004e00680c6802330bc674834719b9003e01e8948800b006402e85a5001a01840048001000600140078ceb185e02ec6348cb5002213a401380e10a463374059804501aa338c80a83b90449))) (q (q (ReplayFast.packedGroup 3 0x42ec90310786077c14387db01390046030800902d23f8c0158007000243440088cdd18d232d404280138afe2472008c00f0002083c0f78007000600140068061001240c41d283a300320dd42b780a31645003e0018201001a003c0488003000a007c00384710002018c037802d051a1762003c007004e0004004800500220034009820f0006018400a804b19c607c40654015807a4292009c05d07fe0944001830500ca400c01d9027046601440298d7b0cbe1e0c24080ce8023001c2008007004e000400880610012005402583ff07ee026c013832b060635bc1cc80170026006c63d8c6118ee21cc639401b8036) (ReplayFast.packedGroup 2 0x1c2908001001608cc032820f0afe07bc626895a8017003c1ff8003000e0034007802700c200240008059002a002c00840158012003c03080010136000c003800d0bb2003c0048001204e009c04f839900f9004601e8992801f004400780070002018c012800902d20014008806f001a000c003801f00c2)) (q (ReplayFast.packedGroup 1 0x24000800f001a0ffc064802c801f002c02e8003000e0024000800d019233746348cb519d6021425d80128017003c2008169001e009c18280610006) (ReplayFast.packedGroup 0 0xb0006001400f800708e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24646 : (runProg 6 (evenMask 217) (s24646,get4 s24646 0) p24646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h18 h32 h38 h40 h56 h82 h84 h86 h88 h94 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s24646 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4088 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5000,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6591,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u1 Z195 1),Z4382,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1369,(R Z5439 u87 87),Z1369,Z1369⟩,⟨(R u108 Z2498 108),(R (R Z7037 u18 18) u82 82),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3452⟩,⟨⟨(R u106 Z495 106),(R Z4606 u38 38),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5624 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2689 84),(R (R Z7259 u18 18) u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3683⟩,⟨⟨Z676,(R Z4824 u72 72),Z676,Z676⟩,⟨Z1899,(R (R Z6103 u18 18) u82 82),Z1899,Z1899⟩,Z3018,Z3878⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4138,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,Z5043,Z1235,Z1235⟩,⟨(R u108 Z2275 108),(R (R Z6695 u110 110) u118 118),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z308 15),Z4420,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 Z1401 32),(R (R Z5479 u38 38) u87 87),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2532 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3524⟩,⟨⟨(R u79 Z544 79),Z4692,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1786,Z5764,Z1786,Z1786⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z7280 u18 18) u82 82),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,Z3745⟩,⟨⟨(R u15 Z735 15),(R Z4877 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R Z6188 u18 18) u82 82),(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩,(R u127 Z3062 127),Z3955⟩⟩,⟨⟨⟨Z88,Z4186,Z88,Z88⟩,⟨Z1274,(R Z5106 u38 38),Z1274,Z1274⟩,⟨Z2314,(R (R Z6763 u18 18) u82 82),Z2314,Z2314⟩,Z3326⟩,⟨⟨Z406,Z4474,Z406,Z406⟩,⟨(R Z1443 u96 96),Z5519,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2570 113),(R (R (R (R Z7198 u18 18) u82 82) u85 85) u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3591⟩,⟨⟨(R Z590 u44 44),(R (R Z4736 u72 72) u87 87),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1821,(R Z5806 u38 38),Z1821,Z1821⟩,⟨(R u49 Z2932 49),(R (R Z7473 u40 40) u85 85),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3774⟩,⟨⟨(R u79 Z754 79),Z4913,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2016,(R (R (R Z6220 u18 18) u82 82) u110 110),Z2016,Z2016⟩,(R u108 Z3116 108),(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4350 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1315 94),(R Z5164 u38 38),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R (R Z6884 u18 18) u70 70) u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3394⟩,⟨⟨Z455,Z4570,Z455,Z455⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5564,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2634 113),(R (R Z7230 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩,⟨⟨(R u15 Z622 15),(R Z4763 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u108 Z1855 108),Z5871,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2988 u42 42),(R Z7779 u40 40),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3832⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z4966,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2083,Z6458,Z2083,Z2083⟩,(R u127 Z3163 127),(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4102,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5017,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2189,Z6607,Z2189,Z2189⟩,(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩,⟨⟨(R u1 Z206 1),Z4390,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1381,(R Z5450 u87 87),Z1381,Z1381⟩,⟨(R u49 Z2511 49),(R (R Z7043 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3462⟩,⟨⟨(R u106 Z503 106),(R Z4618 u38 38),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5663 u38 38),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2706 49),(R (R Z7264 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3701⟩,⟨⟨(R Z694 u30 30),(R Z4837 u72 72),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1906,Z6134,Z1906,Z1906⟩,(R u63 Z3025 63),Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4152,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1241,Z5052,Z1241,Z1241⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6748 u18 18) u82 82),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z317 15),Z4432,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1410,(R Z5486 u87 87),Z1410,Z1410⟩,⟨(R u113 Z2536 113),(R (R Z7182 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3542⟩,⟨⟨(R u79 Z556 79),Z4704,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1791,Z5779,Z1791,Z1791⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R (R (R Z7288 u18 18) u82 82) u110 110) u118 118),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3758⟩,⟨⟨(R u79 Z742 79),(R Z4892 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1996,(R (R Z6198 u18 18) u82 82),Z1996,Z1996⟩,Z3086,Z3971⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4318 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1285,Z5125,Z1285,Z1285⟩,⟨Z2341,(R Z6825 u110 110),Z2341,Z2341⟩,Z3352⟩,⟨⟨(R u1 Z415 1),Z4494,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1467,Z5543,Z1467,Z1467⟩,⟨(R u49 Z2595 49),(R (R Z7215 u18 18) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3614⟩,⟨⟨(R u108 Z600 108),(R Z4741 u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5812 u38 38),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2952 113),(R Z7650 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3810⟩,⟨⟨(R u15 Z760 15),Z4920,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2027,(R (R (R Z6227 u18 18) u82 82) u118 118),Z2027,Z2027⟩,(R u63 Z3125 63),(R Z4012 u72 72)⟩⟩,⟨⟨⟨Z150,(R Z4356 u87 87),Z150,Z150⟩,⟨Z1324,Z5183,Z1324,Z1324⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6905 u18 18) u70 70) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3403⟩,⟨⟨Z465,Z4576,Z465,Z465⟩,⟨(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),Z5582,(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32)⟩,⟨Z2647,(R (R Z7235 u18 18) u82 82),Z2647,Z2647⟩,Z3649⟩,⟨⟨(R u15 Z634 15),(R (R Z4801 u72 72) u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 Z1859 108),(R (R Z5964 u18 18) u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2992,(R (R Z7830 u40 40) u118 118),Z2992,Z2992⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4973,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2105 u42 42),(R Z6479 u110 110),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3175,(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,(R Z5024 u38 38),Z1037,Z1037⟩,⟨Z2235,(R Z6632 u40 40),Z2235,Z2235⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z238 65),Z4404,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1390,(R Z5467 u87 87),Z1390,Z1390⟩,⟨(R u49 Z2524 49),(R (R Z7047 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩,⟨⟨Z512,Z4648,Z512,Z512⟩,⟨(R u106 Z1749 106),(R Z5679 u38 38),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2743 113),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3716⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4864 u72 72),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1919,(R Z6163 u118 118),Z1919,Z1919⟩,(R u63 Z3036 63),(R Z3894 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4160,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1248,(R (R Z5093 u38 38) u87 87),Z1248,Z1248⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6754 u18 18) u82 82),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3317⟩,⟨⟨(R u79 Z344 79),Z4450,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1423,(R Z5499 u87 87),Z1423,Z1423⟩,⟨Z2541,(R (R Z7187 u18 18) u82 82),Z2541,Z2541⟩,Z3566⟩,⟨⟨Z573,Z4716,Z573,Z573⟩,⟨Z1809,Z5785,Z1809,Z1809⟩,⟨(R (R u56 (R (R Z2885 u24 24) u40 40) 56) u64 64),(R (R (R Z7292 u18 18) u82 82) u118 118),(R (R u56 (R (R Z2885 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2885 u24 24) u40 40) 56) u64 64)⟩,Z3762⟩,⟨⟨(R u79 Z746 79),(R Z4899 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2003,(R (R Z6204 u18 18) u82 82),Z2003,Z2003⟩,(R (R Z3097 u44 44) u64 64),(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4330 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1291,Z5152,Z1291,Z1291⟩,⟨(R Z2345 u110 110),Z6848,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3359⟩,⟨⟨Z429,Z4508,Z429,Z429⟩,⟨(R u94 Z1480 94),Z5549,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2609 49),(R (R (R Z7220 u18 18) u40 40) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3618⟩,⟨⟨(R u108 Z607 108),(R Z4747 u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1845,Z5827,Z1845,Z1845⟩,⟨(R u113 Z2958 113),Z7733,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3816⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4956 u87 87),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2058,(R (R Z6232 u18 18) u82 82),Z2058,Z2058⟩,(R u63 Z3137 63),(R Z4026 u72 72)⟩⟩,⟨⟨⟨Z159,(R Z4364 u87 87),Z159,Z159⟩,⟨(R Z1338 u82 82),Z5192,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R (R Z6910 u18 18) u40 40) u70 70) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3418⟩,⟨⟨Z480,Z4586,Z480,Z480⟩,⟨(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),Z5611,(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64)⟩,⟨(R u56 Z2659 56),(R (R (R Z7250 u18 18) u40 40) u82 82),(R u56 Z2659 56),(R u56 Z2659 56)⟩,Z3661⟩,⟨⟨(R u79 Z648 79),(R (R Z4809 u72 72) u87 87),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u108 Z1864 108),Z5998,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u106 Z3003 106),Z3862⟩,⟨⟨Z935,Z4981,Z935,Z935⟩,⟨(R u106 Z2113 106),Z6548,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R (R Z3199 u30 30) u64 64),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4130 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,Z5030,Z1141,Z1141⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6663,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4408,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u32 Z1395 32),(R Z5472 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u113 Z2528 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3506⟩,⟨⟨(R u15 Z519 15),Z4680,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u106 Z1756 106),(R Z5756 u38 38),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7275 u18 18) u40 40) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3724⟩,⟨⟨(R u15 Z730 15),(R (R Z4871 u38 38) u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1951,(R (R (R Z6176 u18 18) u82 82) u85 85),Z1951,Z1951⟩,(R u127 Z3051 127),Z3918⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4174,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1262,(R Z5098 u87 87),Z1262,Z1262⟩,⟨(R u108 Z2287 108),(R (R Z6758 u18 18) u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3321⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4462,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1430,(R Z5508 u87 87),Z1430,Z1430⟩,⟨(R u49 Z2546 49),(R (R (R Z7193 u18 18) u82 82) u85 85),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3579⟩,⟨⟨Z586,Z4730,Z586,Z586⟩,⟨Z1814,(R Z5795 u38 38),Z1814,Z1814⟩,⟨(R u49 Z2921 49),(R Z7444 u85 85),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3767⟩,⟨⟨(R u79 Z750 79),Z4907,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2009,(R (R Z6210 u18 18) u82 82),Z2009,Z2009⟩,(R u108 Z3109 108),(R (R Z3992 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4334 u38 38) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1309 u18 18) u30 30),(R Z5159 u38 38),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨Z2358,(R Z6866 u40 40),Z2358,Z2358⟩,Z3376⟩,⟨⟨(R u65 Z446 65),Z4558,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5554 u38 38),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2623 113),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3633⟩,⟨⟨Z612,(R Z4754 u72 72),Z612,Z612⟩,⟨(R u108 Z1849 108),Z5853,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2978,(R Z7751 u40 40),Z2978,Z2978⟩,Z3828⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4961 u87 87),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z2079 u72 72) u120 120),Z6412,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,(R u127 Z3152 127),(R Z4033 u72 72)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4372,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1356,(R Z5425 u87 87),Z1356,Z1356⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R (R (R Z6915 u18 18) u70 70) u82 82) u118 118),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3436⟩,⟨⟨(R Z484 u42 42),(R Z4598 u38 38),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5619 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2682 84),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3668⟩,⟨⟨(R u79 Z659 79),(R Z4816 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1892 u38 38),(R (R (R Z6035 u18 18) u70 70) u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u106 Z3008 106),Z3868⟩,⟨⟨(R u84 Z951 84),Z4989,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6578,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u94 Z3216 94),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4090,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5012 u38 38),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6595 u118 118),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u1 Z199 1),Z4383,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1370,(R Z5441 u87 87),Z1370,Z1370⟩,⟨(R u108 Z2499 108),(R (R (R Z7038 u18 18) u82 82) u85 85),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3456⟩,⟨⟨(R u106 Z498 106),(R Z4607 u38 38),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5630,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2693 84),(R (R (R Z7261 u18 18) u82 82) u110 110),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3684⟩,⟨⟨Z682,(R Z4825 u72 72),Z682,Z682⟩,⟨Z1900,(R (R Z6104 u18 18) u82 82),Z1900,Z1900⟩,(R u63 Z3019 63),Z3879⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4140,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1236,Z5045,Z1236,Z1236⟩,⟨(R u108 Z2276 108),(R Z6703 u118 118),(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z309 15),Z4422,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1404,(R (R Z5480 u38 38) u87 87),Z1404,Z1404⟩,⟨(R u113 Z2533 113),(R (R Z7179 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3525⟩,⟨⟨(R u79 Z550 79),Z4694,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1787,Z5766,Z1787,Z1787⟩,⟨(R u63 Z2826 63),(R (R (R Z7281 u18 18) u82 82) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3746⟩,⟨⟨(R u15 Z737 15),(R Z4879 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R Z6194 u18 18) u82 82),(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,(R u127 Z3063 127),Z3959⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4188,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1277,Z5113,Z1277,Z1277⟩,⟨Z2318,(R Z6783 u85 85),Z2318,Z2318⟩,Z3327⟩,⟨⟨(R u1 Z408 1),Z4476,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1447,Z5522,Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R (R (R Z7199 u18 18) u82 82) u85 85),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3593⟩,⟨⟨(R Z591 u44 44),(R Z4737 u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1822,(R Z5807 u38 38),Z1822,Z1822⟩,⟨(R u113 Z2940 113),(R Z7574 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3793⟩,⟨⟨(R u79 Z757 79),Z4916,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2022,(R (R Z6222 u18 18) u82 82),Z2022,Z2022⟩,(R u108 Z3117 108),(R Z4002 u72 72)⟩⟩,⟨⟨⟨Z139,(R Z4353 u87 87),Z139,Z139⟩,⟨Z1318,Z5168,Z1318,Z1318⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R (R Z6901 u18 18) u70 70) u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3395⟩,⟨⟨Z459,Z4572,Z459,Z459⟩,⟨(R (R u94 Z1549 94) u96 96),Z5565,(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u113 Z2635 113),(R (R (R Z7231 u18 18) u40 40) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨(R u15 Z630 15),(R Z4764 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1856,(R (R Z5887 u18 18) u82 82),Z1856,Z1856⟩,⟨(R Z2989 u42 42),(R Z7791 u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3842⟩,⟨⟨Z811,Z4969,Z811,Z811⟩,⟨Z2096,Z6460,Z2096,Z2096⟩,(R u127 Z3164 127),(R Z4045 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4104,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5019,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2212 u44 44),(R Z6615 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z211 1),Z4392,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1382,(R Z5452 u87 87),Z1382,Z1382⟩,⟨(R u49 Z2514 49),(R (R Z7044 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3463⟩,⟨⟨(R u106 Z504 106),Z4630,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1735 u38 38),Z5667,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2707 49),(R (R Z7266 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3703⟩,⟨⟨(R Z695 u30 30),(R Z4843 u72 72),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1907,Z6135,Z1907,Z1907⟩,(R u63 Z3030 63),Z3883⟩⟩,⟨⟨⟨Z35,(R Z4154 u38 38),Z35,Z35⟩,⟨Z1242,Z5053,Z1242,Z1242⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z6749 u18 18) u82 82) u85 85),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z318 15),(R Z4434 u38 38),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u32 Z1413 32),(R Z5495 u87 87),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2537 113),(R (R (R Z7184 u18 18) u82 82) u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3553⟩,⟨⟨(R u79 Z557 79),Z4706,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1796,Z5781,Z1796,Z1796⟩,⟨(R u56 Z2860 56),(R (R (R Z7289 u18 18) u82 82) u110 110),(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3759⟩,⟨⟨(R u79 Z743 79),(R Z4893 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1999 u40 40),(R (R Z6200 u18 18) u82 82),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R (R Z3092 u44 44) u64 64),(R Z3973 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4320 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1286,(R Z5148 u38 38),Z1286,Z1286⟩,⟨(R Z2342 u110 110),Z6839,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3353⟩,⟨⟨(R u1 Z421 1),Z4498,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5545,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u49 Z2597 49),(R (R Z7217 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3615⟩,⟨⟨(R u108 Z601 108),(R (R Z4742 u38 38) u72 72),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5813 u38 38),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2953 113),(R Z7656 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3811⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4952 u87 87),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2028,(R (R (R Z6228 u18 18) u82 82) u118 118),Z2028,Z2028⟩,(R u63 Z3126 63),(R (R Z4014 u38 38) u72 72)⟩⟩,⟨⟨⟨Z152,(R Z4361 u87 87),Z152,Z152⟩,⟨(R u94 Z1326 94),Z5185,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6907 u18 18) u70 70) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3412⟩,⟨⟨Z470,Z4582,Z470,Z470⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64),Z5586,(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32) u64 64)⟩,⟨(R u56 Z2652 56),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3652⟩,⟨⟨Z643,(R (R Z4803 u72 72) u87 87),Z643,Z643⟩,⟨(R u108 Z1861 108),Z5980,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u106 Z2994 106),(R Z7831 u40 40),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4975,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2107 u42 42),Z6482,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3177,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,(R Z5025 u38 38),Z1038,Z1038⟩,⟨Z2241,(R (R Z6638 u40 40) u110 110),Z2241,Z2241⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4405,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1392,(R Z5468 u87 87),Z1392,Z1392⟩,⟨(R u113 Z2525 113),(R (R (R Z7049 u18 18) u82 82) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3500⟩,⟨⟨(R u15 Z513 15),Z4674,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u106 Z1752 106),Z5683,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z7271 u18 18) u82 82),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3719⟩,⟨⟨(R u15 Z726 15),(R Z4866 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1920,(R (R Z6170 u18 18) u82 82),Z1920,Z1920⟩,(R u63 Z3037 63),(R Z3895 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4168,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1254,(R Z5094 u87 87),Z1254,Z1254⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6755 u18 18) u82 82),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3318⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4452,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1424,(R Z5501 u87 87),Z1424,Z1424⟩,⟨(R u49 Z2542 49),(R (R (R Z7189 u18 18) u82 82) u85 85),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3572⟩,⟨⟨Z576,Z4718,Z576,Z576⟩,⟨Z1810,Z5788,Z1810,Z1810⟩,⟨Z2912,(R Z7363 u40 40),Z2912,Z2912⟩,Z3763⟩,⟨⟨(R u79 Z747 79),(R Z4900 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2004,(R (R (R Z6206 u18 18) u40 40) u82 82),Z2004,Z2004⟩,(R u108 Z3100 108),(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4331 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1292,Z5153,Z1292,Z1292⟩,⟨Z2347,(R Z6849 u40 40),Z2347,Z2347⟩,Z3372⟩,⟨⟨(R u65 Z434 65),Z4510,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1499 u85 85),Z5550,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2610 49),(R (R Z7221 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3619⟩,⟨⟨(R u108 Z609 108),(R Z4749 u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u108 Z1846 108),Z5828,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2965,(R Z7734 u40 40),Z2965,Z2965⟩,Z3817⟩,⟨⟨(R u15 Z765 15),(R (R Z4957 u38 38) u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2061,Z6248,Z2061,Z2061⟩,(R u63 Z3139 63),(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4366 u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1341,(R Z5421 u87 87),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6911 u18 18) u70 70) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3420⟩,⟨⟨(R Z481 u42 42),Z4587,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1659,Z5613,Z1659,Z1659⟩,⟨(R u56 Z2664 56),(R (R Z7251 u18 18) u82 82),(R u56 Z2664 56),(R u56 Z2664 56)⟩,Z3663⟩,⟨⟨(R u79 Z656 79),(R (R Z4811 u72 72) u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1867,Z6007,Z1867,Z1867⟩,(R u106 Z3005 106),Z3863⟩,⟨⟨Z937,(R Z4982 u38 38),Z937,Z937⟩,⟨(R u106 Z2115 106),Z6559,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R (R Z3200 u30 30) u64 64),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4132 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1142,Z5032,Z1142,Z1142⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6667 u118 118),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4413,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1397,(R (R Z5475 u38 38) u87 87),Z1397,Z1397⟩,⟨(R u113 Z2529 113),(R Z7111 u40 40),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3517⟩,⟨⟨(R u15 Z531 15),Z4686,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1761,(R Z5757 u38 38),Z1761,Z1761⟩,⟨(R u63 (R u56 Z2808 56) 63),(R (R (R (R Z7276 u18 18) u40 40) u82 82) u118 118),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,Z3735⟩,⟨⟨(R u15 Z731 15),(R (R Z4872 u38 38) u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z6182 u18 18) u82 82),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u127 Z3056 127),Z3923⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4176,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1264,(R Z5100 u87 87),Z1264,Z1264⟩,⟨(R u108 Z2293 108),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3323⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4464,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u84 Z1434 84),Z5511,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2547 49),(R (R (R Z7194 u18 18) u82 82) u85 85),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3581⟩,⟨⟨(R Z587 u44 44),Z4731,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1815,(R Z5802 u38 38),Z1815,Z1815⟩,⟨(R u49 Z2926 49),(R Z7450 u85 85),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3769⟩,⟨⟨(R u79 Z751 79),Z4908,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2010,(R (R Z6212 u18 18) u82 82),Z2010,Z2010⟩,(R u108 Z3111 108),(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4338 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z5160 u38 38),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2364,Z6871,Z2364,Z2364⟩,Z3378⟩,⟨⟨(R u65 Z449 65),Z4566,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1536 94),(R Z5555 u38 38),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2624 113),(R (R Z7226 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3635⟩,⟨⟨Z618,(R Z4758 u72 72),Z618,Z618⟩,⟨Z1850,Z5859,Z1850,Z1850⟩,⟨Z2980,(R Z7763 u110 110),Z2980,Z2980⟩,Z3829⟩,⟨⟨(R u79 Z785 79),(R Z4962 u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z6424 u40 40),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,(R u127 Z3153 127),(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4374,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1361,(R Z5427 u87 87),Z1361,Z1361⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R (R Z6916 u18 18) u70 70) u82 82),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3437⟩,⟨⟨(R Z485 u42 42),(R Z4600 u38 38),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5620 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2683 84),(R (R Z7256 u18 18) u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3670⟩,⟨⟨(R u79 Z660 79),(R (R Z4817 u38 38) u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z6036 u18 18) u70 70) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u106 Z3010 106),Z3873⟩,⟨⟨(R u84 Z952 84),Z4992,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6579,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R (R Z3224 u110 110) u118 118),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4098,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1006 84),Z5013,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u106 Z2182 106),Z6600,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u1 Z200 1),Z4384,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1371,(R Z5444 u87 87),Z1371,Z1371⟩,⟨(R Z2504 u110 110),(R (R Z7040 u18 18) u82 82),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3458⟩,⟨⟨(R u106 Z500 106),(R Z4614 u38 38),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1712,Z5643,Z1712,Z1712⟩,⟨(R Z2694 u120 120),(R (R Z7262 u18 18) u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3686⟩,⟨⟨Z689,(R Z4834 u72 72),Z689,Z689⟩,⟨Z1901,Z6107,Z1901,Z1901⟩,(R u63 Z3023 63),Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1238,Z5047,Z1238,Z1238⟩,⟨(R u108 Z2277 108),(R (R (R Z6714 u18 18) u70 70) u82 82),(R u108 Z2277 108),(R u108 Z2277 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z314 15),Z4424,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u32 Z1406 32),(R Z5482 u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u113 Z2534 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨(R u79 Z551 79),Z4696,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1788,Z5775,Z1788,Z1788⟩,⟨(R u127 Z2846 127),(R (R Z7282 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3749⟩,⟨⟨(R u15 Z739 15),(R Z4881 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R Z6195 u18 18) u82 82),(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R (R Z1976 u70 70) u110 110) u118 118)⟩,Z3071,Z3967⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4314 u87 87),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1282,Z5117,Z1282,Z1282⟩,⟨Z2319,(R Z6784 u85 85),Z2319,Z2319⟩,Z3328⟩,⟨⟨(R u1 Z411 1),(R Z4478 u38 38),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1464,Z5530,Z1464,Z1464⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R (R Z7200 u18 18) u82 82) u85 85) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3595⟩,⟨⟨Z593,(R Z4738 u72 72),Z593,Z593⟩,⟨Z1828,(R Z5809 u38 38),Z1828,Z1828⟩,⟨(R u113 Z2943 113),(R Z7576 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3794⟩,⟨⟨Z758,Z4917,Z758,Z758⟩,⟨Z2024,(R (R Z6224 u18 18) u82 82),Z2024,Z2024⟩,Z3119,(R Z4004 u72 72)⟩⟩,⟨⟨⟨Z141,(R Z4354 u87 87),Z141,Z141⟩,⟨(R u94 Z1320 94),Z5179,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2401,(R (R (R (R Z6902 u18 18) u70 70) u82 82) u85 85),Z2401,Z2401⟩,Z3397⟩,⟨⟨Z460,Z4574,Z460,Z460⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5575,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z7232 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3644⟩,⟨⟨(R u15 Z631 15),(R Z4766 u72 72),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1857,Z5959,Z1857,Z1857⟩,⟨(R Z2990 u42 42),(R Z7794 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4970 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2099,Z6470,Z2099,Z2099⟩,(R u127 Z3165 127),(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4106,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1016 84),Z5020,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2214 u44 44),(R Z6622 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z213 1),Z4400,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1388,(R (R Z5464 u38 38) u87 87),Z1388,Z1388⟩,⟨(R u49 Z2515 49),(R (R Z7045 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3465⟩,⟨⟨(R u106 Z505 106),Z4634,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1736 u42 42),Z5668,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2719 49),(R (R (R Z7268 u18 18) u82 82) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3704⟩,⟨⟨(R u94 Z703 94),(R (R Z4859 u38 38) u72 72),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1913,(R Z6155 u110 110),Z1913,Z1913⟩,(R u63 Z3031 63),Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4156 u38 38),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1245,Z5056,Z1245,Z1245⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6751 u18 18) u82 82),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z320 15),Z4438,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1418 u20 20),(R Z5497 u87 87),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2538 113),(R (R Z7185 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3555⟩,⟨⟨Z565,Z4708,Z565,Z565⟩,⟨Z1797,Z5782,Z1797,Z1797⟩,⟨(R (R u56 (R (R Z2883 u24 24) u40 40) 56) u64 64),(R (R (R Z7290 u18 18) u82 82) u118 118),(R (R u56 (R (R Z2883 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2883 u24 24) u40 40) 56) u64 64)⟩,Z3760⟩,⟨⟨(R u79 Z744 79),(R Z4894 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2001 u40 40),(R (R Z6202 u18 18) u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R (R Z3094 u44 44) u64 64),(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4322 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1287,Z5149,Z1287,Z1287⟩,⟨(R Z2343 u110 110),(R Z6841 u40 40),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3355⟩,⟨⟨(R u1 Z424 1),Z4500,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5546,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u49 Z2598 49),(R (R Z7218 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3616⟩,⟨⟨(R u108 Z604 108),(R Z4743 u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5816 u38 38),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2955 113),(R (R Z7669 u40 40) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3813⟩,⟨⟨(R u15 Z762 15),(R Z4953 u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,(R (R Z6230 u18 18) u82 82),Z2029,Z2029⟩,(R u63 Z3127 63),(R (R Z4016 u38 38) u72 72)⟩⟩,⟨⟨⟨Z154,(R Z4362 u87 87),Z154,Z154⟩,⟨(R u94 Z1327 94),Z5186,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6908 u18 18) u70 70) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3413⟩,⟨⟨Z471,Z4584,Z471,Z471⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5588,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨(R u56 Z2653 56),(R (R Z7237 u18 18) u82 82),(R u56 Z2653 56),(R u56 Z2653 56)⟩,Z3654⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4804 u38 38) u72 72) u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u108 Z1862 108),Z5990,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u106 Z2997 106),Z3860⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4977,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2108 u42 42),Z6490,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3182,(R Z4062 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1046 u22 22),(R Z5027 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6659 u110 110),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R u127 Z3253 127)⟩,⟨⟨Z249,Z4406,Z249,Z249⟩,⟨Z1393,(R Z5469 u87 87),Z1393,Z1393⟩,⟨(R u113 Z2526 113),(R (R Z7050 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3503⟩,⟨⟨(R u15 Z517 15),Z4676,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u106 Z1753 106),(R Z5753 u38 38),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u56 Z2755 56),(R (R (R Z7272 u18 18) u40 40) u82 82),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3721⟩,⟨⟨(R u15 Z727 15),(R Z4867 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1922,(R (R Z6172 u18 18) u82 82),Z1922,Z1922⟩,(R u127 Z3045 127),Z3903⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4170,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1259,(R Z5096 u87 87),Z1259,Z1259⟩,⟨(R u108 Z2285 108),(R (R Z6756 u18 18) u82 82),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3319⟩,⟨⟨Z354,Z4454,Z354,Z354⟩,⟨(R u84 Z1428 84),(R Z5504 u87 87),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2543 49),(R (R (R Z7190 u18 18) u82 82) u85 85),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3575⟩,⟨⟨Z579,Z4720,Z579,Z579⟩,⟨Z1812,(R Z5791 u38 38),Z1812,Z1812⟩,⟨(R u49 Z2914 49),(R Z7366 u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3764⟩,⟨⟨(R u79 Z748 79),(R Z4903 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2006,(R (R (R Z6207 u18 18) u40 40) u82 82),Z2006,Z2006⟩,(R u108 Z3105 108),(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4332 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1298,Z5155,Z1298,Z1298⟩,⟨Z2351,(R Z6854 u118 118),Z2351,Z2351⟩,Z3373⟩,⟨⟨(R u65 Z437 65),(R Z4554 u38 38),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5551 u38 38),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2621 113),(R (R (R Z7223 u18 18) u82 82) u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3620⟩,⟨⟨(R u108 Z610 108),(R Z4750 u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1847,Z5833,Z1847,Z1847⟩,⟨Z2966,(R Z7739 u118 118),Z2966,Z2966⟩,Z3823⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4958 u87 87),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2067,Z6271,Z2067,Z2067⟩,(R u63 Z3140 63),(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4368 u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1343,(R (R Z5422 u38 38) u87 87),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R (R Z6913 u18 18) u70 70) u82 82) u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3432⟩,⟨⟨(R Z482 u42 42),Z4588,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5615,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2671 u20 20),(R (R (R Z7253 u18 18) u82 82) u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3665⟩,⟨⟨(R u79 Z657 79),(R (R Z4812 u72 72) u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,(R Z6015 u110 110),Z1871,Z1871⟩,Z3006,Z3864⟩,⟨⟨(R Z938 u20 20),Z4983,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2135,(R Z6563 u118 118),Z2135,Z2135⟩,(R (R Z3201 u30 30) u64 64),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5034,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u108 Z2273 108),(R Z6690 u110 110),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z302 15),Z4415,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1398,(R (R Z5476 u38 38) u87 87),Z1398,Z1398⟩,⟨(R u113 Z2530 113),(R (R (R Z7173 u18 18) u82 82) u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3519⟩,⟨⟨(R u79 Z539 79),Z4688,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1765,(R Z5759 u38 38),Z1765,Z1765⟩,⟨(R u63 (R u56 Z2811 56) 63),(R (R (R Z7277 u18 18) u40 40) u82 82),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,Z3739⟩,⟨⟨(R u15 Z732 15),(R (R Z4874 u38 38) u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1972 u70 70) u110 110),(R (R Z6184 u18 18) u82 82),(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,(R u127 Z3057 127),Z3935⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4182,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1265,(R Z5101 u87 87),Z1265,Z1265⟩,⟨Z2295,(R (R Z6761 u18 18) u82 82),Z2295,Z2295⟩,Z3324⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4466,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u84 Z1435 84),(R Z5512 u38 38),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2549 49),(R (R (R (R Z7195 u18 18) u40 40) u82 82) u85 85),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3586⟩,⟨⟨(R Z588 u44 44),Z4732,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1817,(R Z5803 u38 38),Z1817,Z1817⟩,⟨(R u49 Z2927 49),(R Z7458 u85 85),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3771⟩,⟨⟨(R u79 Z752 79),Z4911,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2013,(R (R (R Z6218 u18 18) u82 82) u110 110),Z2013,Z2013⟩,(R u108 Z3113 108),(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4346 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1311 u30 30),(R Z5161 u38 38),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6878 u110 110),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3380⟩,⟨⟨(R u65 Z450 65),Z4567,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5557 u38 38),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2632 113),(R (R Z7228 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3637⟩,⟨⟨(R u15 Z619 15),(R (R Z4759 u38 38) u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u108 Z1852 108),Z5864,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2983,(R Z7766 u118 118),Z2983,Z2983⟩,Z3830⟩,⟨⟨(R u79 Z788 79),(R Z4964 u87 87),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2081 u72 72) u120 120),Z6426,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,(R u127 Z3154 127),(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4376,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1364 u31 31),(R Z5429 u87 87),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z6972 u70 70),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,Z3439⟩,⟨⟨(R u106 Z489 106),(R Z4602 u38 38),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5621 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2687,(R (R Z7257 u18 18) u82 82),Z2687,Z2687⟩,Z3680⟩,⟨⟨Z669,(R Z4820 u72 72),Z669,Z669⟩,⟨(R Z1894 u38 38),(R Z6066 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u106 Z3011 106),Z3874⟩,⟨⟨(R Z969 u87 87),Z4994,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u106 Z2171 106),(R Z6586 u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u63 Z3237 63),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4100,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5015,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6604 u40 40),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u1 Z201 1),(R Z4386 u38 38),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1376,(R (R Z5445 u38 38) u87 87),Z1376,Z1376⟩,⟨(R u49 Z2509 49),(R (R Z7041 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3460⟩,⟨⟨(R u106 Z501 106),(R Z4616 u38 38),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5648,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2700,(R (R (R Z7263 u18 18) u82 82) u118 118),Z2700,Z2700⟩,Z3697⟩,⟨⟨Z693,(R Z4836 u72 72),Z693,Z693⟩,⟨Z1905,Z6122,Z1905,Z1905⟩,(R u63 Z3024 63),Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1239,Z5050,Z1239,Z1239⟩,⟨(R u108 Z2278 108),(R (R Z6731 u18 18) u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z315 15),Z4430,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u32 Z1407 32),(R Z5484 u87 87),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u113 Z2535 113),(R (R (R Z7181 u18 18) u40 40) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3538⟩,⟨⟨(R u79 Z555 79),Z4702,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1789,Z5778,Z1789,Z1789⟩,⟨(R u127 Z2849 127),(R (R (R Z7287 u18 18) u82 82) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3756⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4890 u72 72),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1977,(R (R Z6196 u18 18) u82 82),Z1977,Z1977⟩,Z3080,Z3970⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4316 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1283,Z5121,Z1283,Z1283⟩,⟨Z2339,(R Z6790 u85 85),Z2339,Z2339⟩,Z3351⟩,⟨⟨(R u1 Z414 1),Z4482,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1465,(R Z5542 u38 38),Z1465,Z1465⟩,⟨Z2594,(R (R (R Z7201 u18 18) u82 82) u85 85),Z2594,Z2594⟩,Z3613⟩,⟨⟨(R u108 Z595 108),(R Z4739 u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1834,(R Z5810 u38 38),Z1834,Z1834⟩,⟨(R u113 Z2947 113),Z7577,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3799⟩,⟨⟨(R u15 Z759 15),Z4919,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2025,(R (R (R Z6226 u18 18) u82 82) u118 118),Z2025,Z2025⟩,Z3124,(R Z4010 u72 72)⟩⟩,⟨⟨⟨Z146,(R Z4355 u87 87),Z146,Z146⟩,⟨(R u94 Z1321 94),Z5181,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6904 u18 18) u70 70) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3399⟩,⟨⟨Z462,Z4575,Z462,Z462⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5576,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R (R (R Z7234 u18 18) u82 82) u110 110),Z2645,Z2645⟩,Z3647⟩,⟨⟨(R u15 Z633 15),(R Z4767 u72 72),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u108 Z1858 108),(R (R Z5962 u18 18) u82 82),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2991 u42 42),(R (R Z7827 u40 40) u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4971,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2104 u42 42),Z6472,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3166 127),(R Z4047 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4108,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5023 u38 38),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u108 Z2217 108),(R Z6630 u40 40),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z233 65),Z4402,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1389,(R Z5465 u87 87),Z1389,Z1389⟩,⟨(R u49 Z2518 49),(R (R (R Z7046 u18 18) u40 40) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3467⟩,⟨⟨Z506,Z4646,Z506,Z506⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5676 u38 38),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2738 113),(R (R Z7269 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3706⟩,⟨⟨(R u94 Z709 94),(R Z4863 u72 72),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1918,Z6159,Z1918,Z1918⟩,(R u63 Z3035 63),Z3886⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4158,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1247,(R Z5092 u87 87),Z1247,Z1247⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6752 u18 18) u82 82),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u79 Z341 79),Z4448,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u84 Z1422 84),(R Z5498 u87 87),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2540 113),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3560⟩,⟨⟨Z567,Z4714,Z567,Z567⟩,⟨Z1808,Z5784,Z1808,Z1808⟩,⟨(R (R u56 (R (R Z2884 u24 24) u40 40) 56) u64 64),(R (R Z7291 u18 18) u82 82),(R (R u56 (R (R Z2884 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2884 u24 24) u40 40) 56) u64 64)⟩,Z3761⟩,⟨⟨(R u79 Z745 79),(R Z4897 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2002 u40 40),(R (R Z6203 u18 18) u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R (R Z3096 u44 44) u64 64),(R Z3975 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4329 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1288,Z5151,Z1288,Z1288⟩,⟨(R Z2344 u110 110),(R Z6846 u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3357⟩,⟨⟨(R u1 Z426 1),Z4506,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1479 94),Z5547,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2608 49),(R (R Z7219 u18 18) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3617⟩,⟨⟨(R u108 Z606 108),(R Z4746 u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5824,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2956 113),(R Z7682 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3814⟩,⟨⟨(R u15 Z763 15),(R Z4954 u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2057,(R (R Z6231 u18 18) u82 82),Z2057,Z2057⟩,(R u63 Z3128 63),(R Z4018 u72 72)⟩⟩,⟨⟨⟨Z156,(R Z4363 u87 87),Z156,Z156⟩,⟨(R u94 Z1333 94),Z5188,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6909 u18 18) u70 70) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3417⟩,⟨⟨Z473,Z4585,Z473,Z473⟩,⟨(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64),(R Z5608 u38 38),(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32) u64 64)⟩,⟨(R u56 Z2658 56),(R (R Z7248 u18 18) u82 82),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3658⟩,⟨⟨(R u79 Z646 79),(R (R Z4807 u72 72) u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1863,Z5994,Z1863,Z1863⟩,Z3002,Z3861⟩,⟨⟨Z917,Z4978,Z917,Z917⟩,⟨(R u106 Z2110 106),Z6534,(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3194,(R Z4064 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1048 u22 22),(R Z5028 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6662,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,(R u127 Z3254 127)⟩,⟨⟨Z258,Z4407,Z258,Z258⟩,⟨Z1394,(R Z5471 u87 87),Z1394,Z1394⟩,⟨(R u113 Z2527 113),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3505⟩,⟨⟨(R u15 Z518 15),Z4678,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u106 Z1755 106),(R Z5755 u38 38),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u56 Z2764 56),(R (R (R (R Z7274 u18 18) u40 40) u82 82) u110 110),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3722⟩,⟨⟨(R u15 Z728 15),(R (R Z4870 u38 38) u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,(R (R (R Z6174 u18 18) u82 82) u85 85),Z1923,Z1923⟩,(R u127 Z3049 127),(R Z3915 u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4172,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1260,(R Z5097 u87 87),Z1260,Z1260⟩,⟨(R u108 Z2286 108),(R (R (R Z6757 u18 18) u40 40) u82 82),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3320⟩,⟨⟨Z364,Z4456,Z364,Z364⟩,⟨(R u84 Z1429 84),(R Z5505 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2544 49),(R (R (R Z7192 u18 18) u82 82) u85 85),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3578⟩,⟨⟨Z582,Z4729,Z582,Z582⟩,⟨Z1813,(R Z5792 u38 38),Z1813,Z1813⟩,⟨(R u49 Z2920 49),(R Z7382 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3765⟩,⟨⟨(R u79 Z749 79),(R Z4906 u87 87),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2007,(R (R (R Z6208 u18 18) u40 40) u82 82),Z2007,Z2007⟩,(R u108 Z3107 108),(R (R Z3990 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4333 u38 38) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1304,Z5156,Z1304,Z1304⟩,⟨Z2352,Z6860,Z2352,Z2352⟩,Z3375⟩,⟨⟨(R u65 Z440 65),(R Z4556 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5553 u38 38),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2622 113),(R (R Z7224 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3632⟩,⟨⟨(R u108 Z611 108),(R (R Z4753 u72 72) u87 87),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1848,Z5834,Z1848,Z1848⟩,⟨Z2969,(R Z7748 u40 40),Z2969,Z2969⟩,Z3826⟩,⟨⟨(R u15 Z767 15),(R Z4960 u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2078 u72 72),Z6292,(R Z2078 u72 72),(R Z2078 u72 72)⟩,(R u127 Z3151 127),(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4370,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1355,(R Z5423 u87 87),Z1355,Z1355⟩,⟨Z2454,(R (R (R Z6914 u18 18) u70 70) u82 82),Z2454,Z2454⟩,Z3434⟩,⟨⟨(R Z483 u42 42),(R Z4597 u38 38),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5616,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2681,(R (R Z7254 u18 18) u82 82),Z2681,Z2681⟩,Z3666⟩,⟨⟨(R u79 Z658 79),(R Z4813 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1885,(R (R (R Z6034 u18 18) u70 70) u82 82),Z1885,Z1885⟩,(R u106 Z3007 106),Z3866⟩,⟨⟨(R Z941 u20 20),Z4987,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6568,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u94 Z3210 94),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4136,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5035,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u108 Z2274 108),(R Z6691 u110 110),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z305 15),Z4418,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u32 Z1400 32),(R (R Z5477 u38 38) u87 87),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2531 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3521⟩,⟨⟨(R u79 Z543 79),Z4690,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1770,(R Z5760 u38 38),Z1770,Z1770⟩,⟨(R u63 (R u56 Z2814 56) 63),(R (R (R Z7279 u18 18) u82 82) u110 110),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,Z3742⟩,⟨⟨(R u15 Z734 15),(R (R Z4875 u38 38) u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1973 u70 70) u118 118),(R (R Z6186 u18 18) u82 82),(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,(R u127 Z3061 127),Z3943⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4184,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1273,Z5105,Z1273,Z1273⟩,⟨Z2300,(R (R (R Z6762 u18 18) u82 82) u118 118),Z2300,Z2300⟩,Z3325⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4468,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u84 Z1440 84),Z5517,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2569 113),(R (R (R Z7196 u18 18) u82 82) u85 85),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3589⟩,⟨⟨(R Z589 u44 44),(R Z4733 u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1818,(R Z5805 u38 38),Z1818,Z1818⟩,⟨(R u49 Z2930 49),(R (R Z7464 u85 85) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3773⟩,⟨⟨(R u79 Z753 79),(R Z4912 u38 38),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2015,(R (R (R Z6219 u18 18) u82 82) u110 110),Z2015,Z2015⟩,(R u108 Z3114 108),(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4348 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1314 u18 18) u30 30),(R Z5163 u38 38),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6881 u118 118),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3392⟩,⟨⟨(R u65 Z452 65),Z4568,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5558 u38 38),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2633 113),(R (R Z7229 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3639⟩,⟨⟨(R u15 Z621 15),(R Z4762 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u108 Z1853 108),Z5868,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2986 u42 42),Z7773,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3831⟩,⟨⟨(R u79 Z791 79),(R Z4965 u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6456,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u127 Z3162 127),(R Z4042 u72 72)⟩⟩,⟨⟨⟨Z194,Z4381,Z194,Z194⟩,⟨(R Z1366 u31 31),(R Z5433 u87 87),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u108 Z2497 108),(R (R Z6975 u40 40) u70 70),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3445⟩,⟨⟨(R u106 Z492 106),(R Z4605 u38 38),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5623 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2688 84),(R (R (R Z7258 u18 18) u40 40) u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3682⟩,⟨⟨Z671,(R Z4822 u72 72),Z671,Z671⟩,⟨(R Z1896 u38 38),(R (R Z6102 u18 18) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3013,Z3875⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z4998,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6587 u110 110),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u63 Z3238 63),(R Z4086 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24646 ok24646)
