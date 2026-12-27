import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s33059 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 9003002008747719229510) (lf 57349)) (node (lf 26940786647049) (lf 1135009369000722456) (lf 26940786647049) (lf 26940786647049)) (node (lf 7852433477) (lf 765688908842614796) (lf 7852433477) (lf 7852433477)) (node (lf 7986896983) (lf 9002839847275296391180) (lf 7986896983) (lf 7986896983))) (node (node (lf 756683911430455428) (lf 1135014318951071772) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3959873587) (lf 837755299040804892) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057693) (lf 6979838000) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050861) (lf 1062957271447273508) (lf 17249050861) (lf 17249050861))) (node (node (lf 10805715081) (lf 119859854442586) (lf 10805715081) (lf 10805715081)) (node (lf 16845856923) (lf 1080956277062631464) (lf 16845856923) (lf 16845856923)) (node (lf 6912794663) (lf 1099000918718709842) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 118758665158698) (lf 3490073) (lf 3490073))) (node (node (lf 778267) (lf 8855391997673941401616) (lf 778267) (lf 778267)) (node (lf 14698537163) (lf 8855274924974350483510) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 8117369107938839773192) (lf 16040943823) (lf 16040943823)) (node (lf 3440975) (lf 945853785262669874) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1335435) (lf 107212048171024) (lf 1098999269853921372) (lf 1335435)) (node (lf 101166412513416) (lf 131948912312344) (lf 101166412513416) (lf 101166412513416)) (node (lf 47834326425623) (lf 1062972117002059788) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926621122617) (lf 1098955282677825548) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1155085) (lf 95669055676462) (lf 1155085) (lf 1155085)) (node (lf 7852204069) (lf 963856088607408156) (lf 7852204069) (lf 7852204069)) (node (lf 778319) (lf 909828286174543928) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 129756868476964) (lf 2105595) (lf 2105595))) (node (node (lf 696345) (lf 79171279847440) (lf 696345) (lf 696345)) (node (lf 516143) (lf 837769597792239670) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820840) (lf 134148204068959) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424553) (lf 1098979471933243440) (lf 3424553) (lf 3424553))) (node (node (lf 999887088542466190) (lf 981870486713761816) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1941645) (lf 981897974907617358) (lf 1941645) (lf 1941645)) (node (lf 13577380161132188991536) (lf 882780300735184904) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3178845) (lf 972885284000137272) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9463472261) (lf 119859854393368) (lf 9463472261) (lf 9463472261)) (node (lf 11611234445) (lf 9150341751067296202780) (lf 11611234445) (lf 11611234445)) (node (lf 136354006221012) (lf 120952655151140) (lf 136354006221012) (lf 136354006221012)) (node (lf 9445854497302812229816) (lf 107756703318052) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537246853) (lf 11544060000) (lf 10537246853) (lf 10537246853)) (node (lf 135801968418983) (lf 954857690277511208) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925349) (lf 107759119622212) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 972878685722312742) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269787) (lf 9297861653864642740240) (lf 1269787) (lf 1269787)) (node (lf 15369674949) (lf 1080977171810222158) (lf 15369674949) (lf 15369674949)) (node (lf 1941613) (lf 882780298319003656) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 111057654333488) (lf 3359031) (lf 3359031))) (node (node (lf 1466531) (lf 1134999473395925016) (lf 1466531) (lf 1466531)) (node (lf 16107815056) (lf 1080983764853325914) (lf 16107815056) (lf 16107815056)) (node (lf 16846315699) (lf 1098997065461956616) (lf 16846315699) (lf 16846315699)) (node (lf 3211625) (lf 1062950674377801784) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13356032135) (lf 783715955829489692) (lf 13356032135) (lf 13356032135)) (node (lf 96218677297294) (lf 7822203199355556839452) (lf 96218677297294) (lf 96218677297294)) (node (lf 138003407855771) (lf 122610043371558) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846119099) (lf 97863514603556) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706443) (lf 107214598307894) (lf 13892706443) (lf 13892706443)) (node (lf 12416639145) (lf 9150404808059149271080) (lf 12416639145) (lf 12416639145)) (node (lf 7047258181) (lf 1099000917913403462) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 7453313361573549899818) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 927836090902626320) (lf 1286173) (lf 1286173)) (node (lf 1035945575395639430) (lf 136350985551968) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980517101) (lf 7453250292487068925960) (lf 16980517101) (lf 16980517101)) (node (lf 3342661) (lf 8707691962986127622194) (lf 3342661) (lf 3342661))) (node (node (lf 8486322024707362447522) (lf 95663954444312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605092909203) (lf 882780300131205128) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664576213) (lf 7453250294686092181516) (lf 139104664576213) (lf 139104664576213)) (node (lf 3375481) (lf 1062968272469459012) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 878287698908119056) (lf 118760812642378) (lf 286739)) (node (lf 57727112224777) (lf 1117005965339246616) (lf 57727112224777) (lf 57727112224777)) (node (lf 134705007206611) (lf 1004410478438940684) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130791) (lf 8117450174931155845132) (lf 16712130791) (lf 16712130791))) (node (node (lf 1138699) (lf 878301994170105896) (lf 1138699) (lf 1138699)) (node (lf 133603213631667) (lf 7896134290838605381660) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832853205) (lf 882803389875388466) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345131228) (lf 108858631045156) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 417811) (lf 138551552344160) (lf 417811) (lf 417811)) (node (lf 1532077) (lf 9298239969427482083368) (lf 1532077) (lf 1532077)) (node (lf 16577781927) (lf 14967046248) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 882803388063301680) (lf 3359007) (lf 3359007))) (node (node (lf 778255) (lf 1080943082923098128) (lf 778255) (lf 778255)) (node (lf 129207314800843) (lf 1080963973644025910) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 7231952413996934955016) (lf 16040714415) (lf 16040714415)) (node (lf 3162451) (lf 118759202029618) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7158066364012550996100) (lf 107213658325016) (lf 1062970465587101788) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 1135039055815114776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311441748167) (lf 6375735332) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466164280) (lf 828753594659684388) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1206980094371930122) (lf 100067101401142) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1499191) (lf 9150566931048665137180) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922204) (lf 122607895380024) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 1098999263142838308) (lf 2056439) (lf 2056439))) (node (node (lf 3691192343) (lf 6198808649475800924176) (lf 3691192343) (lf 3691192343)) (node (lf 17181376672) (lf 981884785868357686) (lf 17181376672) (lf 17181376672)) (node (lf 7449960523) (lf 630578717843881992) (lf 7449960523) (lf 7449960523)) (node (lf 3309867) (lf 118760409694256) (lf 3309867) (lf 3309867))) (node (node (lf 6509830173) (lf 1134992876326060056) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339945998) (lf 9298239990318203011150) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 8117459179931387346952) (lf 1990771) (lf 1990771)) (node (lf 3318163) (lf 9002893914660080746552) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 131948912074776) (lf 1105927) (lf 1105927)) (node (lf 129753983303820) (lf 837764099160358940) (lf 129753983303820) (lf 129753983303820)) (node (lf 16644776148) (lf 129749620613156) (lf 16644776148) (lf 16644776148)) (node (lf 2056315) (lf 14495907876) (lf 2056315) (lf 2056315))) (node (node (lf 1171471) (lf 131952938975299) (lf 1171471) (lf 1171471)) (node (lf 1107986125593821334) (lf 1080958479844114472) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925351) (lf 1098986069003329604) (lf 1925351) (lf 1925351)) (node (lf 2105597) (lf 118758396723238) (lf 2105597) (lf 2105597))) (node (node (lf 6107389979) (lf 6862945479326081286160) (lf 6107389979) (lf 6107389979)) (node (lf 5839118407) (lf 116559776055380) (lf 5839118407) (lf 5839118407)) (node (lf 1639371844329750628) (lf 1062924286098178056) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3522871) (lf 1062964968028782640) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 113261241024536) (lf 1368103) (lf 1368103)) (node (lf 50033618214931) (lf 9298276025712291807322) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867123) (lf 747674506507878412) (lf 68727597867123) (lf 68727597867123)) (node (lf 3260781) (lf 8117459212916736180292) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1677795335) (lf 954870333855924252) (lf 1677795335) (lf 1677795335)) (node (lf 1071952929991475342) (lf 8855220867485170778140) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9224371956933029675162) (lf 1098969576328912934) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 891813885987192868) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7600842263877932630150) (lf 107214866743354) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136351858475176) (lf 9150422822457658785832) (lf 136351858475176) (lf 136351858475176)) (node (lf 7315693605) (lf 990902975072010314) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 7453367404769078444074) (lf 3244301) (lf 3244301))) (node (node (lf 10478164982626875817996) (lf 94567664451600) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7047012361) (lf 1135043457082949752) (lf 7047012361) (lf 7047012361)) (node (lf 16980484269) (lf 828737101985349640) (lf 16980484269) (lf 16980484269)) (node (lf 3293511) (lf 882803390479368242) (lf 3293511) (lf 3293511))) (node (node (lf 1384489) (lf 837769590141796376) (lf 1384489) (lf 1384489)) (node (lf 8929206032956583854226) (lf 945830694914506760) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664461525) (lf 882782497342357516) (lf 139104664461525) (lf 139104664461525)) (node (lf 3506553) (lf 1062957271447568452) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 94568939913232) (lf 990910679370924114) (lf 1204357)) (node (lf 57728185999369) (lf 1080980466318344216) (lf 57728185999369) (lf 57728185999369)) (node (lf 134704738771141) (lf 945832893937762316) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880247) (lf 891789699013197836) (lf 16577880247) (lf 16577880247))) (node (node (lf 5033517067) (lf 963877533915988008) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376418857106) (lf 9298086840443081441308) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 139103053766813) (lf 1004423675128807474) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 111057654333476) (lf 1056863) (lf 1056863))) (node (node (lf 14161207443) (lf 702640708586242064) (lf 14161207443) (lf 14161207443)) (node (lf 16980074653) (lf 927837192293302318) (lf 16980074653) (lf 16980074653)) (node (lf 7047274537) (lf 134155385634932) (lf 7047274537) (lf 7047274537)) (node (lf 3195173) (lf 1062947375842476080) (lf 3195173) (lf 3195173))) (node (node (lf 1319055) (lf 756690501989793816) (lf 1319055) (lf 1319055)) (node (lf 1941707) (lf 9150512904345811009594) (lf 1941707) (lf 1941707)) (node (lf 62129856913457) (lf 972878683709046792) (lf 62129856913457) (lf 62129856913457)) (node (lf 3342675) (lf 8707854092572713254962) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483101701) (lf 13087637528) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431499) (lf 6715371533333206204444) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311441649815) (lf 107758515421220) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554745) (lf 91266444738596) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 95117487743115) (lf 113261241720910) (lf 95117487743115) (lf 95117487743115)) (node (lf 93696104730989123407855638) (lf 1134992876326617116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585337444088922144) (lf 909834883244310596) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023647) (lf 7453250308979743342630) (lf 2023647) (lf 2023647))) (node (node (lf 12282159251) (lf 6862891436130552741904) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 1135007173199233078) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 972854494452875272) (lf 16846266603) (lf 16846266603)) (node (lf 3522863) (lf 1098986069003108400) (lf 3522863) (lf 3522863))) (node (node (lf 10805813393) (lf 837761893560287256) (lf 10805813393) (lf 10805813393)) (node (lf 16040714439) (lf 1080980466318442580) (lf 16040714439) (lf 16040714439)) (node (lf 7718199347) (lf 972888579313844232) (lf 7718199347) (lf 7718199347)) (node (lf 3473761) (lf 972888582535069752) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597689991) (lf 138546787147800) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 981879287236476956) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133398212635) (lf 1004400584578973734) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 134148203610148) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301723147) (lf 136350985551939) (lf 5301723147) (lf 5301723147)) (node (lf 8120639543) (lf 6862972514117985091624) (lf 8120639543) (lf 8120639543)) (node (lf 1990891) (lf 118760544133190) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 9003074048749571244070) (lf 3162371) (lf 3162371))) (node (node (lf 12550643867) (lf 8043537100045640073232) (lf 12550643867) (lf 12550643867)) (node (lf 5839052807) (lf 117659287683158) (lf 5839052807) (lf 5839052807)) (node (lf 139104396091627) (lf 972868788104249352) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506491) (lf 129756868476976) (lf 3506491) (lf 3506491))) (node (node (lf 100617059377319) (lf 11543511064) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020455122562727954) (lf 9298276037806919712880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 882782497342259212) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375473) (lf 8117477227315245695044) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1677860873) (lf 89620667432988) (lf 1677860873) (lf 1677860873)) (node (lf 62125695639569) (lf 7822239228152575868956) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332555817045) (lf 1004423674591936554) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227553884) (lf 1062950674377408548) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10035244966473436872716) (lf 981897981551394894) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 11585104751532957909018) (lf 8855392010868080934952) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443613413) (lf 1062960569982378058) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 7453376411968333201450) (lf 3440913) (lf 3440913))) (node (node (lf 14832378013) (lf 783705506442493968) (lf 14832378013) (lf 14832378013)) (node (lf 180326886834184) (lf 927837187193028654) (lf 180326886834184) (lf 180326886834184)) (node (lf 7584211047) (lf 118756382998536) (lf 7584211047) (lf 7584211047)) (node (lf 3490121) (lf 8117459203021131530290) (lf 3490121) (lf 3490121))) (node (node (lf 57727112241189) (lf 1135007169977434136) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327672045651) (lf 1004423672310235144) (lf 64327672045651) (lf 64327672045651)) (node (lf 1117027414004498644) (lf 1098955282677366796) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 3391869) (lf 8117477228414757322822) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 878304191582781456) (lf 1062964968028962898) (lf 1204359)) (node (lf 101166412513416) (lf 1135024762163740696) (lf 101166412513416) (lf 101166412513416)) (node (lf 1098997070630109380) (lf 1004423672578670604) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9150697582724241866934) (lf 118756651892748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476787339) (lf 1080971124227833896) (lf 11476787339) (lf 11476787339)) (node (lf 417829) (lf 8855392004271011168284) (lf 417829) (lf 417829)) (node (lf 1826911) (lf 882806688410271800) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 115455700910116) (lf 974959) (lf 974959))) (node (node (lf 237587) (lf 819734300642705424) (lf 237587) (lf 237587)) (node (lf 16979959965) (lf 95669055127598) (lf 16979959965) (lf 16979959965)) (node (lf 8121098345) (lf 1098999263142862940) (lf 8121098345) (lf 8121098345)) (node (lf 3326245) (lf 118759604289584) (lf 3326245) (lf 3326245))) (node (node (lf 1826971) (lf 837755296490422296) (lf 1826971) (lf 1826971)) (node (lf 1941701) (lf 9150666026733141884986) (lf 1941701) (lf 1941701)) (node (lf 13577380161132323242088) (lf 9002839845076273135624) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490135) (lf 9003074055346641010738) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 107214866432024) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695816810658) (lf 7895963154052764991516) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9076798002144061571222) (lf 111057050353700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641107641) (lf 909820588183601188) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9731940485) (lf 117659288232022) (lf 9731940485) (lf 9731940485)) (node (lf 135802102669491) (lf 783720904437121064) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 118760409915460) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 1098969576328527910) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429905047) (lf 8043483056850111528976) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 102266124894266) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 765686706262540296) (lf 16040943787) (lf 16040943787)) (node (lf 3309873) (lf 108858631045168) (lf 3309873) (lf 3309873))) (node (node (lf 319523) (lf 981877083783626776) (lf 319523) (lf 319523)) (node (lf 1974479) (lf 9298239993616737894484) (lf 1974479) (lf 1974479)) (node (lf 16443662515) (lf 9002956938666584981512) (lf 16443662515) (lf 16443662515)) (node (lf 3162467) (lf 1062968271664152632) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208351879) (lf 94568469258268) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 1135001674567352348) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825607806998102042) (lf 891803992060379174) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980598971) (lf 909824986230177828) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956871) (lf 878301994572759086) (lf 9731956871) (lf 9731956871)) (node (lf 3825541145) (lf 6863008542915004121128) (lf 3825541145) (lf 3825541145)) (node (lf 8929278100447367282850) (lf 108858631249990) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 93465468076074) (lf 3227907) (lf 3227907))) (node (node (lf 12550627467) (lf 9297915697060171284496) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 1080983768879988826) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726061) (lf 9002758780282980319240) (lf 15906726061) (lf 15906726061)) (node (lf 3178821) (lf 129749620686896) (lf 3178821) (lf 3178821))) (node (node (lf 127005875314855) (lf 819750793317302296) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605361361107) (lf 122604673597448) (lf 133605361361107) (lf 133605361361107)) (node (lf 8389566565) (lf 1062926485121433612) (lf 8389566565) (lf 8389566565)) (node (lf 3482023) (lf 945863680867319876) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92918464454791) (lf 1116978477548199964) (lf 92918464454791) (lf 92918464454791)) (node (lf 1369155862660497424) (lf 8855256896282189807644) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 51133398294557) (lf 107758515421232) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 945863679390810148) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9731956873) (lf 116561319559252) (lf 9731956873) (lf 9731956873)) (node (lf 12550824091) (lf 8855401018067335692328) (lf 12550824091) (lf 12550824091)) (node (lf 1892455) (lf 1004423677276291154) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 8117477213021594533930) (lf 3326229) (lf 3326229))) (node (node (lf 270351) (lf 9150404794865009737744) (lf 270351) (lf 270351)) (node (lf 12175256455500754599946) (lf 1135002771931267118) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 1098953083654111240) (lf 16175194347) (lf 16175194347)) (node (lf 3260747) (lf 8117477217419641045042) (lf 3260747) (lf 3260747))) (node (node (lf 31338833174537) (lf 981886979388424216) (lf 31338833174537) (lf 31338833174537)) (node (lf 7852433491) (lf 1098953083654496264) (lf 7852433491) (lf 7852433491)) (node (lf 8121147507) (lf 7231952416195958210572) (lf 8121147507) (lf 8121147507)) (node (lf 3359103) (lf 118760544206918) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 1062958370959196230) (lf 90117)) (node (lf 57727649128485) (lf 981897974504865816) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510599237843) (lf 801717705861644300) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986798647) (lf 7305793435686459179020) (lf 7986798647) (lf 7986798647))) (node (node (lf 92368171745412) (lf 94569275613224) (lf 92368171745412) (lf 92368171745412)) (node (lf 3691405331) (lf 8855274910680699322396) (lf 3691405331) (lf 3691405331)) (node (lf 68725718556701) (lf 129749620613168) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549869) (lf 1098986069003108388) (lf 16980549869) (lf 16980549869))) (node (node (lf 720655664502898824) (lf 1135026965952036954) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816351084699) (lf 1116985074618466344) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911047) (lf 120960775348316) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 1098997067743658026) (lf 3522841) (lf 3522841))) (node (node (lf 188431) (lf 9150539902853831098384) (lf 188431) (lf 188431)) (node (lf 15772278987) (lf 9150422830154240180278) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 801715507442368520) (lf 16040943791) (lf 16040943791)) (node (lf 3457359) (lf 8707809056576439468082) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597579) (lf 1116999919636250640) (lf 129756868477032) (lf 1597579)) (node (lf 12349415560) (lf 136347495694360) (lf 12349415560) (lf 12349415560)) (node (lf 65426780905495) (lf 1098955282677751820) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528306077753) (lf 9003074034455920082956) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944059559947) (lf 107214062059566) (lf 15944059559947) (lf 15944059559947)) (node (lf 958521) (lf 9150548916650155622428) (lf 958521) (lf 958521)) (node (lf 1827035) (lf 1004418177973239864) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 134154915053604) (lf 2105591) (lf 2105591))) (node (node (lf 696349) (lf 1080943082922508304) (lf 696349) (lf 696349)) (node (lf 1515681) (lf 927841590339813430) (lf 1515681) (lf 1515681)) (node (lf 1925227) (lf 134155384815720) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 891820483057057840) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 85768349646872) (lf 1318945) (lf 1318945)) (node (lf 1062970471896088716) (lf 1080977167783559246) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194349) (lf 8707745983091911983112) (lf 16175194349) (lf 16175194349)) (node (lf 3244381) (lf 8117450199120411656248) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13221568645) (lf 10939531288) (lf 13221568645) (lf 13221568645)) (node (lf 15906218155) (lf 9297915703657241051164) (lf 15906218155) (lf 15906218155)) (node (lf 14564376788) (lf 122610311200804) (lf 14564376788) (lf 14564376788)) (node (lf 1121531563521802424) (lf 108856349163556) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11610988677) (lf 11543511107) (lf 11610988677) (lf 11610988677)) (node (lf 1107986675685277862) (lf 963864889532268584) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1990885) (lf 122608700686404) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 828753597881057318) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959660571) (lf 774711504548462608) (lf 3959660571) (lf 3959660571)) (node (lf 14295801989) (lf 1117005968829251662) (lf 14295801989) (lf 14295801989)) (node (lf 68727060930667) (lf 891787497707962376) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408183) (lf 1098989367538040880) (lf 3408183) (lf 3408183))) (node (node (lf 2751766533) (lf 95669054717976) (lf 2751766533) (lf 2751766533)) (node (lf 1728595) (lf 1117012562409160794) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 990866691792273416) (lf 16309182643) (lf 16309182643)) (node (lf 3342697) (lf 1098979471933636664) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122313) (lf 878301993364799516) (lf 1122313) (lf 1122313)) (node (lf 130853629149350) (lf 7895990175650529263644) (lf 130853629149350) (lf 130853629149350)) (node (lf 138003407790235) (lf 1004423674323501094) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 1062947375842476068) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222791) (lf 1080971125167358006) (lf 11745222791) (lf 11745222791)) (node (lf 16711622839) (lf 9297978760649094119464) (lf 16711622839) (lf 16711622839)) (node (lf 7047258149) (lf 945866978798223434) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 972878685990748202) (lf 3211529) (lf 3211529))) (node (node (lf 6241361947) (lf 954857688666898448) (lf 6241361947) (lf 6241361947)) (node (lf 8486466157489704943750) (lf 138550008840288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177901) (lf 765686710423339016) (lf 16175177901) (lf 16175177901)) (node (lf 3162439) (lf 7305793456577180106802) (lf 3162439) (lf 3162439))) (node (node (lf 8486285992611741450374) (lf 1080959575597105176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929206034056162730178) (lf 1004410478170505224) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028069) (lf 765688909446594572) (lf 139104933028069) (lf 139104933028069)) (node (lf 3424633) (lf 1098997069488488516) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 756683904920084496) (lf 990902975675990090) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 1135020364117164056) (lf 31339370061833) (lf 31339370061833)) (node (lf 134704470319301) (lf 891789698409218060) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130775) (lf 882782499758440460) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885787659) (lf 837761900606865448) (lf 2885787659) (lf 2885787659)) (node (lf 837769598262853778) (lf 8043708243428550230044) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733455517) (lf 1004410480989077554) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056891) (lf 1062958370958917668) (lf 1056891) (lf 1056891))) (node (node (lf 679955) (lf 1117024662070427760) (lf 679955) (lf 679955)) (node (lf 1532061) (lf 9298275998224501112872) (lf 1532061) (lf 1532061)) (node (lf 15503777959) (lf 129756868477023) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 118759201587248) (lf 3473695) (lf 3473695))) (node (node (lf 86441664369572614215221262) (lf 1116971880478933008) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 9150666024534118629430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 7305739390291907379208) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227987) (lf 1062968271261499442) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1089541) (lf 11543011352) (lf 1098999263142936668) (lf 1089541)) (node (lf 102816082665643) (lf 1135043453861691416) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804250415315) (lf 14965669924) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259417144) (lf 882796790993436708) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1206980094170578948) (lf 107214598930486) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339772796967) (lf 9298140883638609985564) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585320401457348640) (lf 1099000916973879352) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056431) (lf 129749620686884) (lf 2056431) (lf 2056431))) (node (node (lf 5838675991) (lf 774704907478597648) (lf 5838675991) (lf 5838675991)) (node (lf 1597507) (lf 100067101638710) (lf 1597507) (lf 1597507)) (node (lf 8255266891) (lf 6789032397843495747592) (lf 8255266891) (lf 8255266891)) (node (lf 3326251) (lf 990899676335603760) (lf 3326251) (lf 3326251))) (node (node (lf 2214797329) (lf 94569274605592) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339913230) (lf 963886874932985940) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255348851) (lf 891787499989942280) (lf 8255348851) (lf 8255348851)) (node (lf 3375457) (lf 972886383511781432) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617319431) (lf 131954482479128) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 927836091707932700) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 129757338239012) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 120952453464100) (lf 8389615731) (lf 8389615731))) (node (node (lf 1140973579) (lf 131954482970736) (lf 1140973579) (lf 1140973579)) (node (lf 1515577) (lf 1116987276863143976) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 1099000917779185732) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 1098997067475222566) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590957988797898440714) (lf 7600815242275805528080) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 6912860231) (lf 1080980470345105492) (lf 6912860231) (lf 6912860231)) (node (lf 1639378441600868458) (lf 1098953083654012936) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359035) (lf 1098993765584617520) (lf 3359035) (lf 3359035))) (node (node (lf 30239724216359) (lf 116559775957016) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020456222141603906) (lf 1117024657037197408) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121131123) (lf 76969035464716) (lf 8121131123) (lf 8121131123)) (node (lf 3309933) (lf 8707755023276515573828) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1140924421) (lf 963877533110681628) (lf 1140924421) (lf 1140924421)) (node (lf 26941189333009) (lf 9150368772665060474908) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956933029609626) (lf 1099000915765919782) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 945857082320945188) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1187857) (lf 1080971125435793466) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 927833888658145320) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 1004423676739420234) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 8117450191423830261802) (lf 3293453) (lf 3293453))) (node (node (lf 10537361549) (lf 1080958478233501712) (lf 10537361549) (lf 10537361549)) (node (lf 7046995977) (lf 819750796135940142) (lf 7046995977) (lf 7046995977)) (node (lf 9298240007368016167084) (lf 882780298319101960) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3375433) (lf 8707746006181656166450) (lf 3375433) (lf 3375433))) (node (node (lf 26940786663461) (lf 100062001020952) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929206034056095482002) (lf 118756383383560) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513108) (lf 891789696731316236) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3187075) (lf 1098986069003403332) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 94567664214032) (lf 1098997070428012626) (lf 1335429)) (node (lf 89464347790445215167578120) (lf 1135023662652096536) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 134705007206597) (lf 118756651819020) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 8707754992490189996044) (lf 16577781975) (lf 16577781975))) (node (node (lf 9597722763) (lf 981891932425502760) (lf 9597722763) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 7896161312436369653788) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980353237) (lf 122607492726834) (lf 16980353237) (lf 16980353237)) (node (lf 1007735) (lf 1098989367538040868) (lf 1007735) (lf 1007735))) (node (node (lf 12013756563) (lf 756683904919994384) (lf 12013756563) (lf 12013756563)) (node (lf 1417373) (lf 954858790057574446) (lf 1417373) (lf 1417373)) (node (lf 7584161893) (lf 120953259155548) (lf 7584161893) (lf 7584161893)) (node (lf 3227941) (lf 1098976173398310960) (lf 3227941) (lf 3227941))) (node (node (lf 1826977) (lf 94568469200920) (lf 1826977) (lf 1826977)) (node (lf 1663117) (lf 954865382027067450) (lf 1663117) (lf 1663117)) (node (lf 62129722695729) (lf 8117396129536604045320) (lf 62129722695729) (lf 62129722695729)) (node (lf 3359063) (lf 9003001997752602951730) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 95668450738200) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 6862945485923151052828) (lf 129205167038635) (lf 129205167038635)) (node (lf 118211661586583) (lf 122608700391460) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 1098969576328445988) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731940491) (lf 113262785298510) (lf 9731940491) (lf 9731940491)) (node (lf 93696104730989123407757334) (lf 9150666010240467468316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 1004413780731969604) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 828753594659766310) (lf 1958111) (lf 1958111))) (node (node (lf 14429642899) (lf 7600761199080276983824) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 927843789363068986) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 630578721601978376) (lf 15906726091) (lf 15906726091)) (node (lf 3178801) (lf 909835981346619440) (lf 3178801) (lf 3178801))) (node (node (lf 1319069) (lf 927833887449874456) (lf 1319069) (lf 1319069)) (node (lf 13893165199) (lf 1117009263874277460) (lf 13893165199) (lf 13893165199)) (node (lf 16577896691) (lf 909801898499457032) (lf 16577896691) (lf 16577896691)) (node (lf 3490145) (lf 9002956965054864048184) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134560903) (lf 138551552344088) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 94568469757980) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 67626072629275) (lf 1004403883113906214) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599027) (lf 828760191729549348) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301723143) (lf 136352529481848) (lf 5301723143) (lf 5301723143)) (node (lf 31339772715033) (lf 783718700582027304) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925315) (lf 122610043633734) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 882798990016774186) (lf 3187075) (lf 3187075))) (node (node (lf 14698127515) (lf 756683908678221840) (lf 14698127515) (lf 14698127515)) (node (lf 56630687948871) (lf 1080981569856733270) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177963) (lf 8117315064743311228936) (lf 16175177963) (lf 16175177963)) (node (lf 3522875) (lf 134154915053616) (lf 3522875) (lf 3522875))) (node (node (lf 96218610196615) (lf 131952938975256) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953392339) (lf 14966128703) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389599349) (lf 891789696731217932) (lf 8389599349) (lf 8389599349)) (node (lf 3408241) (lf 909834883848290372) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2751602697) (lf 85768349966364) (lf 2751602697) (lf 2751602697)) (node (lf 1369121227842846736) (lf 7896026204447548293148) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 68725987057755) (lf 122606955855914) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025498824900700) (lf 1098979471933243428) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10035244966473436872712) (lf 113262784675918) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 11585104751532957843482) (lf 9150539916047970631720) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906676933) (lf 1098989367538212938) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 891806191687614506) (lf 3457297) (lf 3457297))) (node (node (lf 14832345229) (lf 9150368766067990708240) (lf 14832345229) (lf 14832345229)) (node (lf 1663051) (lf 954858784957300782) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 990866690986606600) (lf 7584211023) (lf 7584211023)) (node (lf 3162443) (lf 891810589734125618) (lf 3162443) (lf 3162443))) (node (node (lf 31339370061863) (lf 927843783054671896) (lf 31339370061863) (lf 31339370061863)) (node (lf 6241820755) (lf 74773770788872) (lf 6241820755) (lf 6241820755)) (node (lf 1135041812513980628) (lf 801717706465624076) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 3416479) (lf 909835983359918150) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 927848735286345744) (lf 1098993765584797778) (lf 1335431)) (node (lf 12349415590) (lf 119853210615832) (lf 12349415590) (lf 12349415590)) (node (lf 1098999269653364932) (lf 76972794044428) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 1062968268711362572) (lf 2039929) (lf 2039929))) (node (node (lf 11476885643) (lf 1134999476013858856) (lf 11476885643) (lf 11476885643)) (node (lf 7852154917) (lf 9150539909450900865052) (lf 7852154917) (lf 7852154917)) (node (lf 794719) (lf 1004410481391730744) (lf 794719) (lf 794719)) (node (lf 974943) (lf 1062964968028782628) (lf 974943) (lf 974943))) (node (node (lf 237593) (lf 837748699420622864) (lf 237593) (lf 237593)) (node (lf 138550948757660) (lf 1080959579624177710) (lf 138550948757660) (lf 138550948757660)) (node (lf 66528037642281) (lf 1099000919389798492) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 990893079265738800) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 927827290380009496) (lf 1237135) (lf 1237135)) (node (lf 1613965) (lf 954876377143345230) (lf 1613965) (lf 1613965)) (node (lf 13577312605488510992432) (lf 7748515291257270468616) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3539287) (lf 7305793459875714990136) (lf 3539287) (lf 3539287)))) (node (node (node (lf 303109) (lf 113262784528408) (lf 303109) (lf 303109)) (node (lf 8633859947400709554314) (lf 8043537106642709839900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798002144061472918) (lf 115455096930340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956054201) (lf 93465468026916) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 95118293082253) (lf 117660831809622) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 819749701456150568) (lf 101717107859607) (lf 101717107859607)) (node (lf 942187) (lf 122610043617348) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 972875387187380262) (lf 8658067569) (lf 8658067569))) (node (node (lf 963870385950048390) (lf 702640713149677584) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1728707) (lf 1080966176693944378) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 74770012209160) (lf 16846250187) (lf 16846250187)) (node (lf 3326257) (lf 1062958370958917680) (lf 3326257) (lf 3326257))) (node (node (lf 352291) (lf 92365419511832) (lf 352291) (lf 352291)) (node (lf 1695889) (lf 9298276022413756923988) (lf 1695889) (lf 1695889)) (node (lf 16577880275) (lf 990910674404868104) (lf 16577880275) (lf 16577880275)) (node (lf 3228003) (lf 1098997068683182136) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355835527) (lf 94568940011548) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 6715398554930970476572) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 1004411579695415334) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 945853783786012708) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745239183) (lf 963877534318641198) (lf 11745239183) (lf 11745239183)) (node (lf 8120639529) (lf 7822239234749645635624) (lf 8120639529) (lf 8120639529)) (node (lf 1876069) (lf 122608834904134) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 7231925411090868355114) (lf 3285391) (lf 3285391))) (node (node (lf 14698111115) (lf 783720902826508304) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575865442498) (lf 1117012565899018330) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091621) (lf 765686706665242632) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227973) (lf 134148204068912) (lf 3227973) (lf 3227973))) (node (node (lf 100617059360903) (lf 837765192095219736) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410819158163) (lf 1004393985495842824) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389566549) (lf 1098955282677268492) (lf 8389566549) (lf 8389566549)) (node (lf 3506545) (lf 9002956971651933814852) (lf 3506545) (lf 3506545)))) (node (node (node (lf 92918464454789) (lf 1116982328255512604) (lf 92918464454789) (lf 92918464454789)) (node (lf 11216124826914795094032) (lf 9150404801462079504412) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725718605853) (lf 122608700391472) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599021) (lf 118760409694244) (lf 16980599021) (lf 16980599021))) (node (node (lf 88520417976457) (lf 1117009268907638868) (lf 88520417976457) (lf 88520417976457)) (node (lf 16845856947) (lf 9298122875837170237480) (lf 16845856947) (lf 16845856947)) (node (lf 7986815079) (lf 115455701016658) (lf 7986815079) (lf 7986815079)) (node (lf 3375385) (lf 909820590197129258) (lf 3375385) (lf 3375385))) (node (node (lf 778273) (lf 9297978747454954586128) (lf 778273) (lf 778273)) (node (lf 12175328513094792527882) (lf 9150666020136072118318) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 7231925392399170682888) (lf 16175194343) (lf 16175194343)) (node (lf 3293515) (lf 909824988243640370) (lf 3293515) (lf 3293515))) (node (node (lf 57728185999399) (lf 102261024309272) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327672045637) (lf 1099000913752653832) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 7305739392490930634764) (lf 8121147495) (lf 8121147495)) (node (lf 3383707) (lf 1062968272603676742) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90119) (lf 13087014947) (lf 1098987168515031110) (lf 90119)) (node (lf 31338833158153) (lf 113256140750872) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311307530437) (lf 828739303625916428) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 7453367388276404027404) (lf 7986667575) (lf 7986667575))) (node (node (lf 92368641532038) (lf 107213927809064) (lf 92368641532038) (lf 92368641532038)) (node (lf 7717969971) (lf 9150422815860589019164) (lf 7717969971) (lf 7717969971)) (node (lf 12839492374438441861204) (lf 134148203995184) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549853) (lf 118760543928356) (lf 16980549853) (lf 16980549853))) (node (node (lf 1204243) (lf 131954482479200) (lf 1204243) (lf 1204243)) (node (lf 138001260109979) (lf 1134999473396383784) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911015) (lf 122610312216668) (lf 16040911015) (lf 16040911015)) (node (lf 3244315) (lf 1062942977796407338) (lf 3244315) (lf 3244315))) (node (node (lf 778263) (lf 9298113855443775946768) (lf 778263) (lf 778263)) (node (lf 15772377291) (lf 8043708257722201391158) (lf 15772377291) (lf 15772377291)) (node (lf 16040911055) (lf 8707664918298619166728) (lf 16040911055) (lf 16040911055)) (node (lf 3490127) (lf 9002956961756329164850) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335443) (lf 1135014318145765392) (lf 134154915053672) (lf 1335443)) (node (lf 1400875) (lf 138546787385368) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 1099000914021089292) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515496) (lf 91262686642212) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 15944059559941) (lf 100067101294627) (lf 15944059559941) (lf 15944059559941)) (node (lf 958501) (lf 981870487116922908) (lf 958501) (lf 958501)) (node (lf 1827031) (lf 122610043519032) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 120953259130916) (lf 2105583) (lf 2105583))) (node (node (lf 10182981046451145162756) (lf 1116971880478343184) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 2105529) (lf 954863188104085558) (lf 2105529) (lf 2105529)) (node (lf 7315742795) (lf 1099008059235991647) (lf 7315742795) (lf 7315742795)) (node (lf 3195179) (lf 909834881834975280) (lf 3195179) (lf 3195179))) (node (node (lf 2214830105) (lf 1080949679992307736) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 1117005965339394126) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 9002893888271801679880) (lf 17248952557) (lf 17248952557)) (node (lf 3277149) (lf 882806689014251576) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13221601413) (lf 13087014936) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 783720903631814684) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354006221012) (lf 6980100132) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153058410315055288) (lf 111055640854564) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11611119757) (lf 13087637600) (lf 11611119757) (lf 11611119757)) (node (lf 1107986675685277846) (lf 981879288041783336) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1876163) (lf 1062957271447494724) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 882796793409601574) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107144219) (lf 6420223621556246741008) (lf 6107144219) (lf 6107144219)) (node (lf 1026937276495052932) (lf 1135020367338766414) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930661) (lf 118756382900232) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424567) (lf 118761349333040) (lf 3424567) (lf 3424567))) (node (node (lf 6778331173) (lf 100067101294616) (lf 6778331173) (lf 6778331173)) (node (lf 50033618231379) (lf 1135026961187078234) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 1062924286098735112) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3178861) (lf 9003074058645175894072) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13745036271623) (lf 878304192388087836) (lf 13745036271623) (lf 13745036271623)) (node (lf 130853629149326) (lf 8043564128240474112028) (lf 130853629149326) (lf 130853629149326)) (node (lf 9224371956933029675210) (lf 91266445205542) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 1098976173398310948) (lf 2072701) (lf 2072701))) (node (node (lf 13892706439) (lf 1135014320695902262) (lf 13892706439) (lf 13892706439)) (node (lf 136901614297257) (lf 837761896110571560) (lf 136901614297257) (lf 136901614297257)) (node (lf 7852630117) (lf 118760812568650) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 828755796904312874) (lf 3293449) (lf 3293449))) (node (node (lf 6241394717) (lf 963864887921655824) (lf 6241394717) (lf 6241394717)) (node (lf 7047012421) (lf 1117024660526923888) (lf 7047012421) (lf 7047012421)) (node (lf 16980484325) (lf 8707628889501600137224) (lf 16980484325) (lf 16980484325)) (node (lf 3211591) (lf 972885283597484082) (lf 3211591) (lf 3211591))) (node (node (lf 8486322021408760414342) (lf 1116988373152940056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043744303020015894674) (lf 1004411577682149384) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028053) (lf 801717702841729036) (lf 139104933028053) (lf 139104933028053)) (node (lf 3449251) (lf 990899677141106756) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 878294295977984016) (lf 1062960569982451786) (lf 1106053)) (node (lf 57728186064937) (lf 981901273039798296) (lf 57728186064937) (lf 57728186064937)) (node (lf 121510599237829) (lf 1004411577950584844) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130743) (lf 8707745985290935238668) (lf 16712130743) (lf 16712130743))) (node (node (lf 5033271307) (lf 927848736896958504) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376620322978) (lf 927827291588378652) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16980353243) (lf 1004411580500721714) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 1098987168514752548) (lf 1056887) (lf 1056887))) (node (node (lf 5570453523) (lf 1135039060579942512) (lf 5570453523) (lf 5570453523)) (node (lf 2072763) (lf 819750801236213806) (lf 2072763) (lf 2072763)) (node (lf 1108016365720617126) (lf 129757339123820) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490079) (lf 990889780730806320) (lf 3490079) (lf 3490079))) (node (node (lf 1319067) (lf 9150666003643397701648) (lf 1319067) (lf 1319067)) (node (lf 1663173) (lf 9298239977124063477814) (lf 1663173) (lf 1663173)) (node (lf 1974385) (lf 7453313342881852227592) (lf 1974385) (lf 1974385)) (node (lf 3277139) (lf 1098997068280528946) (lf 3277139) (lf 3277139)))) (node (node (node (lf 872488965) (lf 11544059928) (lf 1099008059235991656) (lf 872488965)) (node (lf 96218878664843) (lf 774711505353768988) (lf 96218878664843) (lf 96218878664843)) (node (lf 119311441748119) (lf 122607492284452) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710125199416) (lf 909818389160312868) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1206980094371930116) (lf 102266125443130) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 93694038668630720082395158) (lf 1080949679992864796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12987084341976450695200) (lf 891820484734795844) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 134148204068900) (lf 2056415) (lf 2056415))) (node (node (lf 3691175955) (lf 6420169578360718196752) (lf 3691175955) (lf 3691175955)) (node (lf 565315) (lf 1080963977670688822) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 7231754255613330292744) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 107759119401008) (lf 3359023) (lf 3359023))) (node (node (lf 6509830169) (lf 783718697226534936) (lf 6509830169) (lf 6509830169)) (node (lf 13893198023) (lf 981901273442500692) (lf 13893198023) (lf 13893198023)) (node (lf 7852679251) (lf 8707754990291166740488) (lf 7852679251) (lf 7852679251)) (node (lf 3408225) (lf 8117459206319666413624) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764803079) (lf 136352529055768) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349415) (lf 954857689472204828) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133398278219) (lf 134148203995172) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 6979715108) (lf 8389615707) (lf 8389615707))) (node (node (lf 3154255887) (lf 136350985551907) (lf 3154255887) (lf 3154255887)) (node (lf 3825655849) (lf 1135001675372658728) (lf 3825655849) (lf 3825655849)) (node (lf 1892547) (lf 909835982755938374) (lf 1892547) (lf 1892547)) (node (lf 2105593) (lf 1062940778773151782) (lf 2105593) (lf 2105593))) (node (node (lf 10537361555) (lf 7822176171160722800656) (lf 10537361555) (lf 10537361555)) (node (lf 5302181895) (lf 1117009267364134996) (lf 5302181895) (lf 5302181895)) (node (lf 1639378441399517284) (lf 747672308155727880) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3391803) (lf 120960775323696) (lf 3391803) (lf 3391803))) (node (node (lf 88859811084653856798556166) (lf 117659287601176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102157552558725185994768402) (lf 1135039055815114848) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389566579) (lf 801717702841630732) (lf 8389566579) (lf 8389566579)) (node (lf 3342701) (lf 9002902928456405270596) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1677795333) (lf 981891931620196380) (lf 1677795333) (lf 1677795333)) (node (lf 62125695688745) (lf 9297942725255005323292) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956382669815962) (lf 882798991828877354) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619436) (lf 118759604289572) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 26939175837705) (lf 1116994970222805027) (lf 26939175837705) (lf 26939175837705)) (node (lf 11584834533905444192282) (lf 7896161319033439420456) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7852564517) (lf 111057654505546) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 882798992432857130) (lf 3326221) (lf 3326221))) (node (node (lf 14832345243) (lf 1116987275252531216) (lf 14832345243) (lf 14832345243)) (node (lf 180324605132808) (lf 9297978763947629002798) (lf 180324605132808) (lf 180324605132808)) (node (lf 1957999) (lf 891787497708060680) (lf 1957999) (lf 1957999)) (node (lf 3424585) (lf 9002893911361545863218) (lf 3424585) (lf 3424585))) (node (node (lf 31338833174565) (lf 1080963973643681816) (lf 31338833174565) (lf 31338833174565)) (node (lf 1744981) (lf 122610043125768) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863588) (lf 118756651433996) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3219847) (lf 9003074065242245660740) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 107213927612432) (lf 990907373722501202) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 117654187327512) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 990910679573217476) (lf 122610043158540) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16577781943) (lf 909804097522712588) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403029131) (lf 92369916264488) (lf 10403029131) (lf 10403029131)) (node (lf 466995) (lf 8043735265026314502172) (lf 466995) (lf 466995)) (node (lf 14832803997) (lf 1098976173398679602) (lf 14832803997) (lf 14832803997)) (node (lf 1007727) (lf 118761349333028) (lf 1007727) (lf 1007727))) (node (node (lf 14161240211) (lf 94567663861776) (lf 14161240211) (lf 14161240211)) (node (lf 2072749) (lf 963865989312331822) (lf 2072749) (lf 2072749)) (node (lf 8121032805) (lf 122610311299164) (lf 8121032805) (lf 8121032805)) (node (lf 3260709) (lf 882806686598234160) (lf 3260709) (lf 3260709))) (node (node (lf 1269911) (lf 783712100156669976) (lf 1269911) (lf 1269911)) (node (lf 13624713357) (lf 8855392020763685584954) (lf 13624713357) (lf 13624713357)) (node (lf 70926084186161) (lf 828737105206640648) (lf 70926084186161) (lf 70926084186161)) (node (lf 3424599) (lf 1062947375842918450) (lf 3424599) (lf 3424599)))) (node (node (node (lf 106501) (lf 107214061027352) (lf 106501) (lf 106501)) (node (lf 102816082649227) (lf 7600815248872875294748) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061571270) (lf 108858027065380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283609) (lf 882798990016725028) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11610988683) (lf 116559776604244) (lf 11610988683) (lf 11610988683)) (node (lf 101717107957927) (lf 9298239962830412316700) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 945863680263340100) (lf 876645) (lf 876645)) (node (lf 1153058960071049438) (lf 118758396264486) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 12282159239) (lf 7822122127965194256400) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 954865387127341114) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 8707493781512778776584) (lf 15906726059) (lf 15906726059)) (node (lf 3211569) (lf 118760543928368) (lf 3211569) (lf 3211569))) (node (node (lf 1319057) (lf 954855485616750616) (lf 1319057) (lf 1319057)) (node (lf 16040714383) (lf 1135023662652194900) (lf 16040714383) (lf 16040714383)) (node (lf 16846332147) (lf 8707773004689676255240) (lf 16846332147) (lf 16846332147)) (node (lf 3514795) (lf 990910677626093624) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 756694358065217564) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 1080958479038808092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357961242) (lf 882796792805621798) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 882803388063301668) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301985295) (lf 138550009159804) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136297) (lf 9150368779262130241576) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990851) (lf 990900776048754758) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 909820588183650346) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 8855193839290336739344) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 1117010366875762774) (lf 47834057990151) (lf 47834057990151)) (node (lf 132507057873069) (lf 747672311913824264) (lf 132507057873069) (lf 132507057873069)) (node (lf 3350935) (lf 120953259130928) (lf 3350935) (lf 3350935))) (node (node (lf 127005338443943) (lf 136350985551896) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605092925651) (lf 630578720997998600) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121131109) (lf 118756651335692) (lf 8121131109) (lf 8121131109)) (node (lf 3441009) (lf 972892981386952772) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2751668233) (lf 107212853477404) (lf 2751668233) (lf 2751668233)) (node (lf 1369155862660497448) (lf 8043600157037493141532) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 53332555816989) (lf 1098971775352168490) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 891820483057057828) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10035244966473436856328) (lf 1135020368882270286) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 94905178124557991190806554) (lf 9298113868637915480104) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16443547845) (lf 122610043732050) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 8707755008982864412714) (lf 3490065) (lf 3490065))) (node (node (lf 990879889489084556) (lf 9297942718657935556624) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 58829979639883) (lf 1080959575597514798) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 74773770403848) (lf 7584210991) (lf 7584210991)) (node (lf 3195211) (lf 9002902918560800620594) (lf 3195211) (lf 3195211))) (node (node (lf 26940786663433) (lf 954865381221548056) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135158341) (lf 122604674154504) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982748884) (lf 8707664920497642422284) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 3473789) (lf 8707773038774536716358) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597575) (lf 954870333050617872) (lf 120960775422044) (lf 1597575)) (node (lf 11342758024) (lf 1117012562409111576) (lf 11342758024) (lf 11342758024)) (node (lf 1098999269854716100) (lf 122604942589964) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528440393833) (lf 990868890815528972) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13624500363) (lf 1135014319756378152) (lf 13624500363) (lf 13624500363)) (node (lf 958515) (lf 9298113862040845713436) (lf 958515) (lf 958515)) (node (lf 778331) (lf 891813887665029176) (lf 778331) (lf 778331)) (node (lf 909407) (lf 120960775323684) (lf 909407) (lf 909407))) (node (node (lf 5704491033) (lf 954842291477086224) (lf 5704491033) (lf 5704491033)) (node (lf 516155) (lf 1116988376643207214) (lf 516155) (lf 516155)) (node (lf 7584161833) (lf 129749620686943) (lf 7584161833) (lf 7584161833)) (node (lf 3211559) (lf 101162049536048) (lf 3211559) (lf 3211559))) (node (node (lf 1826967) (lf 954848888546885656) (lf 1826967) (lf 1826967)) (node (lf 1941725) (lf 9298113889528636407886) (lf 1941725) (lf 1941725)) (node (lf 13577380161132323242032) (lf 972885280778911752) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3359067) (lf 7453367412465659838520) (lf 3359067) (lf 3359067)))) (node (node (node (lf 565253) (lf 117658683621400) (lf 565253) (lf 565253)) (node (lf 8633913990596238000266) (lf 756690505747988508) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9076798001593970114710) (lf 14496292900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284696) (lf 97859890708516) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537279629) (lf 119859855065178) (lf 10537279629) (lf 10537279629)) (node (lf 135802102669479) (lf 837764099965665320) (lf 135802102669479) (lf 135802102669479)) (node (lf 106994141370981130044981282) (lf 990899676537126980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 8707664934791293583398) (lf 8658067553) (lf 8658067553))) (node (node (lf 3825410057) (lf 8855139796094808195088) (lf 3825410057) (lf 3825410057)) (node (lf 1613893) (lf 1116994973712973882) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 801715503818375176) (lf 16846250155) (lf 16846250155)) (node (lf 3391797) (lf 1098987168514752560) (lf 3391797) (lf 3391797))) (node (node (lf 1368227) (lf 1080956277062172696) (lf 1368227) (lf 1368227)) (node (lf 16174932113) (lf 981902372954128470) (lf 16174932113) (lf 16174932113)) (node (lf 16577880243) (lf 118756383457288) (lf 16577880243) (lf 16577880243)) (node (lf 3309923) (lf 990893080071340088) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208417415) (lf 94568469520412) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 6862972507520915324956) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139035) (lf 1004413778718703654) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 118759201587236) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892722831) (lf 107214061436974) (lf 13892722831) (lf 13892722831)) (node (lf 8120639513) (lf 819747497601056808) (lf 8120639513) (lf 8120639513)) (node (lf 7315726437) (lf 1062958370959122502) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 7453286339975785627690) (lf 3293443) (lf 3293443))) (node (node (lf 14698373275) (lf 819749699845537808) (lf 14698373275) (lf 14698373275)) (node (lf 963883583311200390) (lf 1135026964408533082) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177957) (lf 7231889363602151653384) (lf 16175177957) (lf 16175177957)) (node (lf 3260741) (lf 1099008059235991600) (lf 3260741) (lf 3260741))) (node (node (lf 127005875364007) (lf 927837185984806936) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361377491) (lf 828737104602660872) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 972868788372684812) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539313) (lf 990910678431400004) (lf 3539313) (lf 3539313)))) (node (node (node (lf 756683911430455428) (lf 1116978477548462108) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1369155862660448272) (lf 9297978754052024352796) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 68725987057749) (lf 108858027065392) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719085) (lf 990899676335603748) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 9731940489) (lf 1135023667417153620) (lf 9731940489) (lf 9731940489)) (node (lf 12550758555) (lf 981877084186689576) (lf 12550758555) (lf 12550758555)) (node (lf 7047274567) (lf 122609640210514) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 8707773023381373927466) (lf 3424537) (lf 3424537))) (node (node (lf 221207) (lf 9150422809263519252496) (lf 221207) (lf 221207)) (node (lf 12175328519691862294538) (lf 9298239972726016966702) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 7305712368694143107080) (lf 16175194319) (lf 16175194319)) (node (lf 3342667) (lf 8707773027779420438578) (lf 3342667) (lf 3342667))) (node (node (lf 57727112241161) (lf 1080966172666970136) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241820741) (lf 76972189581324) (lf 6241820741) (lf 6241820741)) (node (lf 8121147479) (lf 972878683977482252) (lf 8121147479) (lf 8121147479)) (node (lf 3408255) (lf 1098997069622706246) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155659) (lf 107212047581200) (lf 990910678834053194) (lf 155659)) (node (lf 57728185999397) (lf 1080977167783411736) (lf 57728185999397) (lf 57728185999397)) (node (lf 134704738771155) (lf 882782499154460684) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130803) (lf 972885281047347212) (lf 16712130803) (lf 16712130803))) (node (node (lf 92368641532036) (lf 878297596123529256) (lf 92368641532036) (lf 92368641532036)) (node (lf 7718002739) (lf 9297996768450533867548) (lf 7718002739) (lf 7718002739)) (node (lf 12839366271999406669852) (lf 134155384815664) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980484317) (lf 990900775847247908) (lf 16980484317) (lf 16980484317))) (node (node (lf 221203) (lf 136352529055840) (lf 221203) (lf 221203)) (node (lf 1126002723126591642) (lf 9150666016837537234984) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16577781959) (lf 14496366687) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 828760191729549360) (lf 3391773) (lf 3391773))) (node (node (lf 516111) (lf 981863890047156240) (lf 516111) (lf 516111)) (node (lf 14698504331) (lf 981884780768084022) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 9002812823478508863496) (lf 16040911023) (lf 16040911023)) (node (lf 3539279) (lf 990910677223440434) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1597587) (lf 107212852920344) (lf 1099008065946943596) (lf 1597587)) (node (lf 10994736874783047434250) (lf 1117024657037197336) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248573974) (lf 122606686879780) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 801731996492808228) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1206973497100812292) (lf 100067102187574) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1387172460663029796) (lf 8855419025868775440412) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1827023) (lf 101162049855544) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 1062970465587003428) (lf 2105567) (lf 2105567))) (node (node (lf 1237015) (lf 1134986279256260624) (lf 1237015) (lf 1237015)) (node (lf 2105505) (lf 963870387358842934) (lf 2105505) (lf 2105505)) (node (lf 7315742763) (lf 6124949611188743929864) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 945863679390810160) (lf 3244331) (lf 3244331))) (node (node (lf 2214830097) (lf 1116978477548142616) (lf 2214830097) (lf 2214830097)) (node (lf 61028197556295) (lf 1135020364117311566) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663541484) (lf 972886380290555912) (lf 140753663541484) (lf 140753663541484)) (node (lf 3293533) (lf 8707746009480191049784) (lf 3293533) (lf 3293533)))) (node (node (node (lf 107761535877253) (lf 131948911812632) (lf 107761535877253) (lf 107761535877253)) (node (lf 15906218125) (lf 819749700650844188) (lf 15906218125) (lf 15906218125)) (node (lf 16644776150) (lf 14966128676) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410180837560) (lf 115454224236580) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 6346382602072256233604) (lf 131952939393136) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107986675685179542) (lf 94569275064360) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1876131) (lf 1062972120760156228) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 909818391173873702) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959644171) (lf 6715371526736136437776) (lf 3959644171) (lf 3959644171)) (node (lf 1630279) (lf 981901278542774356) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 74773770305544) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506487) (lf 990907372917112880) (lf 3506487) (lf 3506487))) (node (node (lf 10773348921001831055364) (lf 102266124582936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 63228026216531) (lf 9298239996915272777818) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 1098953083654569992) (lf 2007157) (lf 2007157)) (node (lf 3244397) (lf 972886384317087812) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1140924423) (lf 927848736091652124) (lf 1140924423) (lf 1140924423)) (node (lf 130853629116558) (lf 783712103512260636) (lf 130853629116558) (lf 130853629116558)) (node (lf 8191345281055680184474) (lf 1062972118746890278) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 882806686598234148) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892968591) (lf 981891933633462330) (lf 13892968591) (lf 13892968591)) (node (lf 16711622825) (lf 8855274917277769089064) (lf 16711622825) (lf 16711622825)) (node (lf 7315693637) (lf 122610043666506) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 7305793452179133595690) (lf 3178765) (lf 3178765))) (node (node (lf 6241361933) (lf 981879286431170576) (lf 6241361933) (lf 6241361933)) (node (lf 4765294601) (lf 1135039059036438640) (lf 4765294601) (lf 4765294601)) (node (lf 15906676909) (lf 801715503818473480) (lf 15906676909) (lf 15906676909)) (node (lf 3227975) (lf 8117450195821876772914) (lf 3227975) (lf 3227975))) (node (node (lf 8486322024707295297670) (lf 1135002771930857496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929188018558074372242) (lf 909801897895477256) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205973) (lf 828739301008605196) (lf 136905641205973) (lf 136905641205973)) (node (lf 3473785) (lf 9003002007648207601732) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 94567663951888) (lf 1098989367538286666) (lf 1138821)) (node (lf 57727649128457) (lf 116554675683352) (lf 57727649128457) (lf 57727649128457)) (node (lf 134705007239381) (lf 909804096918732812) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880279) (lf 972886380558991372) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033385995) (lf 954870334661230632) (lf 5033385995) (lf 5033385995)) (node (lf 1089971177395601554) (lf 9150512887853136592924) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832853149) (lf 122610043469874) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 118760812396580) (lf 1056879) (lf 1056879))) (node (node (lf 12013723795) (lf 1135043458626453624) (lf 12013723795) (lf 12013723795)) (node (lf 16980074669) (lf 837765199745728558) (lf 16980074669) (lf 16980074669)) (node (lf 8121032807) (lf 134154915053663) (lf 8121032807) (lf 8121032807)) (node (lf 3178789) (lf 97863514603568) (lf 3178789) (lf 3178789))) (node (node (lf 1319063) (lf 9298239956233342550032) (lf 1319063) (lf 1319063)) (node (lf 1810635) (lf 927843784262795322) (lf 1810635) (lf 1810635)) (node (lf 62129856946225) (lf 7748461248061741924360) (lf 62129856946225) (lf 62129856946225)) (node (lf 3293523) (lf 990889781536456754) (lf 3293523) (lf 3293523)))) (node (node (node (lf 73733) (lf 11543273496) (lf 73733) (lf 73733)) (node (lf 129204361732267) (lf 6420223628153316507676) (lf 129204361732267) (lf 129204361732267)) (node (lf 135804250415303) (lf 122607894986788) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554777) (lf 118758396182564) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 86321394720907) (lf 107214867365946) (lf 86321394720907) (lf 86321394720907)) (node (lf 93696104730989123407855654) (lf 1116978477548699676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450695200) (lf 1004411581708681284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 1099008059235991588) (lf 2023663) (lf 2023663))) (node (node (lf 5838921751) (lf 6715317483540607893520) (lf 5838921751) (lf 5838921751)) (node (lf 581699) (lf 1116992774689718326) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 7305541231908302716936) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 1062957271447273520) (lf 3506479) (lf 3506479))) (node (node (lf 6509830161) (lf 819747494782369816) (lf 6509830161) (lf 6509830161)) (node (lf 16040714443) (lf 9298140914424935563348) (lf 16040714443) (lf 16040714443)) (node (lf 7852679219) (lf 9002902895471056437256) (lf 7852679219) (lf 7852679219)) (node (lf 3440993) (lf 891813888269008952) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4765048839) (lf 138546786885656) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060971) (lf 963864888726962204) (lf 61026184060971) (lf 61026184060971)) (node (lf 67626206978123) (lf 134155384815652) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 129749620228132) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301739535) (lf 136350985904248) (lf 5301739535) (lf 5301739535)) (node (lf 3825655833) (lf 6715398561528040243240) (lf 3825655833) (lf 3825655833)) (node (lf 1892515) (lf 945864779774967878) (lf 1892515) (lf 1892515)) (node (lf 2105585) (lf 1098969576328986662) (lf 2105585) (lf 2105585))) (node (node (lf 10537361547) (lf 7895963147455695224848) (lf 10537361547) (lf 10537361547)) (node (lf 6912925767) (lf 1135023665873649748) (lf 6912925767) (lf 6912925767)) (node (lf 1639378441600868452) (lf 6789149491433807593480) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3440955) (lf 14496366640) (lf 3440955) (lf 3440955))) (node (node (lf 88859811120682653817520134) (lf 119858310889496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438002440724053245970) (lf 1135043453861691488) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867109) (lf 828739301008506892) (lf 68727597867109) (lf 68727597867109)) (node (lf 3285391) (lf 972888583340376132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 85768349704220) (lf 22541666230281) (lf 22541666230281)) (node (lf 62125695688721) (lf 7600878299267658596380) (lf 62125695688721) (lf 62125695688721)) (node (lf 1810525) (lf 1004410480452206634) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619420) (lf 101162049536036) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10035172900632860393480) (lf 1116994970222878778) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11585104751532957909034) (lf 954855486422417448) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6778560549) (lf 122609103339594) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 8707746001783609655338) (lf 3375377) (lf 3375377))) (node (node (lf 10805813389) (lf 1135001673762045968) (lf 10805813389) (lf 10805813389)) (node (lf 180326886850568) (lf 9150422825756193669166) (lf 180326886850568) (lf 180326886850568)) (node (lf 7584211051) (lf 909801896485978120) (lf 7584211051) (lf 7584211051)) (node (lf 3457353) (lf 972886383109128242) (lf 3457353) (lf 3457353))) (node (node (lf 22542605918217) (lf 1116992771199516696) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132995625029) (lf 990866691188293640) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863572) (lf 76972793659404) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3375485) (lf 972888583474593862) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 878301992559493136) (lf 9003002015344788996178) (lf 1138823)) (node (lf 101716168335497) (lf 1080981565829988376) (lf 101716168335497) (lf 101716168335497)) (node (lf 1098999269854716114) (lf 990868890211549196) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16577650871) (lf 990910674673303564) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476770955) (lf 107213658783784) (lf 11476770955) (lf 11476770955)) (node (lf 7852204083) (lf 954848889352650780) (lf 7852204083) (lf 7852204083)) (node (lf 1135028616763703452) (lf 1099000916571226162) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007711) (lf 990907372917112868) (lf 1007711) (lf 1007711))) (node (node (lf 14161436819) (lf 783705503086870544) (lf 14161436819) (lf 14161436819)) (node (lf 2072733) (lf 981880387821846574) (lf 2072733) (lf 2072733)) (node (lf 7047258153) (lf 1062970465587028060) (lf 7047258153) (lf 7047258153)) (node (lf 3309861) (lf 891813885987192880) (lf 3309861) (lf 3309861))) (node (node (lf 1269903) (lf 819740897712504856) (lf 1269903) (lf 1269903)) (node (lf 1810629) (lf 981886979791339578) (lf 1810629) (lf 1810629)) (node (lf 70926084153393) (lf 8707691939896383438856) (lf 70926084153393) (lf 70926084153393)) (node (lf 3473751) (lf 1098976173398753330) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2483134469) (lf 107214597963800) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 7822176177757792567324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8191327264458147414166) (lf 122608834625572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283577) (lf 891806189405683748) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86321394720901) (lf 116561320181844) (lf 86321394720901) (lf 86321394720901)) (node (lf 101717107957911) (lf 9298275991627431346204) (lf 101717107957911) (lf 101717107957911)) (node (lf 827427) (lf 1004418178778546244) (lf 827427) (lf 827427)) (node (lf 2105473) (lf 91266444820518) (lf 2105473) (lf 2105473))) (node (node (lf 14429642887) (lf 7895909104260166680592) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 963872586382098490) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 747672307484622856) (lf 16040943819) (lf 16040943819)) (node (lf 3244337) (lf 990900775847247920) (lf 3244337) (lf 3244337))) (node (node (lf 303139) (lf 963862685005709336) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 9150666041026793046100) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 945830695518486536) (lf 16443662547) (lf 16443662547)) (node (lf 3539297) (lf 118759604682808) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355786375) (lf 878294296783290396) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943849737030778894) (lf 1116987276057837596) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 104576584825608357357895706) (lf 1004410480183771174) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 891810587452260388) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956875) (lf 138551552737404) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136281) (lf 9297942731852075089960) (lf 66524279136281) (lf 66524279136281)) (node (lf 1597603) (lf 1004423676470984774) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 118758664699946) (lf 3219847) (lf 3219847))) (node (node (lf 14698111123) (lf 9150341744470226436112) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768159698950) (lf 119858310938714) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980484331) (lf 8707610875103090622472) (lf 16980484331) (lf 16980484331)) (node (lf 3547567) (lf 1098999263142838320) (lf 3547567) (lf 3547567))) (node (node (lf 100616656707719) (lf 138550008840216) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211795902611) (lf 74773166325768) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121131093) (lf 76972793561100) (lf 8121131093) (lf 8121131093)) (node (lf 3457393) (lf 8117513256112264724548) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79790579942186610048679940) (lf 1080971123422527516) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11216124826914795094032) (lf 819740900531290140) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725718605909) (lf 101161445556272) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599029) (lf 909834881834975268) (lf 16980599029) (lf 16980599029))) (node (node (lf 9731956877) (lf 981901280086278228) (lf 9731956877) (lf 9731956877)) (node (lf 12550824107) (lf 963862685677174824) (lf 12550824107) (lf 12550824107)) (node (lf 134156258156740) (lf 990907373118521426) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522833) (lf 972888581595545642) (lf 3522833) (lf 3522833))) (node (node (lf 270359) (lf 819734303461523472) (lf 270359) (lf 270359)) (node (lf 12175328519692063694914) (lf 1116988373153349678) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 1062924286098276360) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 972888582132416562) (lf 3244363) (lf 3244363))) (node (node (lf 57727649128487) (lf 963872580610506776) (lf 57727649128487) (lf 57727649128487)) (node (lf 5704933445) (lf 1062924286098661384) (lf 5704933445) (lf 5704933445)) (node (lf 2023543) (lf 9002812825677532119052) (lf 2023543) (lf 2023543)) (node (lf 3506557) (lf 990910678565617734) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204363) (lf 981891930814890000) (lf 1062970472834891868) (lf 1204363)) (node (lf 101166412513416) (lf 1135026961187029016) (lf 101166412513416) (lf 101166412513416)) (node (lf 1761367) (lf 1062926485121916940) (lf 1761367) (lf 1761367)) (node (lf 66528440393785) (lf 1062926485121990668) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 7453250302387237781643) (lf 95669054717987) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 466981) (lf 8043744272225569259548) (lf 466981) (lf 466981)) (node (lf 778327) (lf 1004411580903374904) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 14496366628) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 204805) (lf 963849490866044944) (lf 204805) (lf 204805)) (node (lf 516151) (lf 1135002775152721966) (lf 516151) (lf 516151)) (node (lf 8121032745) (lf 129757338239080) (lf 8121032745) (lf 8121032745)) (node (lf 3227943) (lf 1062950674377408560) (lf 3227943) (lf 3227943))) (node (node (lf 1826959) (lf 963856087935844376) (lf 1826959) (lf 1826959)) (node (lf 1810573) (lf 963883576398102606) (lf 1810573) (lf 1810573)) (node (lf 13577380161132323209264) (lf 8117450172732132589576) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3391835) (lf 7748515317645549535288) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 117660831105048) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 8855193845887406506012) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136903762043093) (lf 14967046180) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410315284664) (lf 101158828245028) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11611021453) (lf 11543511075) (lf 11611021453) (lf 11611021453)) (node (lf 100617327796375) (lf 927836092513239080) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892581) (lf 1004423676336767044) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 9002812839971183280166) (lf 8658034801) (lf 8658034801))) (node (node (lf 10330428900450345598984) (lf 9150287701274697891856) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11953940565910645915652) (lf 113261241172046) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 828737101985251336) (lf 15772246187) (lf 15772246187)) (node (lf 3424565) (lf 118760812396592) (lf 3424565) (lf 3424565))) (node (node (lf 1400995) (lf 1116985074618007576) (lf 1400995) (lf 1400995)) (node (lf 1974417) (lf 9298239994716249522262) (lf 1974417) (lf 1974417)) (node (lf 16846315731) (lf 1062968268442927112) (lf 16846315731) (lf 16846315731)) (node (lf 3342691) (lf 9003002001051137835064) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355901063) (lf 107213927710748) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 7600842270470639566876) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003407855819) (lf 1004418176765280294) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 990889780730806308) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745222795) (lf 927848737836482614) (lf 11745222795) (lf 11745222795)) (node (lf 66524279021593) (lf 8855256902879259574312) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852597349) (lf 1098987168514957382) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 9002812842170206535722) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 837764098355052560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035941177349128326) (lf 131952938975328) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507057823917) (lf 7305676339897124077576) (lf 132507057823917) (lf 132507057823917)) (node (lf 3293509) (lf 828760194950823986) (lf 3293509) (lf 3293509))) (node (node (lf 6715398561535624495238) (lf 954858784151683096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953375891) (lf 1004403881100640264) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641320661) (lf 747674510937079820) (lf 136905641320661) (lf 136905641320661)) (node (lf 3252619) (lf 118760409989188) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79174032212100) (lf 1116999920441557020) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 7822257242551085383708) (lf 1466419) (lf 1466419)) (node (lf 53332555767837) (lf 122610311200816) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050869) (lf 107759119400996) (lf 17249050869) (lf 17249050869))) (node (node (lf 10805715085) (lf 117660831187030) (lf 10805715085) (lf 10805715085)) (node (lf 16845856939) (lf 9298140890235679752232) (lf 16845856939) (lf 16845856939)) (node (lf 7047274535) (lf 1062964968028889170) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 9002920928561263624234) (lf 3473689) (lf 3473689))) (node (node (lf 221199) (lf 954842292282884112) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 9298276001523035996206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 972875385174114312) (lf 16175194287) (lf 16175194287)) (node (lf 3359055) (lf 9002920932959310135346) (lf 3359055) (lf 3359055))) (node (node (lf 31339370061861) (lf 1116994970222805016) (lf 31339370061861) (lf 31339370061861)) (node (lf 7852499029) (lf 1004393985764278284) (lf 7852499029) (lf 7852499029)) (node (lf 8121147447) (lf 828739304229896204) (lf 8121147447) (lf 8121147447)) (node (lf 3441023) (lf 990900776652734534) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p33059 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7a3dfc7fd0d3d1ef6400869e8f771ffc34f47b98ff21a7a25ec7bb09791c363dc84bc8e171efc25e47098f7a12f20c5c70d03151c16385818a8dc31c240c5414b8e0a052a005c6e100151b7636e800a8db31b6400546d58daa002a368c6d1001512be0d4849b095e1eb43f981430fe2193c33787ab0ff61d2c14e82f0a2270eb41c542f5863a0bd2176c31d05d90bc618e82f085e70c741794459893a116222ac49d08a9109624f8424884f127c21343ab89420eaa1bcc33106f10df6198837c86ef0cc41bb43d186660f42888c49b095912a624d84a88957126c2554345866a0d12043c4a3010d435e0de90d6a143142c850510f835e42b2852c5c3214941de02b9076a0bf070482f5093863a424a84ac4a321290ede25383b6846f06fc11b423b837e08ea11cc1bf04711196251846487170ce41c543e386760f8a0f2c1bd03c907860de81e083cf06f40f3423d837e08f2145c1c105150a3e0e0828e87d70cec1f543e586760f920efc1bd03bd0d8619b8360887b129421e443b894a10ea21cc4a508710a4e0e08292851b0704146429183820a4211fc1bf047d0d8e19b836286bf0cdc1af435b866e0d6a1aec33706b90fa619d83e8886b129421a4437894a10da236c4a308d911a6251846888cf128c233446b894611aa87ec33721f9435619d90d4a19b06fc86650e389ae438a82ec4a520b942360e0908ca21b1fcc3f8866ea2171ebc37ec7e50df944260ef81e50a0a0992883c19f0d6901f613080e301b601f2882c4cb0bd91c863f287208f331ed43cc47458fca1d12881c57f0b4d4406284863ea1ff1ad412f81a0a1fb01842858362a1f7038c06f8028a1f3133400e81e2a1ef0fe42008fd487cf0cec1f350f581b6413a879c3f91fad43c620083f91fb13a5e06b81a09cf33a5c73c83f31cf912c624d84b0868b010c1a250ef9fbe0ff480e50ed8af615e426c50eb8f5e1f8e3f287e2a1d3126c0d4847f0959405e7f383f7202d439e35186a90d110f9e2e183e6a1cb3cc41fb8f4a87cf045c1f350e3899a00740f250e18a4e022c25e82270f7e1cae3aa872aa1bf005400e807ca1bb434c86b50db9d2a0fbc73d50d9894a111286bc05503c9435625184a507c5434e28485050d693a5e1fe83f71d2d42463639090a1a30cec1f346e58f521b92867c2c7026a020a12ac0cd04a9433629f809d0479432e35c85d30cdd08a68618228a193098c863c5870b061362114c1bb011608a27e3d0c71fbe0da47e350c786d60d9c7fc472981161ca2862c3af0715430e3c686e6a1831aa43508644a17f1aec33750bb8b6a16e41834729866214b439490baa17b00e485b50bb8376024411450b98bde16dc20a50b789ce0cfa369c4e70a4e0cb40dd808b007208a4369833e8ebf1ea43af50b589e21a0c2f650b38d0a42c620785ee8df31d5437c50af8992132c33150398a1640e2856c49b0d8612ba855c6530d8a1ad2854c337094e12941b150a78122089a7f6d0a709da13a47f650a79d02139474150a5822e0faa158c31f0561428e19b805b01ce0d8a850c2b52071427e252903b005205340d0472d8ff61cb284ec7ad0e0f1fcc38346538caa194c26c41e3837a078a81cc1bd2071426e36682e3065142660bf80f0a12f15d4136859ea12b196c1ec84688f671ed43d950938ca2052417850918af21ad2847c4a30cc21ad2846c5c3022e0a3a845c0db211306d40815073897a41cc2a646e38136133c26684c9047e055401446598e221fb437141c7838e3eda323c6590d69190e32386a30c85421e3638688a10b0e347d050838dbe1c4a840c7930ff61bea83fc36b1f4141f61049032a0f719a42a65079840640ca83bc4c5097e0d7a83ac549097a41ce3e287eb0f7141c62c98548a0d314942a441c79cda071c834506b8a4e15223e3c3651f411dce17e81a08e471d6c36fc7df0f8d03ee0b780fb018d1b4e8358722838f39b427a8fa1007e06dc2788fb909b6131425f836506d63eac6c8805706be0eb47d885250da6071c1018f188da71c5c36f875f0e1e1b4c3b98e6d09ea3e8401f832d1f6e136c26284bf20e23ec419f83fd06ca0dac7da8fab1b22015c1af83a506f602341cf8dfca0e313d47d0907107fa0e3c7da50719cda13d47d0803f065a136c19f506f8c2e04e41625061865a4182836c77320d71fac3ac5069854a3eea833c017001e01fa832c7730fd61c3a831c0fd00fd4186275803d08020cfa82fc5c10cc20a4282ec617027210e282dc1a9031612b438487fb0f5541663b987eb0dcd415e0b380aca0ab04ac2fe813f20a718ac828c7010f6a1fa2827c57f04cd153e18f81290bfe0acc31587410ff61f82043c65708d10216043800d0109152e2a784b50a9541362538589076d412e81d81a08ed31ea43b450498d3e167c3fc87fb0fa11f063f587728ec71b4c3b1478d8fd61c8a36dc6db0f191b5e36b87c08ecb1b5c3b2472986f61dec39450478a9a1dcc3f587c4a08b15342a486bb0b3d1c763f6871c8ef71b7c3bd50438e3a1fb4392471b8fd61c6a820c33506891c9e3ef8726a07f1ec4379c7d90de540f60d880b702e940ee0998137005104c609a8131005140e603081e4a06f1d2c3fd87ee8beb01e403d80288bdf17d426185eea06b06f400e84cd03cd369e1b2836b1b4d40ce0db81c6a06306f4265828903cd40be02c805d0341) (ReplayFast.packedGroup 6 0x150c3a587cf217e17641708a7b0502180c17784bd0e4e15c417845d98bee29ac43e88790652176435282f105de084c0a3822714f61c9c30184bca13342641849116a2771a542c790c4a22f046c4ea48d191a20f0284cc6bd090212bc8cc48d189121a9435080e70702099c1db846503aa074c468504587560ea427e917706f9084e0e8826703360b1a08cc119156624fc1098a5697231c8410a48ed8a1601841b04213835e1af41848a85042612c2468c3d306c1176613f828114f607441614571828e089a109c64f035e1af43d5874b042629048b68a6b11da06bc3d886f32275084e35e8213065213ee17089a714f60a1e09491a084271ec437987ab0e961cb432781af10fa21e435e86a5064a465c53585a101e22344373828709f6084a143c7b10fae1eb43e7859d0cda15bc2b885cd0bb21c32109c6e70f1a1ec43eb87ab0e96193c18e86bd093615142a18213044e0a1c1774b8386122a12476c0cf0b42162454748d18f621bcc3d5874b01e603c401688cd815613ee0a3808b05e5084e37386eb0e1a1f2c2b8904509f61ee208cc6bd035212043fd84af0f5e1eac3d687b10e421dfc38387cf0de61f5c08c8b83233623b4466896d11a22d9456590990146029485f916d234e2c745a18589042523b68d187ad0e0e04643d886f32132028c05288ec91df039c88b48ed8f621f5c37987ad0f9e1eac3bf87af0e420ca418482cb17322ba447788ed22da2dbc85f91a71722039c2c4826700e614740e48214a34f033c2b983a9075603cc2ce859f0a4a13f402685450ffd42fe2e6864b217d466e0d487fb0d7a1ebc39086a5234e25b45b28acb22da466c58e51a78d7a120425791a7234546b628e9096a357029c8d4c6ed0ec1469e0d487fb09021a943d787210d7a12bc1848b9915d245b45b7919b8782084e073826700e614740e48215053e084a5c1c4810d7a12bc8cd8b8312da0ca48d2c2cb05c227548ad8b2e97072e0c8d1c30912f92e0e35e8b82a33b16241e04b8386520c2416582e113fe456c5c1519b8d7a1204257919d167a1a9c352832503521fec3d886f30f561cb435e896d16ca465c58e919b12da099c13281d105fa2cbc0d0812713aa46861679158a33f1ddc36c519d8d7a120425783092331466e07383c0a333046c4ff5197819a15d40798255232b018c0e48220a32742dc88851918a0e0d823cfc79f0f59463e3d584b0a31b05340a785f4a13f02dc84f518b80c604fa8c4c14d029e00a28c3c129027d442628e8073221146162a691838dda1f328c0c14105e545fe30786b4a2fb15dc1d4517b8b7a1ad2129c57704a545e636b8710a2ef1dec384517580ae01fa8b9c53d047d45c63b6836ea2df1af4888516d8f621f5c37987ab0e5a09c40668575212e09540fe80f2a2d7050c32782f2a2d314d411c516789ea41028b2c76f0f61458e3ca8426a2c301c407945a1819205fc2d0515f8dda1c2a89cc15322714576891859ca2b704a48acc1af00e2442e258910b027d455e35086a508d611a486683db21f60992060c0c102e9431636190c5221d455613082670b0608f28a0c6fd0de103d6038914101e9454e06a83aaa2a31984236514f8abe13628a6c3490c0a04bc213514b847e09228a4c2250491451e02a81e2a28b1d443d99110a28703cc8a0c6f30f6212c284cd09902d144fe095813ea27b054c235513b80e603ca89cc38108d544de841854ca26b44bc1d4513382ba198423545a185e60894132459b8b421a3c2cd513181b60992897c373074544b62b285e90d1144ae84e8168a253195c23551278ae60d241d551258da21d62891d11d096144861a4836ea23f444488ec7b30fb51f763ee80f2a2371dfc37751198afe099288bc58904c944562a08248a21303cc3ee859ea1c3193422a50dda222431633890b78f9e1eb2853d03f01e542460fe8e4ca0f702f40ba50798ebe1c22395c72b0e15416e06680f2a0af1b843d5480383660ca2400c05100a606823ffc6dd0e111ef60c587bc8fbb1bdc3ee47fd9c8213ac72847fb8d7a120488847f98afe098a3a9c7530f6d1fce08b85c305211fc60dd90e08fdb0ce486247eb8936416a3f2c1bd22111f7e0de90dc895b1b0425647d9806a415a3dac4e520f5153e16b854e8cab19548484255864209523d4c32d216d1e1629690a681f7010407d475789c641e2129c32104a5089e0dd822686ff0cc41bf42b3863e0aca0e7c1b9039d07360dc81cc86f70cc41bd42af863e0aba156c31f05590bbe18e82ee84af0c8412b433f865a0cfa1e7c333079d0d5e197835687970ccc1e543cd86660f3222bc49d08ad0ea625083a88ea71d5c3a947498eae1d22398c7570e611c0e3ab87028def1d5c37b418b8f6a062a3b8c7b50f091bd63da86f48eab1ed43b847018f6a1c02005c75500151cee3aa873a8e331d5438c46ed8eaa1bb236ec7a90db91e9e3d487a68dd71ea4375478f8f521e3a3ebc7d90fad1e0e3ec87828edf1f643b7473f8fca1cfa3cac7e50f291db63f2876c8f9f1fcc3f8479f8fe61e7a3a6c7f30e991cf63f9873c8f731fec3dc46e18ff61b823cec7fb0f391e4e3fd87928eff1fec3bf474b8ff61d2a3a0c7fb0e811e963e787a482971f7c0a547a38fbe1e8a3bbc7df0eed1cde3ef87368dd31f7c37447358fda1cd2386c7eb0e191b463f586d08f131fac3c4469f9006)) (q (ReplayFast.packedGroup 6 0x2fb41b583691976334c87e835d06b6318402480170032132426581b907160fac6738cf5072e0e641cd83311a0a343460a844d0a4a00b4046837d0efa042c005529b80aa020a94cc24d03994a5e2db90d4a52b0cec852529380ae0d72948ca9d251f11cc54a528d8a4a49562739254a51743ac8885289837a086a256c49b08fa174425691cba1d6189a4d0c9a12396268a943c40b06894a1636586448c8f1b1c3235283856a40c41475281809e0732468c5ff11a149fe14e82a51a7949f625d83d0a4f7195c2325279899607928bcd179206549de1078e50a4eb0e949355273811a029a938c44924de1b2c35a526f8892182c221526d85ee0a42935c08d0a4a0dea38ec2b503c91b5638e86d4a4d30ad414752678c2e4732823c08d0a4a411c1bd5265806e00c4696471f8e6e1c7a931c1eb2065498638e8710a4bf00fc277833ea4bb18e4859525b89e217ca2a6c5270a99496631c85eea43b010490e52578e36073292ac33f0e461522929d21f2065494600f828aa49f012c09e8076a43f487c38b47b58a4e1ed2926c08d089a0df2925d0830a91491e923870ea493101c3225245a48a1f2a923c7c106f549163759238a48716dc86846d78dae1482920c1e700aa088a91fc4d10bd948f6146828b099648ee00c81e6a473022c05352378992079a91ac53f013a08fa919c5270e1948c6296837aa45f128406a818a8f1f1e3c38b522d8a1601840f3522b8c36112290dc08d243548a6214922780ae0d82912c0910a5a0df2911c08d015548862148442a43f1d7c19f521d80ae418a90dc7170dd602aa90cc5b70bd5485e37480a6a0e3137483852158b720a32909d1830155484604580aa8dd31ba438943cf8e221b5c38986df09c6164c2a484b90a4104362d8810d079d483e27a84110689483627a8344a41701540ef4e37863a193c3dc4e359c6a0d9471b43e189960d7c1f0843ca4131b2c2d3517b8b8245ea157c5ff05020b4415752078c9e19c2902c26504ce08bc0ea84d8a40715d4137859ea2fb03548be52018d461abc2d351ff88e619348fec6bd035242643fd5157835e033c8ab84b08d1f033c3cb87930f061eac1d5868f23e119860ae866108d1190636285e50c8142fe35e90bea3f7035c06c8028a3f3050c8fbc64f05e147d630a82c8a3e71af42399110a3e306bc25851ef8c0a04bc15951ed836a47ae17391e0a3d30c2c8aa51e78e9a1efa385c7190e153ce679c83671e5947962408af4a3c708147264673a16e19ca8f0c6cd0651477e8ef91e11cde080478e51e1841e082471f51df9ad236541018d3ea3bb1ebc3d887e30fae18ac34c85988f6f12c48eb87498e921eda8edc4070879476623d8479176944ae0d4814508ea44ac88851bf85ae46fa8ebc2d7025217fc15951d593a22d7c59585190a9d474e2fe91c50fd21ecc3cc84b102ee10928e8d1cf16ba11d452c51cf88e6120452851cd827210f28e5c47313514726326887ca38f06b409f51c58bfa189a8e1c3491ff14706094812b164d46fe09491b0a37b045408881a0a37704ac8d851b98a3a0dba8dbc043010546d61e98434a367003c00b8082a3631b04885c1ad2215461e0389186a35f1254060898b005115160978544a34f025c8d2c5350475468e2dc85f083b7038c0ed8266a28706bc8a151a18082031a82bc49b0256415c258519b89e217b23c3c5890f0d4666038813ea32f14f411e517784de29aa8b1c7010e8d15c614d8d78823315c408c515b900201fa8abc3a922831e0c3d85115844a44525ccc1c90435262e0a6817492fb001405545718ae22e644c68983061625f44c58924a2770a04849498b8c9e176c35d898b221f11f40d690be97330c2c5cc4b83825e2e0a5ccc57117321aec189910ea27304e421d4b9997961af45cc510f96c22d3459e85db08fa193c33790b7221d43761378b1ca18b09c45654b9997962e645db81af0c9e11f42ed90bfa222426685b866e9707127c18e860505022346158869f8e921a7a37bc3eb083515c62b886f690fb1af486e46f7862625b22b8c87d0ae21bdc5c1847311a13c6e19d833908cd234635d831316b64694565849502a6030446788d3035e0ba478d88d1163a45b425848d1a1f6234278dc153092a0f6c0ba839308cd234625181a102620aec39386ab04cd1bde2b883130dee2d823c3c0e704cd1bde194830b06261aec0d784730ded1cc62dc841a8def1a8424a88d3119e2d6c0a988d1227203048ab87870efe2d0c58e86f70e621f44067857304de465c12a80f30b3e07f456545718ae22e0e1898b608ae31aec24a8b831e360b2c189915b165e0b8456582710ae13c6e18989d49707443c3d687cf0f561dfc3a581af09361aec24a832906260c2c35186a5167a193c33788d116b60524849829705023c6c597826f097a168458e48d1919e234c350849502a644e423580c122ae2d0c1b98b1d019e45f243ec31316c921e609f818301e5151630282b08233046455781190a891c9e1c3815b08d517668b187808ae302146b9807300e226fa109c6a30d4a084a2a2c11b144513ee8a080ee895f120425744bd863a1d2c37082f1024e09fc16241198232426452b8b83127e2acc137827114821af425e847d08e62a6c55484fb14d6234419444bd8c9e0c741388a41035e09bc43e88790d7a126c888913b218a1eac3d687b90a8a) (ReplayFast.packedGroup 6 0x34140b384a50946129c1c68a8b19cd30261cd8bff801245746134be38b6e0faa5e9c05500fd1ef613880f28b6316e4934400997fe330c0048cc709e230cc341829f0532326c645863908a316e42f6400999862ffc61984e3036e314465b84510012309c19787bd021600ec819870f0b6231bc5e98c09072632cc04886d1009201346498be297a7330c5ff87bd184e0cbc00484511866138c2d88c6f0076314465b90330e1e042c0db808b0da201345e98be28b6300ec6288cb720661c3c0db84991966149438685a90b62322c17b828d056a0a7c64d4c47a5222a5a228ccc317fe11446194bff8822034a506c6c1225500266138009188d0f96226927d249900261f28c5f141a31843de8c53082210346358c6309be16b41cd8bff071a0e6462e8c670a4a0022629c0d318c10f966308c2707ca311e1b28c5697a7067c152829f0532311c6358cab192e015410b82b50e3a132c5e94c4785320a7c623920f18ae326c6458217056a18e41744c4785320a7c359819f194a3184647821700aa16e415a81df051a0bdc1324a0d87da314c6238cfd053e328c64d8a0d1975328e1f6929707fa0fdc67a8cf924ba328a67ecc4718a6330c66dc2a51995330e1b28c26988f314c6238c330802313a623cc4718a60fb4613929706ca32da623cc5307da0fdc6234c5399860fb426190d509ea0e5c6294cc387da0d1461383ed06d2034c5f64c5398a6346c1fc8cf898a70ffc1f98d008ed31da438b4c2798a612942538c2698a7314c1528cda98a70a7c6298cfd18f718e46614c5b86ba00348204c51880e4a5a5edc3fd243d2f4e14682f70fc91ef627c84ff09fa1ef45ed8bd309fe13f43de8bdb09f2316c63d8299053e31449508c52991b00641474c51894a129c62847bd89fa13fc67e8c8d06d61ef2646c4fd09fe12946468c53254a336c2088442a54b0a8463d4c8d89f24a7c27e84ff254a336c208863909ea17c42dc8c8d053231ea952c2a518f533be0218ceea543085c02a871c98a3323487e8c5097cb0fb42214bdb894a129c5f290fd17b54a7e25284a706b5314e25284a7193e43f4629526d842e435a63dc4a5094e31ea919c2b5051945761b28cbaa1b306ec26e9232978f2ad45e3847517991d5e01b8756a1530cfc83ed1a90155418e27f804b03fa073268ac4e320f934262719032995f14d411e4c7b89fe13f4613cc2721fa30da1f2c4a5094610141f2477b819e450a004c44d066249343bc877b0db61c2400483d08f7b129425384ff09fa315c87e8cae88a3080c63d444f88a2113c3de4cfd894a129c63090fd19a533be10b929a99b712942538c6b21fa3382661c4a5088d32a65048cd698e7318c87e8cd6988f034c65d4c1d8a6a15aa5c2c6c322b90c6634185f282c702841d1410582c643646618c4709de041460e803925420fb418c833f020a345486c8cc3183a00e43b086ed170a02ac639808d2151058e0828c1d2542058c0b38d15081e34225fac5b924d92e160828c1d21b2330c01c81672421041695081631a12101c2078cfd1a2a04145c2844d19dd04160b18d09020a12942238639195204f45fa8c938082418a5c2c1631a12041425284470c7232a409e8bf51926067435884a3094e015c02a8cdb058e0d241678b849927324c677c39319dd324e86c8cc302c64a84684840f1a2a101c67e810b07da11341e68c93253d4366950816308223422854c49919dd2a2e2268a8b06922a7a691d0eb0c55347e83687a8992714943c586db0eee1d741be80030f512f4e02b90a887cb0f9486a8a958022130c8204a1d88164a5a506c63921b1282625284a72525280e05081930332128c0b38175089a0fcc54a49f789462a745d784751769126625184a70843027429f838a878b16e41484105820a0c6668492a1081e058a188c017018d034e252844281a3034406986d082cb1f8c3154105820a059468a84a31342064c0cc8175018a275a0b2cd15094604144d083130946273c23989d082c7348c1528c46820b311c1e28d150532324c8528cfd07e6058c18c89cb1a2a059414c8c93214a33f41f985b902c60c4414881050d06347c274803b036e4a944fb84a3094e17949568a09143a336c22683c7255e33ba1e2c4a50c364a9a0b1c16302cb0a946914163807606dc95282cb1a2a27dc5e984990946129c2e386831a3e0a642748c93214a33f4199810b07e628342f292ad19b61084684841119860cfc3ac87610df204940b28163078a286c5018a1d06aa1b0431686d10fd203440c543c58532324c8528cfd1a2a0f149554a0d89462832956c4a7094a1794223835d00ae002a852c4a509464a521e2cd15255a0a6464986831a3e13a401d81b7254a27dc25284a30672429467e810b078a0f1c9578cdb2563129425184a706b60d74264801707154abe19984a50946129c1aa83531a1218e4222841119860cfc3ac870d0da2148c044838aa55b129c4cd847514094aae2268ceea55300fc92949a193424aa450d8481143d4aa623a847b144928365068a0f08ea2672953c4471a114a96654829f188d4a8e31f844684a7035412952a1894a110c68451e78ac2169a88ed11d0b3d286632891e7227527de35986a7094a27dc2d38563139927de2528a15142e1b0c4e6830906260c544fb899f095e286294fc3a11a3d4a7607583c08017129425184a71a12))) (q (q (ReplayFast.packedGroup 6 0x47a439ec11b14a9144631c84f6850b01f419182cb0a2207a417082e7043a274c1428b648e531b04287c1ad09610a1659681c923ae1d043f087430e7a1d1c38084c1097e461c4b5827d25ee1ccc99c92d325ae12fc99c85ff1192096c39485c709ea0a9c31482850a1e436471a4511864614445b28d4925ee2b2428f8c531a8d35265b28ac91a9225aa188c00d0621352628f80731a8d14465648323097e0b8c59689d30a222c6c0f081cb1c62083c69b4511965a2b2446484c30496467407580db04f24c7c28887329a73083c74f451180ea35246a38d3d03ee14441428d3721b24b1469c4729873613da03ec07d0986130425f86a50d5e4484111821b259e015419493110782063c0d9906700fe0e942c483af234208ec008804303ce0b1414882eb1d16164c7488dd70e5238ea745ceab25ca3a2a890d32d0d4a4c441e083b1010a4c8496991210b26351a9a5ce33053a389a9a4c16b018d4c5e98b826d04e2256a9a3c9c304da26aa9a2d34304da2c349a08b18a6872aec56393418252442a99fc91512d206b4980533b84de01c44e153358e461ea28e6c05f0ee745543b982608233478c1ad801701c647348aa82fd04c101f626084bf00fa07a408c8217259e4cd42c98e891c62013c280933b01d64b44677533b80fa07a408c8217266a4b3c2c98e891c62140402784c1097e419c8ce858b04760ebc71d8e91049a1e14821d04303994cd603e811900c60b9c17082cb1d56165c28c89d5165e04a48858b6099df07342d7c71f04e5046617382e1064612fc10e81c9267216bc2c98d471d120d9c73f93350b26165408c83c10b1245c42a793308b5f12fc10e933925a501f619184c1097e33bc03e8593010a03ac07c80fd1bae16bc3ec804325364b5c8d4c0830d66005c99988008fb313dc73f8e9f21663a941fe87d9235242f22d7c0fd1bae03e49678e89065e0c8c26184c109b61aac35986a505c61f7c98f8e311cc2140499d84f5236e3ab400b88010b5e4ccc11d8e3b049a1fc2999d33325d14cee27b86391d3d01f626084bf010a01f496b4cef864633bc2c98d4726764bdc629cc53073639fa99ec2bb03c9314e07b84c1097e1acc1b38e891d3e0ec499c835b0b164ba4218877318a54cee67785931a8e3a6c9905317928609bc55c4e9b80e24c5a677c4bf1d56352410792d30a320dac1d8835b15963a047508429087e13d474d8ac107f23aba03ec4c10d663aac96781011d160d94740804319de01f299cc3b1266f01841af533587364bda999c2fd22a947be3a291eea5a73aac9698d48a6632454997c26f138545c6586826f12b94486105807112851e068b887808ed70d2489084270f261daa996ce710b2639ba992d325157d45968b284b0a5db1afc976532b805e35023b7c3710c561dbc3f3532985fa026c8aa407d810601f400b8801264f0bf411e532586922b0a991c6c126014c8648a827113554c7e359828f051a0be408781a0a63b06a4980531b8692109a98cc30d05214c5e03a8942a18b43144b653158a3e2b2297bd2f72627066c0814fcb86d20dac7e55311836a0ca2987cfa706d6365a986c519261743744b6411993aa046418b93098236295a08cc11916d14c1e5a785d316994c1600f80c6a607124c34453019a4612c297fc1d1058d4bf60908a4ca5f71bac93952f984e224aa97bc4c1097e4b7c0818c6701b6162a97ac3ed25e718e422440a9815212c2056c5ff0c5502a63d785ff02c9000e0568003015141e683c9060a5e343ac25852ef836202f408152ed8bfe4bae2cc862b0fc61f52974c0db04c14b9e3d887d70b314b961b28e80a5c7096c2c552cda59a2b22970c5db0bae2da296fc18d032e040a96ec12b22154b6e02b835ea5b316248f152d78776162a96ac3b123c54b4e1b48e8aa5a30eec125858aa59f0ec483b52c5898212fc96252cd8a322b2a965c1b10205323615a8c8d0e394b263dc92c78fc2189a962c25b03c64b0e00b823aa583130c25f82b50e3a00641495205a18e481282bc1ad20ad03d60d580f48fdb14dc3f64a0388de280a927c1f9249d12b635c84ac879f080c1e751c988e64722887c6bd221d461e0d5918698df044c63752bf806e40ca95ec039067d48be190922ea3b311d48ec40c1892a0302896c49322594aee367832883af04d40eb483f8c2e20fa68ac0311a294a1e27a9286a4cb00fc93247fb83521fea85ec32d21791e160dd8784a34f09148d352b984d6220a95bc59315914ad68ef81ff041a351a959c08b0a4e089a89cc61722714ab624592aca55f17fc15852ad87a64aae0a98468a54f010c03f52a5853e0a8c6a552a180ea0b4c8e3521f8cb6487a948c05f06b949f60ca818f02e9487e0a983dd091e11a21f0c01902660f828f1c50306bd473635784a5026e10ec86ac05b0341075e0eb82c69a03082c10891e299fb06c406c81a0998f3b448168cc389fe0732651c299054a3dd2645c299054a3e5a637c19918d745ec1484c67894e03740d04c61837a0cdc2858652907f473409c8407087520f641e883f09b1317e3d1878a98bb269c0908a9a98af160426c4659819e15cc1d54077806e080407690330cb201da629c0970479314635286ab0d11309e362863c981306bc8f94169835205a25ffc6c123892a2e152829d185900266138193033200245ff8a1d1812305467a839702ea) (ReplayFast.packedGroup 6 0x3b448a895d12da495e35f854e89f7088c17384db09f64c32711c2a51c45456e0218bd2a07f378c1c687851c293fee81992bf007e382a77ad2570e1d3bbe00c807e9c273f841b28ffa9aaf4b3c6ab4db59e0a3bbc1b28ef49aaf387c9b28e0c9a6b40cc95f80311a6513ee2c4824b03d208740e4825b03a6478c27d8d351c6a355a69ac03720661c3c3c686e901da37146d683650f0a368c1c68db489f7387c69a83691c250006288807d22b640fc05081e909b6274c4b581ab00e2000458d80cd0446274c03881ab05960b84596812909f604fa6b2c6f301dd00064b580a10ada092c2c4827516821ccc39d8735019e1e3438d87cd0e2203bc81986ef00021dfc1d583a906961e140e690691aaf359412d8d56a07f40fc2c98595233a088c10e82cb05c20b9c0e49171261617fc2a7932f267d4cee2ff812900c94a0699d91712616153c48a503fa33a088c16582e105ce45c498585ff0d7e14646e2933b267d400e6e28fe906ce400a75dc1af096240fc0774d538a024a02288c07d26be354c288427b84f60732288d34303d6080c26084bf1d76144496b532985960b8c59689d302524a8488586fb0d1a4c7e3a082b28a2306d497b92cf01f21a9498891a90086018c5af851111924d34174451189861aac35986a50a213aee1dd934303d6080c0da92f701f21a9498884c1097e162c8d4800d001e010c26084bf0b164b3c99489c913a21b0c16584c30d561acc352856d226a1fa499e851185c614443ef931f05323aea99ec9d509ee171c31651358f661dc425484b108de05e489a5329a6524cf48f493458236294a99ec4bf0d561acc35287df0e3a0b8c27b812105322d2499e8f88a653018c35282cb0d561acc36181ad2216049c09584b103421ebc08387e30fbe0b8c27b85c70c5a2d54090932916994d0e0da92f71592018c35293110986130426d84bf26e2162c8a38ac70d864d14565934313554dde14c8f88a6872b1c16581b50d5e46c49a181270592319c9bac11320a94d1656386c305960b8c9a289aaa6e31a9498880eb049646a4139802b26db1cd438890328dd300dc3749238a6c700dc00186e98dd240ca6c2c2991b094b06057816b26e144ae14c8f949c6b3bd41b48f049aa74d7c03e936d0402080c8958d531c6a1a9498886ab017244b45a591a926c5354e9af8d531c6b130425f92d69aa744ac5af935f00fa4db40ff8b670d7a38d452a820103d6080c9ba8d529c6b06d426284c1097e15b418580af016e05ac59d93710c9e162c6338131207638d4596527fa4fe0a646c3512b8d4a44ac18b936d04da1aac89692c1148a2c4c08e9346a58344ac352935f017202cc186931100fa4db4100820301b6455496091a926cd4d8e1cd839f1b860ff46d0512b897e4d7c26092d700fa4d7c9b680bd040207ac10180a10d564d8c9ba839f0726354c9b98b6316ba1b0c895537581721a948d493109aa70c6c355839f0726354c9b98b5708f6370a9b9d12108d54d8e03e935f26da02f4352831b01724c4410081eb0406294c52c91a91aa71a940da9311097e1aac1cf839326e64d8c23591cf1aa54dce0ae91cf1b854dc60da86a52622036c9b191e886fb41941be536da6be4db403e536f823626aa9b6c0eb0982136c25f92d7049609cc39a871126d700ec819536987560d1c21d53678532360a9b2c3651c254d8e35586b30d4a1abc8eb90fea6c31fbc336535fa33a4c5a97cd2f914594c5e98b8ac912d609ac58d535d8d7a12ba9adc35f01c6098296cd2d300c24b629acd0670782162411d53578892111c201843ca6ab05542fa4e53853a394a987c20d03e638c24bcc97905ba0b4448c497992f20b3c4924b8b97160b7416889ec97172e2c1678a269f8301740f2471fa61e3f0213dc71f04f54d4e746829d1cad4d2604a9348a6a31fcc164515ba0ce01049a490670d66010407d915aa69f014c21e534d89ee112499ec83f088d4cb60d691c8a65320fc17451a981b60c8c94d91a8a5cb123434452d380c2078a962cd3703ee351a8ebc05d2679473674f85931d41414e2ff9053230d472e93f8d4a9b4f3704812836b1fc536762e991cb09611b662e991c4829736f46d38d9c820f065c9948260811f36bc6e383651b4901962e986b9019e12840d586270fd21f843808771031638dc3dc813f0752041c047864d0236047c032814b0db144860ae90d982a60c6a851c05f08620d8282ac2f9052109e60d685ff02521b048514119823209e482a50a389621ebc3b9c7450fc61dca82ac5890d660d8c851801723991dce957829d0c4d04662c4811884f31624359843123c6005c071877280fb01f413c86a5065206cc52a82858236274a13cc07d05960a14031827905c20b9c4e98e27965a2d940948e27238e2d7a71acb8316a5389e2ff86fb0e021d043f482b105022cec1868b6718a71ae42e9862691932d9436082cb13a606b482a8b5322720ba213cc07d050a02144648b651592130425f851f04f22c6c8a38e31049a38ec3ecd1b3047509e675580eb0646092c06d82790e661e3462991a9008601043ec8dd698a74b1494d8e3b00824acc6eb48c98d561a9435982e30fbe0c8c56480851192314a6a4ce9f03ee38ba629c9d3165a130c26084bf0b162c6c06e81cb263e389c1408b3b06161cf2464c9d30d561a9435982e30fbe0c8c06d91a9001e)) (q (ReplayFast.packedGroup 6 0x2c329c4c1390591058e352938903660ca41658001062e0c2c2bf857d0d5615b42ae938b25da40fc99086bd035a058c4af8e9b2216193c2588129025604843d6895d12ca258c3e782e3255a46a44b384732195058e0d6826b00de2c4406791f122ae1ec409083730de62c4c0b180eea7170c5c4d5894315722afc5668ac71d36033435e915702420dcc5608ebb02c70d0424a8162a71300042bf938725da046c89353879356046c5165361959a2af455d8ac71586193c35e8b82a64325a41358b18a5db245413589c2a3532b2c4b6826b1639449e495826b148940fe4b7826b163d19ce36085d30ce5000681f800113a541566458ca306d2472a000c00109e241549a986a5207e15042b689d5224e4c4416582e125da2712893d055207e0004278935313aa1afc48a826f138616249be89c50bfe2724250854113a2449c2b289d6a24f15b42e9867313260c2c9b089c68ce7120433987faa0ab00042b280010d4a4c84988903f09e21504261856d135627444eb93470a3a1b0c893859923521f6c00887b319161fec1ce9055207a264a990d03f26414e1608d812115314bf608d92fca70701bc8df537f96c20b5c595469f8d3e4aba5c0c6c1035a09e42588b81171a4dfc3d653618c9e38dc9b0537f8f9e4dfa9c0c1ad04f212c43d687cf0236291c185831716422cc49bfc5d30c9e19b250cc31f14314df6170937b83a2086a9bcc2e30c7d4dc60d681ab12a54d7e3608b06a6672a5c13c8a709917322c9b28eaca13b42740b4527f96c22d5436192dca39749fc8e5532d8cda1a4c3134119a5b2046281fc001207e15043558391073a15949b98b5f16b24cb45b352ed8a324bb281fd333207e4d7a9acc0db0d4a4c4435586b323521f7c0079154a667130425f92d7000213c435786a526b218f498882e3207e06d416586ab0d66036c893806323521f7c006800f00224ccc8f481a1024e04ec782843f14a6048c5a45359800240fc9ac85410ada2b2c5b0851d00f94d9614e82a51cc14d663529311059600042a0856d0aca1afc28c807d0b321f543f1862d261b174c5b1503f800213c481f930d26a6467498553538d4a1abc173863ea61b00042a0903f0ada146403e919d25d725a41378b18a07f1a9498891ed261a0b8497582cb00c640fa9a6cffb165d4c36352931105c20b2c00085410ada146403e92ed16554bde6a3829b1b054bae000822305ce4bac2a082cb05c208740e492f712da2d8459780711ff54bde2b68e7512ba2cac0d58510a5d70004893c1b507424bda62ec11b18b9420635e847d222117662ec83aa8f3704ac9869081027d01f60d6807c8f2f1afc975470382520d2430284270f2e1e6c3c18703224e05e409f5343835a1442986c12b26194cfe73f82011b414cf609492aea65f1b04968530d86924b9e2fe8426a5a306b43db52cf8d8612c2940c6c30951495e36184ae9947328c9a9524783060eaa0a5cfc7029539d628c92569c4f0dac1b48e749aaf02e4098459585320ab2288c51900f9131e2ff82d70c5501f636192e70961000626380010a221654031807d13a6355c16591ed05c2389a71ac6a5262136d608981a08edf414409f407d898e14446ab82e7098e00042ca8d570a220b84165806301d607a403e84db1c6a092c13987351b6a1c444e889d5138a40cc36185190bfe00fc3b74db59b6a40fe5978b611ff704a4782c6c3221536d635f85191b6a2cac2ff81290c561f843a08299056136d60d684b10f5e1f8c6da4d57898e1a9498880008b2b3c146ab84c70b2a14426abc4c7000238d46ab908a9feb11241e984469e0b131c11185109d9b0a946d24e35898212fc26392d70001388e28083569bc709343c24d5780fa14446ab80009b8b05740aa83e89b6b0a943164d57898212fc968821d03d2130425f92d7072612fc99c84db04b6355c2c98db5006240cc387878d1b8a3bcc1b3839b1dd937163c28ff306ce0e6c7e94db59ac636cc3c2878d0e1e40cc01f839b1b41355e1c984db1aae36b46e283650736368a6abc03120661c3c3c68d570f0a38d26abd00d06d23fd269ac6c100ef04fc8288626800301f4288800100ee1a944e985950652331e0d9873c8b2b274c16582e105ce2cb45b2827916bd13ee09c82c680ef07a426084db00ee419c27d85930b2a00dc95f870f0e2e1e343e086eb07820e942c483af24d608ec77d808b256609bc05345958b26419c0f484c30982136c1e083a50b120ebc11d8e151bc602442ca84f50086388403f801900aa086c170828f053637ca2cac525248e3fea27dc07720ce07a426084db09f6387c01b90330e1e1e343e092cf07820e942c483af047640342ca8f0500861e1403f824d00aa3b322cac08d246236d227dc07703d2130c27d80370eae1c3c38b871b0dd614642ca84f5008601fc024801900aa086c17082e7051e25b41378cc3198e0a6c75e45958a32130427b92cf26b20f046da8589261648e42f3826f162604844e144fb80ee355c27a8e2280ef07a426084db097e088c10e82e105ce072427d85950b2634d438787130f1a1f0439b903f2502162c0f3917126160e94024926b0b26165426d83af0a9e01dc6d952818496096c13992b301da358a81fc1c9097e34cc99c8e1106ce382c81f8589250140fe26084bf0b16092c12d903e89f708740e4822305ce0b8427d8dc51c3e) (q (ReplayFast.packedGroup 6 0xc349acc28b0b894b464b6827912b9114e24d86ab0ada27244e28915139a0c7c09785ff035e033c25891570f5e1eac1b987950f721b84212845302820f0c960c46d139d49fe96d835f03a608628cad2d1232a46fa462c82d10621362459c8cf11a61362458c8b111661362460c8c1118a136245ac8b5116e13628f7c5b90c7d423602080829193181409786ab0d5e1e543a293c082cb17f409581ad0962442c3d7820f02c91dae14e8e5c8e0704a40d691ee838b3edc1018e6c82333a241b38e7e820f161c35287f1036a046498882cb271e15fc2c4810705c6232438189d316822b245af81c5165a06b4094813f24fe442c37d843f0d1a1e4c98d8b528e0700042c486a50d5e423428e8703106227244e290c70bbe18f421f89cd069218140978e8904021daa381c58900ea49fc21f91c11e0a2cfc5a88703165542362c486a50d5e26ac5638abf27722aec0d685df259e18f43d7843f0f2a453456148c98afe232469cc9d302422d2a464c6a50fe24c4408382e3119234e484689cb258249fa846c07524fd34e63f886a52622041c17188c90a3a1aac35986391a72272c960908d262b351c1528dc6a5831fc42c380632116048c96089929a73110c464851d00ea34e40908b48a11b4d643ef92e905ee322a69cc5870d4a06d408c931105961abc7828127087a423464548c993562b1c55d86c302524efa083c5870d4a1fc40da8119271e4c442bf800105d24d949de8447020e2d7c5b281c50f2e2322083c0010fe24e3c2c386a5036a046498882e926ca4ef422382cb262a041c28e84470b1234e47fc93ab167d4ef6933833b07aa431a9b2c57f26ca4f145a553658b0e1a943f881b502324c44174844900020b2c9b293158afe2b244d58ac727722b2c28c86c3035a4c042fe8ac32272499c8cec3d5089120be06785d88fe315fc8ce47978a324c522d4c2011d3d07162bf89d30b0e018c845811b25822952083c001271e20c486385a90b12272441782cb01b6092c2b682e913aa041c28d89cd0bfa352474f879704b643f410081c51e023fe46de835301fa1fc470c538f837e06f4974527f8d561acc352938f0fbe35269de8d489a7334e4352931105961b0c0d6927f0962146c3d78e9f0fc60a9431441078d6604e489c905d03420cdc1ea8107037a431a9e4d2fd278f272c0918992a78b15fc09089d2a78740ec21d53bd84064ef29dfc6a526220b2c2c393bea78310942a283c304fe17129dfd10b00c64bf4960908aa3df47bc25853658d4a4c441749365277e04844ea4d39840234e29dfc6a52622146c74f81eb1d920ad49bb536585962d3428d93651d3e0ad49dec1eb1d914a062db85f0a1d31afc28d85d70c521fa43d990e902422742874d2cf250243a40d6847d13260c5c4eb536593962d245a681ad0d82146c25887af0fc618b69b286298c5a1a3431453bb8d0a17ba8f7d10b0f5e07d48f74811902a204426c53b99106221486350c5a18a2d9295ad2b50416477a9dbc0e903414ec62e986c127614ed6246846aa76717fc056828126021f840bb8741255d23362ff88cc95eb175c2e98af4a6434c84563531d8d824c729d8d3af0951449e8938a2ca75f1ebc3d687e30f9e189c34990caa75b258c1358ac0a07f40fc566509da13a12aa9d5c34916a14ea604c823aa74f046c52b93a584f2291a9d1cab704f229f29d0c46d273f065421e539d824228da9cdc12925414e665bc8b7f04f22db29cbc0d50bb304bc2ec53938c9e0bba8c9d193240d4cb62e9932c8bb30d2430285d8a25b111c8968448a72308ec04c8102a71f35141018dbca71b04a4963538b840607ac6aa538182564b1e35e910aa2bf4ce496d821c82c7101421e40a9835202a2000c163077e000289ec51f06e144b61e99266a0eb083c0fa82011c6120ae0d684ad0ba21a4c8874491892244f2325c64f0979058e000858d0afa058c415864b2715204e41f84f68c97258448a864b12da47ac0d9880f823624aa325c91512d206b406a880f1026136c35586a50ada186c16e88a504f21eac3d6895d0efe1f3c170917d07560ca40e3834b03661124495912d0c9625ba452c6c1096120ae0b180010afa1a942b688a513921284415830b062e06cc4e389d7065247ac16582e113aa27142ff86b90ba6233671b92c6905700042be88a5271603340b1858d13a2264c41589d526a6179c466482b932627242b686c122ae47c43d587ad0efe1f3c1d5834b119a20bc41584db0d561a94896864b13ad233609189ca8c9719cc24090cb0a4a192c83a48a5a716058c45288cd268a06cc8f58b6096471d049c648cd864200042be86a50ada4d14185831703660ca417088a985ba4e3a452d38b019a058c352939102c20c2c18b81b3065247ac16582e1114a2da459786bd050d229624d8071000215f426d856d0d8246fc9c091f11d762cc459088a511522c8c3d5811f0c9e38dc8ab874b119a17e42fd852522bd4e469c5800102c615f42ae939127254e5608d8a58a727046c52b93530bce4bf29c8c071019a15b4357861b05ba1b048df91b123e23aec09387ab25fa046c050877f0682292c523917d07560b841b98347038e4d5c1d1538f96c6234635c8b3f16722cac250864f050204a4468538d8e960ab412682eea717058c000857f138615fc3528b19023629140d9832923d60b2c1708b1d04f2) (ReplayFast.packedGroup 6 0xca40d9880f016e1a9419481a3031a06cc39e857b0afa15e416e818f0d820004355856d0d5e23449ca811b061a292c5249157114a09e41b987ab148e1d2c162827f02f2424c2368a5091a31b04355856d0cca1a3c525915727620dcc2379373239d0f7646683dd06160c5c16586c109360344355856d11a21a7c4eb89c705c2193c4e28b830bfe273450c92ad139d2346185831705961b0435588d1162e0b845934b178ba606b40688001262e15e42bd8b1712be20443278495217e11cc4b3815321292c5e06893170002114c73a90ed0ba606b445293b10f5e11cc3f18bff162e09ac562921f15852c5e58b921f16290f76466904b07b939d6451826b1109114e95c88a087bb1b0424d80b701a2000435586a513a624544e1882d1062264c34f857d035e033487682e11392114c1ea83dd0f561fec88889d708de39d21eec3210ada1abc3bf915307ba0d1c37081270879412e16580d10236449c17093a49ceb178459ac5610d11234616580d1207e0b8413c8b30919b4f2418b830b119a49fc4ea48cd8d4a4f240d9832905960c2c18b80b701a215b44668b5f163227449908b630afa0c8417088d0919b233448a89cb13ae271c0d7847d0c9e175c85f48cd8d820b2c46682e10e0620ac81f48bfa68a2742381d3ad16251a7e97689aa8d1f1ae434f40b79cea034434780b70d4a4c4445f82cb0d5615b4381831706162cd462b89d1138a27544eb89c709361b0c2ff864f14322e0c4e792ad13991c0e068868f016e1a9498888bf05962cd462b89d1138a270c4c989d50d8606a438189d7061a271c0a184b1055f0a043d787ab0e8a1d2c157824d05d939d6068868f016e1a9498888bf059615b473a831706162cd462b89d1138a272c4eb89d5138e126c361831f0bfe175c32792c89ceb02dc9e34b3581a202dc9a348bfa3da4d1a381c6c30d3f06a48c740c986be499a05bc0d10d3e1a3c8f680b707762cd205bc0d10d3e1a3c8f68e750d4a4c4416582e3261a04a43619063062e048445f830b035a47cc0da856d0962442c3d580630efe032421f80b6819339d4361930d23821c0c9b040b78ada1abc14180b70192066c9b440b78d66040c05b816b015e412a8f9c8a104da220a831c69f01a21a3c8f6811b20c52cd655f826d16212ca62f086888d3f1a3c068869f0996163426892d691970f641c084648d3f1a9434793110596232c06880010d5615b459a92d1062e0c2c2f6828d0d3e2c745b08b2f16d22cf436181ad0252193c1408b8316462d543d592ad23e62d6a34fc6a50d1e0c2c18b9311059603442b686bf0d3e1afc352868f06160c5c98882cb0d562c9e0d684b104f21ebc5988b290fc6174c9568bff164d2ca65988b211652174c3278473217d4b469689308a61b2c341368abaa5a3232c9689344a61714bc2b552d18d4a1a3c98882cb02364e9259ac6a50d1e4c4416588cb01a200042b692fd062e0c2c2f5828d166a49fe5b08b4d16d22cf464ac5db0c9e443a59ac6bf119a1a7e58c8b3916562d8c98683210502193c09485ff192a1a7a466c8cd02422d3a466c49b0ba620ac59288cd1669470e0de81c10585262e87586289197232c34780d10d4a06d462b811b20c60c2c068868f017a12544c58195033604d406080830205262e35586b30d4a1abc05e898b05220b2486981e3228e016497751c1962a09b4561518f890245c62e990e9a75e4442831ca2d04da2912465c68f01a21a9462b88cb1ceb2b1c1368b1899df14643144c5785c24c42465d311059622fc08d88cb163a09b456548cb905643a4464cacd062e28b245fcb1304da2b02347c0d10b1a4c5c99888bf0d1e47aa45fc0d126161a942c6931726624bac3f8917105c20ca4347c1b302361a3a3f8c2d704f11ede2c28c568d1f2914137892a820f112482e40d18002092c08381e901a21fc407582770e661c6c8f6857f16be15fc4e9857f16ca1b0446388cb218e06b43478b5326fa2cb416b88c90f5e2292347c1ad0afe2d9436085890b06161c12586af117e2cb43db91bf05ae17fc83193008d1b04ac06783490d1e0eac213877f0d1a463a461c1391186499a464c7e31192171c8e248c38b860b221eec6ab0ada05fc0a081450752273c1b983dd08d9176621f85d8917f074445f813925b60b240bc9266917f074410e45d987aa04de21c8435026e0d7a141c33b066e10d20bcc1c10676170c26c40d1820e07a42c185870b1200042b686af26fa05e44e88b3f1656230406891ed23d60b9c4b4818f0366033c93f8a53050617645a84283887a0f5408e8b4881a327445958129117e230c1258b6126fe146435f8e75015a1fa43f087010eaa1dc43a09187255e09cc399871b1aa60a0c1d5836f00da03420bcc1070afe16240bc91ed078105e635281070afe161c2c4817906b6111c67789c913aa273428c91c299df111c9be91c119de3f1e98883c099df1b0c16591591e0a4b440318fc70736422a0bcc57f0b0e0004361810726fa1a940f485830b12092c355856d0d5e4eac1659365139227544e285190bfe02b498087e90fc205e40bb81af0ee21d041d582b3069a0d2c67753ab86524a240c7927f087a10ec19d844907aa13629b2c1ad0d8612c43d787e326fa0b2c94e92d1271e4d940948f0500c6422c05e93a6a6cb22ac59784d90a320f8431485c70bae174c5928b3107aa))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc4904e7589120fac20c4b818652063c1634b298736052a503c6ab0d4a2ca2424c4470295211e35586af27411f1e0a1909c8f372a343cd8aa08b573eac3e38fb68a2b0efc00083130d4a315c5c08e970a5e03ac0f4856d0776162c27c91271cea2694513884913c6211c4f68a21140e0c842ff849b0d8206a406a9301096214543d787ab0fc61dfc3dc8627075216ac295870d0e6609f2893c6a505964c4273acb81077622a474b8001036a0c5418490b523823ffc92b4b8180020c4c73a8e970a82000435291272622315c18a830905962e0495c51c1851a0a2c45480dd1b69449e73a9126a32712048c94e758d4a4c4400082cb06263a5c2a08e7500c60004352856d2382315c18a830926861afc28c811b14ce29dc5408ab102520a04056927f8c9e2c8c3f051c198ae0c5408d87ea9b6b1acc0878db49d2f39d400086a52382315c18482492096007c1458e9700020c2418a831324fe26945138a2913fa288435c84aea4ff0004184831506264a8492b4f8f9d4a0a647c752579446269c515925713fd3a5e0da80010d4a0c241248e97024e4c44165831300c649fc89391b12573046c556527f80021a9418482492096007c14581b51d2e049c98882cb062a0c4c031927f25430eec4548d230bda3ffa93fcf05248f046c557522f8462027a74bc6b3209647bc74b521f82b24d528f9c2c5042e0b228f7c09b209545968b2836e9fff14646454d35835a34d273acfff0b4614bc73a51db82520ab28e0c0bf000146a62818362a32b0a74731514d8b720a3a893ca2721d3046c55950bb9f72164c7db5057a39a0a6482b509580ba22c2831d3771d3d415e7c485931f15412e29c823ea07f140c1ad5001831e4c4a691c4bf1a453ffe00080bf1ffd072e35781ca9fff0efc00082490a7239d61dd8e74839710f40e5833b0f6d3f9e14193c2942b28142138a1482f316e40bc48118892111c35781cb102210f420284f721d93a6e0df82489ceb162c282821c9a4713042c54cc78bd23142458c6ab0d661a944584c099fce40ac1b29000812b3ffc1b38fe48127025404981a081d3003400780e8962f044c17c828a91a7016c1af44278bfa0d249238426917714e411d48b98502151245ac09b034122c686981e6905b105420e85b70bd920468ed844682f305e420c47eb956e29ec9c68aae8f271224232477385ba1a3a383c5d30d8243a2381c475028a1faa34fc4890cc11a3681b913a8bb314e411c43dd80a604ea176c3a121150ace0d48143259e1d4c17641cb87ba10f20b4c1a922221ebc3d687450e0e0acc0be816882cb04a42ff8772826b22942fe8d2281a34be452a40b78d5e04e405b9267066e431c0de81c1059102de2c185870d5e0cec0bc90c7037a0b22000c165016e04d406880010395114e35781d720de04e48f181790879072e2bd857d0af21a942b686af23da47ac17393530346191422985df087e231440888c111621a340e5445385ce1a943578645251247ac0d9818f031a4d4c22185d908a622d22ecc6af0bba16dc18d843d21764b0c1af4453918a136408e885e826b04d41df80b685a70a044e341cb917622e4876413581a24c8405b845301a21a7c2bd857d02ca15b4357813511a604a460487030bb220b458b860525420b4c37d87410f260acc8a681cb1621302606888d302521a94604811d0596200c8934c099d364b1c08e903f062e449a09ac0d1016e114c2bd81650d4a1abc17191ef026902de0b28c0923da302405b89d301a22c6c0b286a515924c441718b2d039601d49948b5e981302dc4e980d102ca4c5c66391ea96b7140c99c4b35869212c48a09152964f006c1af4b1795724e5c55f48d3961a2aec135895c919b1aac35288cc91a306f410c48cd88de2cd2454c4cb09a2162a229c0010af215ec40880d11cea114a416c965158609ac58a480fa3c610f2229c57b0af20344000881108a643b2345c33b066e499c45d4135858a0b0c09a81e2855f1aac352868a82cb059405b89d3077e0aba0b2c165055e02dc1df8b6482cb0abc0b280b7077e2d7a0b2c2af02ca02dc3529311077e2cb416582788d17158498141658d4a0abc98882cb18ae0efc0b243dda33a10ea0b2c1ad114a1eac3bf86c1016e03442b68b1b159205945a983dd24ce0d1c8a983b116810f7608d8a55062e2d9c41593b1169611cc1e98b58855f02dc06880010d4a1abc46682af23522c745b288cf11a625b44ea8b61019a15e42be857b21da06bc4078329031e06cc52b868b165e275416783dc8d172d0c19081d7058a09fc0bc8289167a050c0648b550256415c917868b0ea20bc2407cb6113aa034458e86ab0ada0b2c1708b2f02520f7418b830b16d22cf435e864f05022e0c5918b550f564ab46048b5a87bb27549d38b60855f034415789d126420f74352832903664d121eec0d116320c8405b8b5f0afa27442b682e1117e0c5c18588a8855f0f74157473d8d824652157c6a50652063c0c681a30d8202dc00086ab0ada1abc39e89d3122a20b441885790afa15ec87689c922ae12c415783730f560b443a589c5058a09fc0bc828908da271c84989ce855f02dc4e9857d139203444e180cd0af615e435283290366264c0c7818d03461b0424d80010d5615b43579157096223441b987ab13ae0c344e38143055e271416284bd02f21944960473d8d4a) (ReplayFast.packedGroup 6 0xdcc16582d10f9e0ca44cb8309031a063c4cc82c50c9e1fcc337846d13410d362e980cf0d7a15b48f887af0f561f8c3bf8bff18a60eac4cf85ff068e265c17092670abe41ba096c6bd0d4a1aac2b686af0ff61eac3bf85d3095e47fc09680cf07520dcc34782cb05a20ca4184818d031e27e44f482c50fe611b2096c30913e5029635e800125da269a051c2570d4a00040c2857d0d5615b435789a91456279c50586c1064203348f8915701461eac1b982cb05a21d2c19480a513e1028e360884f10a21a94355856d0d5e47c48ab87ab06e61d2c05189f105c20ca4052c309031a063c50082c504fe1fcc849846d143d028e36091f10f561dfc1d587af0fc6455c24d85ff015a1ee431384fd0a56172c2ea8709069a0da475d80a501461b74822812d0e05095e00085151222249449386c1095e0c2448d40a98c96114c3cd86c1035a1a9400081850afa02a4355856d0d5e22943d787ab0f5a1f8c396877f0f9e1dcc16e85d304f2471412b80cf22ae0eac1b983470e9e0b841948309031a063c38382c508de11cc3f9846b24ce2a7a3a7c1ad114a1eac3bf86c10f5e1f8c16e85d3238a29cc383882b08e629c43a78a7484af174c8e2856d0d5e297c5378a89019a0b8427d81c904ae4454996479b88a61b0432581ad0d4a00040c2857d0d5615b435788a502361eac548874b22ae0b741b993a305c20ca4184818d031e2a1c162827f0fe6424c2368aaa8abf0c243f944538c9606b43528001030a15f4355856d0d5e1e6c35e811b14d62a3c258915708a61eac1b982cb059e1d2c1948a7b061206340c78a85058a09fc3f9909308da2aa2229c57d0002046c54786bd035a15b425887ab0efe454c1a3887f0afa2a3c43d81ad0af615e42b6807122b22cd43f5812715460b84229855f22711e6e08d8ab68e9f0f4c3a7464b800206142be851525a21e6c3b9892d126603542e982dd035a15b435788a504f21ebc3d5892f0fc61dfc170862907560da4184864a8f37046c4a0476f8fe6499a3a7c56d07560ea41a38373108d1bc602781ce8abf157c40841a382561dbc8e2418580020c4c28a80010d561a94357818505c20ca41848315034606340c782c50fe61bc43a7909d1d2e1b0496189a513fa12bc514474f82361d3c3cd826f156a2a0c55685d30c9e42fc237847308d22a9a3cdca6714da0b74383846f08e611a4532474fa2ee2aca3a1c6c316de12bc5bf46f18de24274488891b124e3a5c2e9864f090242fa378c11b127e250449d82dd0e0e11bc23984691271061628a80010ada0c2418a86f10e9e1d0c4ec831f0bfe0b443cd89a513fa28a4140864f0d7206123cdc6bf25863a5a3a1c7430f3629e45c6877317111e6e1378a5b16da1dcc5b547438ada0c7c16b85ff0f36046c55a8a830d720a04327933d0e861d143a687bb03020bc23cdc2d704de046c13c8a668e9f43a484e46f18ada25e4378879b12462464488891b124e1afc18f85ff0502193c0c2d1f90e9e1d343a287bf030a4aba3cdc6f112f21e6c497897b12ed1e6e09486f10bfe25e408d892d128224c4629828124fd1bc6964909c8153000406280a88ddf033c0668b7081531e6c594857d0152028428a80010d5e24844f08a051346069c06684a10de20b841118309062a018c4fd8a250286193c07784bd0ddd1bc605485150f3624844f080cd1346069c421884514462ca42be857b014200042b686af016a030c2b1887100c6495c96d80ef00a6204437886ef1fce1e543bf8a1490e31e6c00080a91652158c1cd8843108a2ca42be857b043a457c84a881102951e6e0008b290afa02a405085150ada02d4061856307360c5408d893b15622abc5338a8d10ea21c40d582dd0d72174c06680710f3603bc81d86f10dde1f8c0b2877f0c5229dc8a9836505c20d1c4088fa08a9f04a42a780ad03921fa48c5821c965300040628b2896e709bc5b94b298a2a02a474b8b2901524ae41379126965314540548e9713bb046c49d40a98a2a4be417082cb1aca06bc00080a90afa4b5c36080a109621ec437989dd00c608740de88b1206a4254030856310222ca26b2c51526124be24eec1af01de359406780cd13b902a628a80a925f1359636084b123621ec40c18d648c97126c45291b10f56046c0c1817d1262192c4a040a980024c2416582e1261a4b5c28a81af06261b040549313134a463c18a8a28a6270c4c1378593132a19cc18a89e6a61b000418992d7035e1b0413c930d04de29e48c7831517194c3613c81af0d82296c8c7831527314c26000851525ae4c24189891103520b2c360918f062a249a4bdc1ad0d82463c13c897aa6130b84165831304f2046c49753038f9e19aa96bc00125ae4c0c18a8a2aa6070004980c313134e1af4976c4af061227fa96bc001018a145497692d705964be6111821b17a701045e952ed862a000296bd2d70a2a1abc97682e103ae495c11152ed823601c43f552d780020314968c5152593046c49f52c384de26544ed84af13cd43a6874826f023629aa09ac6c102694b062e98628a543045c1f446678f72199c312518b8e02462a711c04f1c45495e020807e930b174c2eb8984a38306bc99151278236299a4f6c6c100e245640c18eba81531b0405481af09621ebc3f180ad13b327b413789d881531b0448880a91231427651389e504de249274bc9e11442)) (q (ReplayFast.packedGroup 6 0x4d3e69980e7205d47f624091fca68b063c19453438c1610d299ec5e70bbe13623c9c5870d69056e0ad8792a67706cc0ba5339882211221c4d31309b20e242355331998a483c5fb479382ae00a21c2c3850f25414e16b9052a653195c236515182ba4542990c48d08c94c4e32d865f09b14c3624e849f09362ef2984c4a1093e126c1c08b9ea5db010c8ba52af9962493c3be8719255e30c2973d24f25c7059c3bc92d98f4a121a96bc2a518914b4e0229040a5a310a4666437f89421274048852d06fd320e3ab8c828f43498c3d0927ea58b1b2c961c60b0c794abe3ab8c78a49f128424e924ea4ff127424d927ea543127424f85ad0795317e24e849f0b5a0fc49508c5f07954a8624e849b0cd20fc4242527f8cd21212931c4a1093a14941bb51efa3de308a927c08d06f148c60b383cd18be121a8ffc167090d0f3624e849f02160f328fcc3790f431f043d051ef8eae3212395c4ef24c506ee0dd872aa36317742f187b6a29f183435a45558aaa453a817c06123f13bb6305863e9dcf40bc0f34e27854a46c26aecee71dda0da46ae4e0f9c0e383c1b28e18823347bc7138118a3f3142c1af51ef9a8e35041b28d42953f352454f519785fe465a8d8c29d1ca9037e2bf904f01be098a8ccd17b051923ee47d88fd0bae243a47dc5db0ba623ea2ddc5bf0b761ad206fc0df047909d69b68274a06f1ae4327916b206e19ba8c7c5b50b661ad28c5c2170109232e32d88ca8cd7193423b866aa1331af423e85db0c9e42642544ca5994a06828c2c6090c0e13628bbc60b087e18f28afd27320b249aa8a9c12b25cd45263669310a247448c84b514183564662893c0751e09447e36191f0a22b1b1434450e9853a3732872c60b08752ffe6b88f4f06d63ca25bfcb7f17fe081c0fd8e24a1970d6c81f90958a0e1ad257acaf52129427647682670b1240fa84acaf30bb62c2a848c1eb03fe3b0a134c1bd04d141d619c833507452f8e20e8be308291c2635f8708a08b15ac1d147d58ae61afc28c859f0faa1f6c3ca84269fb33f941f98fd8884f1dc42134a9195223faa427c84f1e512c9e2678b26a037132c4694a8f951e3cac2008f56a00b0ff47934ffd897e13242b54b7f9e3a2dfc71f4d739e560dac6b94af195e614645784fb39e560fdc7a34f9f8a6215aa3a6c6bf0e993ce609c913920ba34cc9a84f378d561a842d3425384a645f43b8872e9e2f00240824eb7840234da74bc52520e1384681283691ff936e60b38dee96e30cdc5b84aad97822f3423d8aac9b3b2c1423d8a3c9b373d5479b83651e5535b628e859a9acb00bc9274a738a7229ca4bbc4ef12ed355e16b933c9187185c461460f8aee454a1f0c60f07c134de27492be8923195c24844fb8c2e13ea699c50b25a5113e24e844e9a5f3c7478a83651e2d349e02b934e8ea71d4c9674bff9d6e07b47264b8d8a0a4b625c4c43d088d2dfe0f88eb296e3140c26c4b6d802200640414b6b81360c0c089815e9653004c00d80829547015c8f14a9f9c923d3c0f88eb490e70d9472147a380aa21ca3adc7a30eb52a461fb901a951f0ffc1fe8f309513036c08147858a0a0782395c52d0e561e124ecc6c3223e1672408c9d9102129ce28292e294df36f46a881f11a89297e55d8ac7135646fc5654a1f8a060ec42c54a159e3a3c541b58d68827f01d409f4a0b9a5e0d9469949fd86d60d9c80249f98a3e14745db49f3812248c24eecd2703e234ca4ecd07527164b124d1c4eb1d59266e1028d4c92f7138c816487192f621c46a38d3703f634fa438c871040e07b46aa487190e236524bdc97b042207e41028e3092f725ec71481fd1cdd25ee10481ef1d8525de27384e11d5521ee27184e909de3fa2439c50503c521c60f88d4e8ffb1ff427684ef1e6121be437840107ee3eca437cfa907f23e7a428c85108020fdc6dc48519b4a0fe46cd484f88023d4a408c84f1aea204469d484f909e4244712484f841207bc75b48479aea081c69d4843a1ca0fe42008f26902308240f88d4c8e1714b4385480f9e6a35c41b48f4e8fd71fac6ba8d6d06ca35aa3f5cf3906d20dac79147c79ae239241048f4e8f7f170c950479b8a4e022c8c280a68eab3c5478b83671ad11d4e361911c8ea306a43e3474fa28245f20b1c44902c6111a3a6d2cf0a324472384c5190b3d1c0e3578503026e40fa377cf351e9e0d94794464b9bda3d3c7248ed709c61ba22eacdef0c4637c2036c06d027d17461b38e108b9702cc6ab455f88920f5c22345158eaa1d42257c7fb0ea645aa229c4f108a10eae3608d9c869b1b049788bfe84af1acc29c823f23de02640d04185a55e05f4178412d8ba211f485f406580020c4c000831500c902963a5914905e5028e03f821c80cb06142be85150002028c0328a231242268c50289e10dde069c2508321061228944d186ab0d4a15b435789fb0286193c05289eb05c20ca425e818d031e1fbc16290cb0fe611bc23489a0814b193c35c85ff05021efc3a691f880cb061405180a50afa02a492386a5000215b4357811b151a299c439886f064204b453b82e103ae0ca4184818f058a1fcc032880f1541019616e85fd02560192096c2dd0afa2a3443788730ada4cea054c11b15610296051851513b9028e0c280010152095c05180a50d7a1a942be86ab0ada1abc096899b0ba647c48ab834d0f5a) (q (ReplayFast.packedGroup 6 0x424618a830906260a449c493c327992f2e184914a974710a420d4b7980022e8c5bc850721212e8e575870517460004031834726a22b2456589ab035a45925d1c70500022bac031834717464d445e5934704da1b0c0d6878316392f2e1a38b6513a61b040d6878297471c146998e3b00022de428393cb244d2de65048ba316f212fc8484ba3899242425bccb79077e15aa5bcc6c925f52bae3828063068e2bac5bc83bb16322d849f48b3e96f32b1c575cb790e0a34cc5d183bb16062db4504805700c60d1c94991e315d62f2c580922f8d9e48bc9884bcb8a321e025d1cd330e0a2de402b8b6d1412018c1a38e3b04da0eec94991e3245e2f2c5d193e98a3e1e063c0860ea45f1b3c184922e96f3015c3828d3315a60eec5bb851f062a0d7c26584bf16f22ddc2f685d31d5a07ac767522f85d231ac9c4415982b248ba8b2c6c30a3245929e1d3c314822ba49f3d35d16154f0e361851922ca06a481eca33148606145184c739672061459547838a3e4592382ce27077e03f4080805725aa2824031834718e6452416586cd21361ad481e864907764f0c56389bb15a62b74575830906260c8409484a10c1e03545728a3d0f06050c0d28704a7874f0c18a8313049215049f393c5023627029f3c991146204a47828a3ea78b12040d4887ca7872b244d58ffb9ff62aea987c6c50c7e19142f28442a1230eec96d503da366389c02b92d51412377c35a4e278a0e182c9134ddf8a7a0bfc11f4c739a66015c71d8e271bbe31cc7164e3ba1224c3c9e14c7381fa03e4080805725aa28241d6836325260d7c264808323660e2c1c8838f1c7609248a582fd18e6198271dc6cd0d6a423c32b8463207a0c6a713c02b0105377e6998de31bbe38aa6f1c057236d377e07e8dc9011a03ac05386ed0ec2377c6f181eb09de0cfc71384011d9d378e07e8dc91bbe378c95e89a31c4f18e454f4de3953e18e42008eac9bbf07dc10184e1067e2a7c31c84011c65145e95e851709de38ec6f18e309b9337240f593c49b93377c1018dc8997f389c65f53e592a609bc56945318a5e14c435a53b782520b5c8e3409381264eda9f1c9ad04de244a9f0c4f127bf16dc2f953dd8ace156426c53dba18e136429a8264a7b34e1409189a48b8b1a842e246798cea19e420e46418c1a19029ebc6c50c8948fe260923ea7ab465c19286b4a7a704cc9df49778d5e1a94322487b90f625dc74084dd1cfd4f462ee85e309b133e63668cf8a79f40e413353cd96122b9c583818515bd2b5656a826f12ad4f2e30b82e8a04f100481343638a0e182c1b14cc3849a149c6618005044d46ae85e803923554f1e249841ca77f182c21c4ec78a6a4efa715cec71c5607dc73f4ec7840607ac7624e2d9c5a080c0f58ec69c5b3a440fb8e2ca75713449d553c583ee375a9e1d0911c5207dc7374e759cea1072848c20321214f062bf8064a77f32bc11c809904cd4ef60b38dd6a77308340ff8e9e88ab036c1334145828a11528dcd2cf0f5e1db48dc53b3a67a45da891c51d0d86448a452c1af11494ec600085a6a75f4ebc4a1807512294ebe039807113554e2630b9388a75b0a647894cbf997e3a0a68dc5191a354eae11790c88e4b1c9439a8276a15b0eb4817479f83a2099a3b7c76f20dd11560d48475215a1e7c22a53a7898213442f9514b801e01048a5501fa03a164c80f50b9a17217b29d2c41327754e8e1fd92bca7430a5465253999e2e463a8bfc4a522fd284e3638a128d3f0f4c34f5395a2f60a4a980ca23272a28ac98089d4a72b0c544ea42ef844a0bba9c5c6c70b4d055e0ab83db08cd4dfe17c8292a3cf13bc95e4d1b8d864eca509c57f23cd27d632791fc933b346c4ce89cb062a27d45095377a05e44e29b6c29d1ca14da62b18248a63f1ecc96752fb8cf61ad2925c1a90e0d283e6bc8f5b06d63cc24fac30913ea4d7450750fd81b64ba413281a10b0e3f02759c4bf099617ca68dc313139522d611b8099116934160f681ef1ad1266e4cd8eb299f30b8c306864499d709bc2ba8cd78d86447488f445b88b60f8a3d1c6af0f460b1a65fce2705323db2654c4ef09c63e9263fc4e709c213ac81649a389c2268a639c433034109a60df826898e344e469984fa98c7183416246d5a1da169a0e6c6d50399310e07680a6983313a49258d3697e34bec38b46dd860a31ba368c577272d12ce0bb931e8933106c22141099886042424c839b197d126624c8c9117e112660828365195104269b484b3197e04241c68cea821312645f884b3197e04242768d1b241e3412084cc19011a12645f88037036e40cc08482a51a35042638b8a0919ae0cbc08486dd009e3c5a259cc19006e13bc81987170ebe0cfc1f684011a364a5c1fb8cf88933306463f849919ae0da40824499840231cc01b84a5094e43f463186d119d61264638824d09651b46046833101da31cc01b81b7014e1b9c08486d098e71294253804b009a31ca648c36b02090426085810919214da6082820318fd324664890a519f1410e35986a70732169a613c5e5184d16b648c828112350f4608583f90b5a0f427c2c40107ee3e12259c08b26d212d42599043044d4da68198ef50e1e12e43c682269deb3bd4819536588c2117420a5361937a046c51f418585a20a042ff864f030a1f8462953558a82169a9a8c6cf0b4d06163a0874b0309) (ReplayFast.packedGroup 6 0x401c277803f110203ac07e8e17011a029c376876127d60cfa440d3ed107121de00e8015010521ae82f846490cb12d49268e9d09ce0e747504839866e0cd40a5482388321a1420a46f189de40ca280c5010de11c1e87b8fe307ee404a359ce3b16fd108e19c833b2651031e35980c70e0e005421181b5003a133441191eb2136079497482410106422a411c87708460c24411882710a620e432785d323fa2112411c01508460c2400e88232116020c9be811b10ca22040c28862904702fc211c1b5104647ac9be886b10464df406d842304ce085c903486b804e135426285ed051e06d495d886b1ffe21de43f811b109921ae48689051216212c3b988769047007406d842304ce13340f28bcb066e0cec9338335002a4a6c4244423803a0054411908b010606d4211831b05ee131426a8335066e47ac433c5ed104b32fc65183651915208e211825b104603f410e4823803a423440fc811103b215c08d88288847005406d801d04c220740008083084520763529311066a0cdc40e46b38e0e031c990830d0046134c18a823d22621acc06d91550d924c440da8027066a133419b815f0342475c40ec21700021faa40dcfd11fe20d948054771888649bc21e4707818e06c406d84d5098a008c269833506760c5c38393e5062647a440d90e3061647ac11e85ed0ee1206e189870727ca0c5c26a84c50046134c19a833b179617b4185823d0ee344c4000841b11f61dc2383c3130e0e036c01184d323d2206c898830b0479206e0d886af0d4a1acc3559311057605b487f470781b6008c26984cd062647a4185823d22621a94988926d02e6422a063c0c70e0e4fc23dec1ab00de1ef240cc1b323d51f6e420915110711c1e367839d22050e9e19b833b025204ac470926711fd037e0d68706818f031c06f83131029037e06f83a7100e0cdc19d9267066a202408e881d088e10521d3c8170fb6037c41185ff10421b049f7881b09421354013833706720c5c8228809103e11d498c830d10320a0450c8f71074e3de23edc82501be208c26a8027098a0ce419d87db22a20c2c9fa828f0bda174c75482991f251f6e40b81851031037e9f887db01be0b9c40690df0fa3438c40840dfa7e220842bf802309a64aec0c881b32232202490487d10a82090c9e280df04791f6e367857f09aa009c26982e30c1a426c0c6818f0322064c78d8c6322321ad498c82f70cc51f4619c833b0c92119440f86510c9a206406fc30d1049031e063831701be06cc8f587d1066a0cec26a84c510cd037e3ed93e509aa007401184d3099a4fc42bf86cf06260c2c11e866301be09940f282bd220d0a0e21f82828fb71f4426a84c5066a0cec3ed88678bda106a3edc1b323c11f463e8831327ca06cc26a801d0046134c266831727e215fc367830b065208f433180df23ae09940f28197033e49ea3e8c31303660c5c8f588fb09aa131418b81b323d617ac9f28335067622dc80b88d708ee22f23b8c33506720cec5478f431eae3d2c22688f68317224c23a8896818f062c0118015018e4fbc1e086cf245d1a3636791028b3b218c933886a83171a3483a818b10be4fbc43388570a82158c43b82710ae621d40d78b8483174fdc83a868d034e062c44e854106720cec44b91c9278a224c324846483174fdc83a868d09aa007426284d3099a00540c58563010220440f28423256a235c460868b10624ebc165938088470cd419b87ea8317069c9fb90750a824fbc26284d30ad60c24121842311d609c4478818a88470ce419d8f1b08ca065c35582648317069c19b833b11e6242447484a1019e15cc35d831d028616743ed87d10ee2062c71b8659024e17dc21193e891e3240c47a91c911e1240e2b989d9090211d448153f7a0ea15849f8527b857a43fa822c339067649ea346c33506720e8c346937d003a0054822856100fe481e26a8027098a0cdc147822305ce17b482a504590ee046c42548eb91d624349ae89048d1b0cd419c868d074641142b488810236214a822c831120f046c42f468d8b1a1314269833506721994822833506720cec1d18541120e1a3478d8465032e1aac12182648d1b0c2435d937d27ee069c9fc890111d223843469206a7f344443d687cf240e472447353f790ea21b40d791c8920f0c2448353f5a7ea11ec2408900a7eb21d4239886c920f4df4483887510ca218c239818510da21fc78d818d23d5241e23d8481120223a44708f1b030a06348f5890690d321a4241848111f121a6434847d10e90a0e3058282a7e71b2c88153f1a7de0f02990c3390676195c99053ef8b120cdc19c80e7076d4fb600e801500fd40561fb90149fef3fdc7ee836520394fae19a833b20220fdc7ee53e9887a23fa9f2c1531e354f361b48fc8a09b039c82653cb85c61834162818f21354f0e25f84cb0da94d3e9a78264a5f70ee4817522f8ac6440a8a5c493083542463c391e304cd38b635a845f07d138ae27893da9b930eec8174bcb836a426a28bc517205e0eec04245178a2e015c3c391e304ce036c04245178a2e02121f4c5bb07d12de68908aeb860242ba382d3e5160103a61d980e88a2f0eec5bc8aeb00ae020c021802b16da423438280eb1a662824031834725260d7c8f184c9099648bc5e590911b9238ac1c88e2d011a029c37386ed0f1a1d848a582430a2d452e1f68449153d)))) (q (q (ReplayFast.packedGroup 6 0x3932097c6af0d4a18f2063c6090a1902060218080817711e4241847f1789009e09c861726ae44e2011c13d1ae1007600a85df0bce481200ac4d5098a134c26680151182007442287db004e008c08d8874804f0e9c0a0858d05aa20841e088eb00e206ac8a093ef0dfe2374379826f01e5008e47c88f51202008c422828311fe20140a0832b066a0cdc19c833b036202ec5448027112e43e428e8075023227746d98dab1b4236dc0e191e7011a0d441e49124804f47ac011401d8242211200ac1410b1a031c1e093ef0316009c87c8015003a0204189881e804f05049f786c305aa008c00e8335002a0cdc19c833b05ce009c8f5818f032206cc1db807f0d5e1d5421e827904de236c47488d9025e456213cc807023620220c5c1410d860b540118335066e228c40a8575019a09bc675911f035e44243d888850de60b9c079882706d23e6a063c023018e47b487c82790316221213cc02323da0c4c0c5881c828305043ff8023003a133400a80c703ce0b9c8f6807f0441050600e801501061ffc3e881408317007400a8083102105062ce801d0ffe13340f288991112050440682d5105204a48a081ab0dfa1ebc44b82d5258e12ac44e846f062e41140c58856828343d44438015003a020c41c882902520ef444680d50aee128418f82d50046225c8e381ad272e4b1c37d86fd1122227437087af087e0c5c0a084ab111e108c13c459d8b3a0efc41d47ff80460b8c3ff483b909601d444c459d8b3a20ec414459d80ea167241dc073100d20de1209196906b3e6c7d283691b1120c66c583651b29209e16a8337102f0d9c1b58fae804f0c2401347ff80461b3406387ff21f24d141a947ff84461f6e011801d002a21dc8f6807e89af0edc1e042d58596008c366931105aa007419a8015066e135a16ac2d50596008c26a801d098a134c2668015018e1b34988880700fe20d41358829118a0c24110802720691a2e365863e8b9f34144cd459d80e2203216ac2d50b3917261b58ef285ab0b54013c02309aa009c14893ca8b3b0b3c2ce83131155167608d886289af01fc3f543538c1a0b1a16ac30b0612241a13cc27908e211fc436427990ea11e4480424f8b9e172483c41cb8d7e146482940238046112443241499b3e36a41b28dc281e30d4c1e487fe804703c401184d5098a134c2668315116503c62ce80230d16072c0788149077e1ca43d787e3066e0cec93386c1066a093c16b85ff0c4e171c8a5424f80e2205a0a4c0230b3a0cdc19d868b24ce072c07891bf077e0ee440b86c1066a0ce446f84930ac20e8c06780a11d7503c62ce833706761a2c93381cb077e201c0a48837049e03c4414424f8a3e0b548e040f18b3a0cdc19d868b24ce072c1df801d002a01fc41887b10de6201c0d784cd01e24fbc0f3821c81e3201c01186c7066a0ce441d84930ac2033c1d180a104f203c20e5c33706761a2c933859d0d82008c19a824f104e0f040e584d710621ebc3f187db0b8e106a418c729114a201a26bc6c905960ca20e5c4d7098a0cdc19c818f0322072c1db4827849e0cdc19d868b24ce008c26a801d066a133419c833b018e079c364931105d2087420d80fd216a0e8a3edc6270c5217fc471468b80460cd419d844710451676011884502360c5c43a4279a782169a128c6c92621093e24980238046243c4328853088e0b7419b833b24ce239413c890882e70a6c76e4023804605cc127884d108a052462987e90f661ae4347882711ea210423984a8849f008c0b984d5098a17b419a833b0236093c12881ad0b3a125420d459d8d720cd419d859d0836314c237928a84a3046c43a83130045093e189887e82e705cc4268313023621fa0b9c5d305ba2114189882723fa193c32687da8293135426284d3099a0cdc19d85fd0bfe20f493388368047135426284d3099a008c41888b310be1dcc4604023829213140d988f509aa17b40b984d3018e131426a84cd06521adc367856b004620c445988bd035a11cc16e91708293131426980c711ea13542f684cd05960c2c47388b3114622f445786b90ba612740c2814911560b8434590f90bfa47143f0874b1c6e0bcc12782511d7105ce19a833b02e6106a3cfc0db0f3d23ee2bb8b3491ef09c488448f589164f92475c0cf019a23aa3edc33906761f6a471c51911c5167619b833b0bfa17fc2ce48f3a6061eb2473c64f0c9a239a011c4d5098a134c26688c10046134c478c249061208fa475c8f327de2372474c26f018e20d246dc26f018e236a470c1990d69235e46b8e7a83db07b40ff81f31c5d07b672481ed1d690b0e30682c290cb20e400a801d010607a403f80eb10ca0cd419b833911ae13bc01f90330e2e1bac474836511c24022474c865066e235c01f80eb10720cd419c8fef11c303f49398e0e91af3a141b28e9e90cb0cd473d8299066a39ec7b2886511030a947f14865866a39ec41c84d5004e00742628015051e2194228829f1f420b9404148658d0a20e400e801510ca01fa434c4ef255121964408839066a0ce419d80eb10d239ec7478e9521b603f46ea8039011a029c37386ed0f821d8443292bc90d3220419a83390676235c7e78fd5089a238420a88f7208a4f9443488fc91c30cec19a83f31fa9235e41c8015003a020c0f488b789de00fc5ed903291270ff419f488190720cd419c8e9d1fba) (ReplayFast.packedGroup 6 0x240848685001649740c9841309ea17cc2dc8c8e8557002c004810924ba0aac004810919761136209920c8557041400580090212497419e88d8833f13c4451419985ee0c6a0c9c29903260664617419d97da0dac65d419984fe002408488ab24ba22b20c9c2cb00171a9c0c9832880131ab40cf844d059e002c0048411089a041478b81fb033e04f41f688f511b61d6438d8501053e30dc5048bd8801311340828f1703f6067c004800b07da129425388cb033232ec47288db05561d6438d85012526334a0ccc0090d62067478b81c9058e287400486a70d6219140cf844d08de064c0cc84a307360e340ba8c151166059c55482d714e91136004844d193604141b58bdf06ca239a226c00900161a9c25286b111d2238a0cfc0090016067c0ce8193033223e4475844d08223292226c00911d6002c1f6844d020a23e478b81f109c600ec9298c9a91f3113400488eb054a32aa475c29f089923a620892a2889b23a4226800917b230bc61988eb0546313a475d20f187d23a6082844d17b228241b28c3691cf282464f48e5801611bc20a90a5191d1136004800b0d4e1ac422688e511ce492431f48e7889a23948528193033a00240cf84a50332111c9d08c8e91cb002c4728c91196e104467a444d80c60024082800b0d4e1ac41e188e51e2e07f4473844d11d223ac322836b0822326c47ac29f186523ae08284a5088e4ac41b48cd291d3002c6488cb3082222ca473c0091e2e0724251822113712396004800b08de1a9c25286b10c7e111c20b43e58f821e241f248e3801206640cf819d03263292465c19f033a064c0cc88ca801300244728c3e80130414356800b001207c44718411143a33d41cc839b071a343460a8ce70a4a34dc832924c91cb31ec35648e38d5a12944718639088d238e005846f082a429445648df88e628ea451c5350d06090c2b546ad801611bc45186ad054a0a7420d90a518591ab61cd86ad054a30aa356d043020a11bc0c9819911be059c0ba82a5073211bc35686a70d12312c2c986691569237e23786ad033e1a9c2528193094e0e641e086891842040c2c9866914122efc5d483491819228e08288a3094e321c627820311be332c821839b184a059c94e936291bf080c00583ed2551237628c851d1481236e27088c5807a0cfa069c0bf2111002e069800b020a231446cd15d1412334a465cca5027a2fb2462c0d3071a0e6c462929719ea339c5018c14918b1a9c356846f118a236434448c5918a236c46589f691b7128c05d88db08e211dc55848db894602ec555847d1549236646c83ff07fa0e6466548d9918a232c4fb8569149a231446589f70ad2128c46c8475168d236646288cb13ee15a45a448cb918a128c465928f152d232e251848108f62eb2462c8c511b211dc465846f032606640ba80c5062e2d8a46cc8cb094623561898b5691972314251847d08e20c5c1898b5c918b128c4628313168d2316462831706262d3a462c47306262d22460cb4f08e62d1a45ec47d08e22d72459cce7089a33d2457c1ad05ba0d32456cc8f053230fa455ca8b192e0a6462748a7960a174c58148a389be138c62748a189261794873489d8d7a456244dc2a5232922662a9855d09b1225e2ab85651065225636785ba911734cc89c4855843602123aac65725c90cd618b831306160cd2009c01310aa0c543aa888290ab004c3aa888311360c4c184889511162152448c2d11a3515c669d85711acd223e2ba8b8491174d74445488d8d7a12c219ac8d5066a229a18cc4f106312226247815310e9221e02f90d4910b06c405e849510ff20dc0ba4877813a14fc11d4875836241ea436c0e5005104b60d7812c90cb03b40188bf11d6d1c9639292b290c71dbc81784fa8c9b193423987b90f5645ba430c6af0d4a18fa3eec1ab00e21f74384485f8a7a1362281c5032129005600a93da90af00547154853802a4f42426c01527b9212e00a93c2908b00549d54841802a4eca41ec01526790e2600a83889077005498946d5802a1b520adc01502b520e600a909e906f00548c44833802a4612414c0152361155600a85548b9700542e54827802a487a410c01523191ede00a87b6903f00548fd481d802a481240ac015235d203600a90c6901300548764807802a4322402c0152155194e00a86528263005409847ff802a40ea2fac0150be900a600a802889b3005426c47f9a1d2376a3edc6690a951f4612d824900011e8e9b68e3c8eab07a40de8b2910211c362fc870c884706a42114179898605e23a4c1eb1a091cae0d691228de300fc39540c987aa03222dfc03f0de1116e2df845a8dff044c9bf46e18cae4ed2304c4eb2745167627789a28a9f12244654097812e20da26ac015049609a487d44d385ae153a266c2dd2665131635c932c88471af48c94179899605e20b2c2d102c9032626580c8879315cc03e43bd8d82474a1d3c2d7230d028e14c8f0c8037139c2a34013803606f400980a286a300e49084335919e06144564269866a06f40df92e904d10cee0c88328866f0a547314269866a09a419b83c086731d2445c4337837a06fc3fc426981ce16241344335866a218418988a0866b046c419432b85ce0212056c6c101590c7e21488ec85ab07f41048e2e850710fc87242798c5e18d435a41c38b4616948c7418b8afe1e8a0a0c4ef09c2)) (q (ReplayFast.packedGroup 6 0x58a663ce6d1f6e08246c84a07998e281a821c4a703c1281e5038808a06b4a4481a503ba71234cc93350359a6647d41ad5027a39e22f45a7488b91164e22803c47716ad400e769836b1ab53ffe0ad84669fe3479451b481587ce1c1a2f5c4f10bd50c16182811305251f7e3ef881497e31a9c5f84fef88fe11f452142ab8556477a309c8a30bd51436309850c9fab3904798829b1e112aae2388aaa9fa31ab420c4fcf804e111a7e5c4110bdd2f7e25f84cb0bd5221e4438bdf03413ebe6068eed108d3dc6365863d258a3dc27bcc08323661a9c17e82369ee31aa44234f6ba6ee4e227b0c9c105ba2c2a78dce9f0422351278bc36b1aed3c366f78de906ca37aa779cd3b1c860d9c7204ee79c9a390c1b28e409dbb20fc0138c509d83106c22449eb830a27aa75dc4e109ba3cba75cc1ab12753ade186916885af0b7c16b894680130024451841a9d6b026c9934ea380e224a274ac07112ad3a3e39487af0fc64b0266dc8a319b539ce0d992ba979b1b0435c8bcc9cd31064383899c9cc70b444cb4bc7994632fc1b391ca8b77228c2dd8418902b035c40a4aa7978e12042398aa698c710b49ac43078cba0c1a45acc631169384e7099022907301545d440af815e20e2729c0f9034108e629e823894434ae45104e37821e2382215c4470856112271ac4f1247e15aa659c5650aae32ca0aac1550342043c1834e2f9146466a09dc017027538b621784469c57119c3314e17a0de23b211cc2ff0471380e1738c2a9b6f0b9c11148f98d9a23e26d9c2e1044536b608d8a2e9b574d1c4de4da980ba077a6d1c1b102e9367e35482fb0591362e25388049ac748ec14740ff81fe03dc0d04d5f800244c26aec56126a134b665984129a371aa417d82c484c7098c13280591a09340602c81e490cf12fc26588669417394c73945d19a02282c1b585d09a2301c44aa48cb8646232a0b4c48102d1327e64f8e709a1b10a481f4d05894e0792680ce031c160da46964cfd857a104a67ac401202d339e8bf861309b1266e14c8f6a8ed7266c3b58ea2885710ac20d412d835e04b434984ac99c30e7420e4cdb8b76106a669ce3522612eee42988609767124c1d14a9b97662eec2408a9a99972adc23e8aae997710041ff8fdc996f140c1af4cb38c2a184426c483b907632ae0ad846a8b0f092c13485870b0620f40974ca58a76104a64fc2991ec1326e8138fe0992f18c431b84129923399c73783651cd1323e6a28e9f06d639ea643ccbf23960dac6454c7b91de0f0209dc01f027531ae17e809b195d318e17e81a098b74e149ec899c989f19ec3408412989718cc31d8412988741bc2234c3f87720d7a61bc4fb088d1b8e1ae92db08621b8c0d04c338bea207c04f4c2f888e2e8e5d18448985b400c7e58da306ca36b22e4cd5d185a17246af4c2d86ca0d9c6b14b898abe2e22615c8330c7d3096430920898431ac4160853109b1305621f88ec981b1aa4350863e97f7015c817909097e304ec0d04a1d8ab61b1c0e186751439128e41984a297db1e1c1e04bdf88620d725edc2b524592f6683391a4977f419c8d04ba9894e079a5c6c05724ad287625384d88f4728743d14b8589ea102c9ef491d923a04840918910923b24745bfc11b12692d765ae8dd909ba375a5aec4e309d2387a114c2292471194e3298688968f0a7c1518e50966b13441464a8f8ffe10f2545c15b08d12a2641d846494eb0a7c1518ea29477057c0d04a1d854a4eb23edd0830fb5286601b9272816702cc0144a098a4a30621bec52506f9280e78c8e6d03d63b024fbd2350cc210824eec2f913352386358828e88c3118447049d9907611aa4d1ce4905323c2a1c3c15b070e027a4cdc2a505323e32487c02d18851d3e3a787fa8e1315d41378708898f4edc1b484c6921b06b403a91b88f071b040d780730f050e161e98384921709640d048e991d208041018dc692130bdc3f949078826221c96a405d80ba01640d04905822e170c9344903971a4d3c69949019a6648b4172906e91ff1b042639051276d232e15e82bb119623f604d81a091f318349bc48f58a360b7c31448eb819e15cc47b48e99ca23d6c1048d7891cf096c82548e59eb23cbc1b583651aee2a8c79d48959bde37a41b583651a522a8c6f5485fa7962004358885e8013002444a48878012221a281c0090a05070e00481c284f3002413c48e380124662049c009012514c6004853091b3002471643e980120fa2465c00927a922d600488b4916700249ca48ad801243f23c9c0090f2522ae0048c6a8b7700242dd48a38012463a423c009219520160048ee6900300248a747df801233f2323c0090c8d1ad600492708d6300248bd46ad801246f2353c0091001195600490fe8c03002432a44a78012434a252c0090fbd128e00488048827002435a41a180120682155c2cb1a024ad4423419d8012221c1af4193878e18042124109806e485a082c9d300171fc45964009801204240058193020a0d941cb8c328327064c0048109094a06742068442833b067408283650017064c251800b14120414155841306d60672209c0090212129425384128947064c0048109094a129c61b8a09020a2f641b58c3308274a7c20684bf18b5002e00582a519c10aae00582a517f506760058cda8327002c68882a5187d002e00580090212497408282ab033a) (q (ReplayFast.packedGroup 6 0x32da18cd0d30c6e0c640cf8ca50fca4ba2181c46107d105e6051808502f20c0c32ec63922910c0e04283bb02f22db4051843f020203e486987a30e560a3c14584cb0cba435c5f8830325d222a46258b468e57028c5e58084886744cc3f9438ba30a3cf20bcc085077610cc04283bb02f203e41c584698dde2db4234438b8146182c04283bb02f217941c586371bca015c96a902f25b632dc264872b082a0e8c1e991128e570fb424490af05d643f436941798146190c1c58b6d07da021408080f90f4605e4148828f056e0bac0d083030da50e2e04283bb08661bbc04280a319c20e7420a83bb16da03e41c5846998e243221c5d2db07a6179431b838a88674a4c377438b820203e4219850315d60682051c0a307160d1427a84491e150e2e051844921c6028c04280eb16da3c2c2f78665071621ec6f68f5113461e6c1e282f71dad0e2e27885f10b72268a051c0850e562db40518de300860e648db840b241e4a6c029843707763cd44d18a9f22aa4c92051c72b07da021407c8f6b05d2441c207840701460eec1d184472622094435186a1247e0e2c444869f08d20c6c0ca88f117f610f2051cb6d229a438c869839121964254270833f0ec21bb40cf80a2a20f2db43958f6b219345344d14f6b96da1cac0428f6b081e101c86483bb0746111c09c8617107e349c0649196a1931cac7b58407010a0eec2238617107e349c96a80c9189e466a7b5c08507761bbc042810101f22fec94981391ed63ce417cc2f9034127768a681138226043c0d0472b93ba1cac5948de3220e3c2e7a982a51c911cae39589dd85d22d1a395cf0b13ba021408080f9224a0eec223813903421e8c395841b07aa4dd2395c4470c2e2db48698403092a12247e7902f1a4e057c8488a230f2e275458e8acb16ca1cac5b04f0b93ba021408080f9073a106c223842d07aa06849ba87a293bb021408080f908321ab478587f302f239d409c81a113ba39226f2d343236a10241d18537071527be16689ee95c30b641678ae08147028c6e590c91c95028e05182991bca43260b390c894770c8c1848a3aa3632b2c16e89aaa35f24741388c5a9e431b1431f4b47968e3c8286fd3e3137940ae81590dea34b16e42f951a1853e0a5471e4f079c7e0a6478346578d92195a8ccc12f11c21e8a8cbc35f205e13248fa838b0d3e0a428cac3150002313a8c9c877061248d2652c8a9114514de29b8ca4a31f23841458309000125f60b3897ca31b1b2420943df87be4efa29dc5370a76312a871c03d21c508a62938228a313132447851878c7242c28c2c2a51c8539161528e44a2f720f44304f219c7e0a947905125a24a39328b8ca9f0c95020e3538082a18f1b3430690c6a2d7288c148515d8a7a14e464b515594460f128a7c2d9133944961528f5a9683183429846118c6e184258dcb1b165a2d4c3688b40a247080c46b502b88020ff481545158d8a30aa231c51522d511762098e29215e118c22e50d5845e435222ec45d0745442647790cd2099441e0218131208943fe210869f246931c602b8bfb18e20d7287ec41308aa377a87dcfdf0802409287cc05725a943de35486a10c7934d62ff81291a6943d654f8a5ea1e70e3423243d987b22a22876c4e326c52b56261856a959f28f48768a4091bb2374559851f147d26364c68ad4838b4ee40e2498f84de2b3a4bac98f04da09c44ba498f931e09ac5be4b07947e2c24580842315cd12be5208b03161612bc574498d931a09b41388972931b2dec135898c95ab2b5458350ed946246fc4c84af995f22c245809381137943a64068266a1c700d46f450df9fd60ffc7f250dba15e129a3f2c0552416036c3f250cfa536433a86ac1dd09b13c2e7a9829d1e15434e1df8084902b0fb440a50cb9c9a0a6478746159d220a647bd46118c6214c441e45558c2218542aa92009a93352456589ab158e46ec56150c9a42202ac0468ed4a18f0b8c5c0401d839a007200ac1cd0029215e0e68856908b1304422417989a205e240ec1cd1039201e0e68806a0cb17048324bcd8d7e2f321c2c65f070922668558898860b17041824c6b848631aa855c3bf002507369c78012837306e40e650a58d7e47720ddc33103753ce630b8f38a13f101c90c4fe39fba0ffc7f150959c820a64784508d9e620a9472046d39ea23ca476b86d31bd9420e16291c3026116a62d48dbca0f70924511823e9fb746cc11f4dc587e60ff47ed4a2583fe35c2511c2f7049127ee2e18dc50fe5204e2238449208a204a064c447019211222afc4470abe499a411c30f0fe6208a4f5ca2313f627ac5124e539ca63eb283cd273230641a2540cadd160a2c0c0c28ae494ef29dc0c28a808e4b093439243e185160f841464cf5a36633d2458d04b002e22c283ad22d0439405e3ff84389d7b01ec2fa87ff0d5a10f267ad04b0491212e14e8ebc8c03405c67a90f284af095c12443e98d5a0fa22add2890c02156c10d4601a5121b1c900884b184a1804429455b8d8e156c2a88a1d1855394e1b28fbc96ab23ec5aa4e298202394a673cce7082536d6365884a8e9336d414545cf830a271a0fac5cf1c7e34fc0fa8e288b9f173c3a4820103fe353a832c2fb0519417e02e81e294df083c1018d4494070bec45541ed83da280a32bc65708250b5653782d51d9207bc74f5051a48a41aa822c4470c2e) (ReplayFast.packedGroup 6 0xe341cd86eb1f6249cc6fe47358732365a102cf1b040a289231dc977218218ea395c07112a51bfe6638d91275e2b2c1df87971f6d19768d882d905b6275231dc6cd10020b3631d82d9059a271231dc9ab059e2aea308c0db2751180608982908b770b6416d89ee8b2f02ec23e8aaa8a0339ec14c8f64895f3e1c14c8e9c894b134456a446d853237ca230c6bd0ef50be615b82f8886b1b0c35d8bb4881b19f433a8d2c82e316248d4416d82e205b40d040a3814603f4042415b82b611b2181c16f02d60682180c4bf22090a0e134888304da231a0aed34713a5028e051851721a605740218399236e4a6c042805101d60404353830105060d141dd84db09ea118430d86cd17962c5c3b586330886349c1818d23049616ec13987330e761c6c3e18ca3191613f46a985210b26212c768430182ba021408091b70d4e014c8d9804325360e64051851700c6452498882510d461a940b190cf08aa43d458b88f1247e1daa141c15d010a04048db86a700a2014c5b691b300864a6c1cc80a30a2e434c23086cd05062f2c252920f080a10343198301062610d451d86ab21e50c0658b82cb0002312c2dd8c8b0c920c045618abb15922af42c88597170512960ae80850202118436691b70d4e2f2c58b80530146145c141805123662ca4021929b0732434c3b584f50bbe18c487483bb094a0c2467a8434894b415c58d4461859605748db805300864a6c1cc80a30a2e434c03182e90552411489c8a9f1a920c54189830904922be411291cd095e14647648e191ff2408c28092611a6d0c6630083ff1b8905760ae83190892021432e808502ba0c6422486cd17962db4051851708c211a6184845c88c30004470882488bb0a2c412431988d2184422e815d010a028c86991490d9a118418c887b153e129431d8315061209249d38fda8c772b040908daa894b03ac125845504e6000439a83130e22316c9b591cc86330eec18c44618392435c282939921ae129425f84608c2311a422e8085025e1b3431e86070ed638dc37f8e288b77322c10181f7269511a60428bcb08bb0574042845d05d211a412885ee88d31174174808504a22db4638830905161daa22ec15d010a11a42f782510146145c89c80630596117418a86c91a9219dc253914688d30574051808508d209440e288ac88d3028c869851700c611a418a89fa88d30574051851722721dac15a83e7102a2a7c7348af315de2bb457a88ae88bb0b2c0518517227203e40318315000235244658d5e886b43f412442fd886a26ea0aec08502ba0bf48a443dd82a611a217ec15d010a040407c80a30a2e0bf431c843f16da2f2c5f88b1710490bf6042815d1796028c3668b6d231e46cc594810101f2145c3088bf107ba16ec31885e505fa117431886cd073a1254244863b02be0004180841288bb03ac54f88d71c1e3fdc831816721d90bf63f290d70a0a31ac17e845c8b7704bc2dd4611a3662ca41dd86cd17960b2c051851721a6018c305934321ca45dc8da872b184e10240938de50a8218440cf8ffd0fca0c2454f88671fee2c1c78289a090cf26ec36ec11b147910d636e899082bb10d40ae80850146145c031844704a22bac63883130612219c9058e3b15022b3c08d86dc90cf2db4042825118e20c2414593110d4a028c28b845510ce435a638cb6d0146145c0318a5f0d66435c25f84cb0bda0a3c4124aeba0de04e493385c318e111a62458da2886b02140ae80a3086a33841288b6d2366040407c851700c607147b0846917e22bac189830902be2a042448acf09023fda234d0d302ba028c21a81c5010a0fb498886a304a22ca40758517219e00ac1dd8e7506260c24234887b0492089425788d720661c5c389875f0e6e497c13e85191fbd11a61ce8469083939d69928acb0f2e3fe2670c5170b5510d6051851722722db40ae808500c62bac98883090d460a2c8da843507aa0eec670824908420e8c204882499c342d46704aeb838a297a0aec15d088e0ba404280a30a2e20fc09c92671c520f545754de3862628ea575d37510490fae20c841d0d5a12241f5415d8146145c869806302ba2ca45b68aea98e34dd47144aeb85d244e416589fb062a11a48aa905720c6448c57c49fba2720b2c6a482b520c6235c3cb82031595057617480a30a2e44e404284190ed60adc3f9929502ba38a2456caf514ea3eea3cdce6f05323d7a395d34321ca102493e46dd93624d744e0467989e214c433a856a8c7717942ef86370c6209248ae8323061220f447887930b0e198c0639365121516ee2dd8e7488d313c41ce90b90cf215a4659867d0002104a1f4ce93053a39620bcc5931fc1028e8d980a302f24524042417982f22db405180850202434c1dd83e9241e18ec39586dc87d305e4594804325360e64051808501f21cac36683e909ea0d142ef90e908d209248ae88f088d30404021929b01d63de48b843e996da46640514179810a0fa40bc865d014505e604283bb07d203e4234808507760fa40bc80a30c6e1bbc02b92d520ee32dc45184618cee17ca1f4cb4702f2021405183bb08c20fa45b6810121a618ec36ec7a3051e0a2c4708b1711520bdc456446187d22db408080f90d9a4b0c5f88b170f450fa67858443027238a41f484fb20de40bc4fd926687d33c2c22181391c52183431d87a313f6349c93392d50dba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9c17186cd048e090c184900125be422c8448c671b5203644088559073a0e441ae85d1023217242ce86e886bb06741ae8363196e132c331846708520f4c759863c8b3b0464277859d09c618e47ef450987b2091c84480d9036a400496f8c67064a0c2418a850905d2422406c908b062a159c2ac839d0722170442492670296185c7fa87f311520b222e0cb27205e4b542e04509a1164b7c0da821d05c2201456f8ba90a12052c857839d07221732385c807245917362238ff515b10f66165856907b231ec2e687eb0e160c4c1718ccb1a811c2e17383d88b9b31ec1ec85690486091c2a08b811a66204418483130e162ffc31c839110221f0c58382fd26e236b4038888f0b9a2c12385c2e30596263a2e6c7fd102235d46bc8d3b1a9a35ac6ad8d6f0b9a06dc932903309fe0cb438543d98ad2004c2a082cb18f622943f58567073a0e4450f898d06120c8c18988a70ba6023c85a85ef06020f645e6881102bf057c0f14a1f848e22942e882430b9204643f58c7b0ad207a410e806506120c945948e2f011e167437480ed05364bdc670897586ca35f2453c97515ae2c241378958914b159c63d8569048615041658559073a287c6a58ca310220c2419283131c5e22922e0cd2d1a9e17043f98c6f1c5522965e68d490f862c1c5858519214a3d6c45288a6979b26343828bcd19ea1f0a6a7d3892069352e56f8c7b848631ea403c8ef100d038e84e80e301ce0d726a4cd731ea9201e403902f097e4d6a6a0c811131f1c1486f8dad0432263c1378129113a2c2267ad1f1160e14648524ce19b4a0a6c6bd48e991d23ab493b8d4a8e9340f4520425fa47a238c12f8748900b0b84402821c999740e41e08bd10722016210cc219122513567f78ace84c313541304bcfa592249246fc8df179d331e4a4894d12b242644a94c7184e231c2585cb0b160612045204a9b9536332c23f8483179d328e4038d3295bf0b8483a498f931e2b7a638ca6904d628fa313c6c10c4d31ae138826b16e930fe14c8d66986f083c1018d4087e33c9c79883f11e55309e7d983f320092f461e08b83872241325c0c21d05ca48b25a0ce411e5a08246b540e581ca079a594c2b524792c6e65285f095f323b482e922c95e710a41f3480791de40bc403901b04c12bbe1c090ae95db371c0f78ece83bf08240f88d5880b334cc0ef878500b20eda49cc47312712b865e686bd0d862f42436cae108250386070886c95d714c450f841295c70b8c2244ae1894e162a56ec09f0ffd2b6e27f8ef48b3b167427684e31fd52b669cf84669153436c0f143b58516238c1468113076a22a256ad02507f63f7a567cff115dd2ac635188fc9557146c84b4a9182a6119a23bcab108ee2a92506c39109ad0c160f08da9060a129a0fecd4b1d5a07f471949fd851a22a447148fd8d521abc67348878a06136241aca0d059e0b745974831a1e22a42047c08f13fa3f341b48fea902f120c51e471f8d824bc43608624859b0ecc0ce42c3a66a152a04cc09911f907e6008930483eb40fc2d341f3906a205c41840c78586158c0fc86cb018e0b0c1898309062a431c11083bf002636d490085a70c7e15e441e81f503e62aaa0fac3bf018e08840fc82c306260c540fa830905fa086430d871f00e236246ca8d4f1a7e0f3c37842c383f2082e3658221218e0ca40d982cd058507ce10581f3041a3552161c22103ea4e1a063c1f9159e0b0c365860d0c7e16e41a9819b0c8a063c0ca84fb077e004c56a8b4109e2202426c80c70772221a56ac6cb0c1a18fc2dc8645077e004c36a85e708852b3e5678563077e004c0fc8db50d96480431f85a70af220f452f8acf04420c241898a1510e22aae17e8aab059e2b6c56c909915c52b3e11082cd14292aae56e82cf13752a7e33b827894bf0efc00985790af62eea51dc129113928961ac844291e701c40d790a70a1d155635e88f322dd086608d892883f307e41108219077e004c95d818f0b76155416349b99bde0dac6944219843226e2506c9c505a227524fdc9d113aa264c50689ce8037006c3d449b983f200c422384fb0b7507e60fc822103ea158c1df8031186e26e23e1c95312522564211894883f31b3c194818f0322413c11081f524024d440fc8b810af21f0c4fd824911e2464c00b83a325aa4d5a4fdc6cf14491f0e1df8f370d9e0ca40d9818d01420e4c1cf846b0f86289418a8309150227ec4ab8929141a2542512d3b1142927ee4f6811b14811436214850d113127be01c925493734ebc52f473b832205d21edc3db2555069e0d389208e4706bc0d489108b7716ec39d401b8e46006a46fc47b1785212e24088de83f307e497d814a83f34804942884b03f21cec27d82c702960ee494845e18bc217a426c48af946a183c51748ad854a3662119c23309b1011e061804690cf005c83d47db89d21f6c819415f8032057a108c51d16c907ee81781fa8173044c147402380463c62059c0b9016507ee27d835b2522141c16341f983f208446a841f983f607e46de4211842207e4764484b9b2241fc7db4311877e0c4461f47e59a8a0da474247c3937626fc4c88a0d1371057e00b815f00b91efe89987be8e771cec4df82d1135d1cee16e8ae08dff06cc84d4205840a331a018c0310cba1bfa31dc5191e9d00c631d8d911cda3edc9d7836b006234540758fa10e2e) (ReplayFast.packedGroup 6 0x24aa307c6c10d7a2da22bfc2cb05c222fc1df8ae10afe27544c9868f13ad15fe0d6911102361ebc52b8165148d135603c80a2898f131c361935e898f2c0435f8b02889f1a0c71a442785b2471a1bac60b151d0cb678a88691c7d0b5e7d088691cd90abe37091330635093e6918b1a8433135456740d581aa28f45828af707a630ba06ac0d5090211d457d83d315fd035651c8a4307a6212a047c3bf011e255c3658013055e253c46385a70af2210410c83151285023e9a883bf12a6244c39487ab0efe1ebc3f186fd26e2028c213894d0d82186c157894f2402202c2b6857d0afe252c4a2860f064203548be834705ae131c1a58947027220fc76e8fcf225a41144ac8951011e11cc19683750c3a093c7f242d7868e1b044a7843b227246d4093894705ae113c4a84427877e048448942d78d8212a43d787e3128e0b5c8df836901590866663830b04310abe1df8427055e2562213ca5f0cca109c9a84a5f877e1b2c2d3857d1296440c4a28a5f0da2251a52fc2e314bd109e1df895912ae17f421387e914be0b2c6294427877e255c2be894b0ada1e6421342af877e244c18b9351077e24a42bc857b002604744a685e1055d297e20f83bf0146244c9b88d79062a297c22380309af30efc4a9857f128a15f44a589590d7a23ea6b9c38d2099358e1f7925e9abf104c15c88e29ab716241218d5b061a17626adc3b91839355e1d391631aad35667878d67041238f26aac99314a6291c52b8071237d354e15e81e09a9f4ebc1088d74886310c42234a6f857a29ba67ec7870b1233f2625cd331a9d0f6662583d88b8b1a8c2e245af8d8216ba3efd00125be06c43ef92ca9aa33c5c797453d8a7a08ea6a6cb4b0a322d322d7c6c316c9093694c824d0b5d352e34c93229a8712fc2618d6297031a0433d8b809a83046467ac2a5011d02ce10e8dc90165338606d80d281670b840da821d0166422c82a832508b902ce17081b5043a0c94059845d20a902ce10e81d301ee06d40de9055022602ca04bc6ab012e44c25abcb5708f62d8a13bc59304ed106620b83970831332e6258e2c99870bdc3e14ca589d244dc69b4bcd8c864f5c2f94b418a060d82578c4e918e527e65e68b408d6706f4359488393f22bc2359c6b3110511fe652847f08fa296244dc89b1f320a647574ca596c6120c5294ca3a3b2409c5ab4c7f96be14645b04a73956210f2537ca7308251e5e63f8fec82f305e47ef435b87760d6a108d2cd0f2e084233cc6a90d4219e23e3cfbd1b260da47d645a98f8e29bc2d44c7398e63aac2728eac98e7138c26f84dd1d5d31766398d4287b30f646518c5d1d3d328e3f2829b1afe0da47b7465f8cc2433411e865f08c931ee97b8dc698e735f414d8dae98bb0a6c7c44c47a5be422c6d44b3594462cd483d48fda3a223f261bcea705323e42619d057134530be23d848115f9053e0a793711375069e0d281a698432b9c568826f12912f465628ac708e62b325e6cc37267d05060a08e4109c63cb25e4c01f07ae405a234c4691af12e7e593896c9703155c67342d385a62712593d0dd16c9272e6398b608cab19544e54b2587f60fbc7a54aeb92ce25a4239896e8c2713c430948178936127c2508b9e8e4f122439344d589aa205c5824add87320d7256cc399155f158c1ae40ef835603ba554cfdd1b760dac80e498f9e8e0fd47ab45518aa2263a06fc2dd01bd07de0fb8cc2943f0734874448b8d8646b21edc48b07b50f7e09983de918f133c6da4845839a2112199c013077e231a078c33301e11b8e02b86e28ccf1ae4333485f80f630ca326c6cd10bd0cb624e864c849f0cb412740098d9e002250ec6cd1c0526e61218eb6931f06f450e44c78d82131a2cbc1c1184111de623859708ed113e2ff844e91fb2d8c5ab847b14a5229645289d6911f223c5578ab708e62aa246fc26f16bd22a658f896f04de2d9a0cac19503362b72113c08b2422430c11340159ffa129400a48a596d22cc43f88b62911f237c2408475179121ce522826f14a91c8e0d687228cab2d24592932f1699186630c8654909300e483e48058f820de23fec6bf0b311f0e089828a829f4dc4391409f829e027a3dfc7bf0fe511a61528d3a810301540404059a072413402c445da0ca2c5c6c543f9a0420fe480843d99c2237021aec35d014615a41ae821708ba0b9c8cd83d90776090c19292e919490f662b4845d05ce0f641928e2f0bde0fb4278845103d22f440329095219621a4439445d86120f64234835d020211741708325076a2092234c35d0b820b841ec846888bb0d7410b83d904864ba4170830908ba17060088eee837302340dc459d85720bec20944cd8236133462e43d987b215a42e0859d06ba18e41dd830125b516761ae80a305ce167231ec449073a106a03bc5ff025201da2e6ce4b10d23caa2e0c35d00ae0f6403f801120ce004c2b3839d0722170431c8447085210c41e083b306b22a246f145c186ba0cac2cec39d185e0f62265c8691e590f661ec90f906b90f66265835d01460f642b483bb25b60b9c18044cb87b20d741dd92db09960d7407c810106ba028c17080b981721daa284c2991ed10f661ae832b0ad20d741e083b30ab2159c1ce801300ae028c03f82170022099c85c83d9064a2bac501876a87b31a8c47e919086c726e46f4435d87b203ac2848315036a)) (q (ReplayFast.packedGroup 6 0x3c4c101882f1eda16fc1b28f750a161c5c3af87bd1f2e20bc4058f6c905f20bc1cc8f98905f3c4c424838d1efe14947328f970406306441748499cca3c4c7cb820309c63db42df87130dbe41a41b28f7f215a3dd2417c39b1bed202e1b58d868fbb059c06547bd91b63e141b28f8d24523dd2388c7bd1cca1c447cb47bd9f2e3c4c73280a3042e0efc075820309c603f456e8df7000200dc95f84550e2e1bac50c92391efe21dc76f479d842e028a388cf1304060e647b684e306ca3dd402b92571bee0e447bf856f02ce0e747c946d782ce15ba166cd3718321c4425c86d682df05bc16683028eb7149c838473b99ce2d021adc7f324ce0f820eec0a303b601f440881dd0d9e0004470801920ca34120eec1db102240e403e83bf03ba076c17486390b51076e03e86cf077e000417180a31c5e076c40882b51a6607761cc89f9275e1d6a0edc07d014620440ee83b90002076c1718899019216a20cec1af0a2101f67fe835b0742028c96f83bb073201f40ce908b084706d439d419d800244c40da905e80fb4b7c0758541000211540da873b02ba06742e885c9102204645648abf158e1ba42b984e300f90d6e211855b262e0e447fe84a507820d6c826878701ce428481c885711f24ebc1088c7a8eb731ec1b28c5c88472b343ad8abd0c9e250c2a08ac7084606bc065887d03660e741d08bd10ef7054c0ba4423959a108c563475b86164e1a39dc535234e4e4237dc4fb1a661dba370ce6707ee39aa345c80d209519ae4c587288cb315d43a94647810a031a320c5dd0da918762bb882e8bf71d6c19f45f9a3060d421f8c3f1164a263a2cfc21b0145166e0fd92668adf00dc90d92be8ab707a42aac0a3055511c631c91a288af115c27984f108c30e7420e93c886b74c5c28b904c838f15d458840b9873a115c27984f10172190c128841d06360e441dd9133038e032c41a81fb19463fda05cc0b90d9a13c487b812f0826182c8f680a309e612fc1ad814a8173130c27884f30aba06d405c82e10146084480e8fdf1d3e16a456a886881730ba405980f9017111660cb873a88af13c426183a1073a0bd60d9817526ea1daa0c9c4c3097e323207ac2230061032e065899281a3171c38f40cf8eb20cfa065c0cf14aa294c09f8a590d7a143c3d786fd0fc6032c0688a2d2736291c5e58a570ba623d2068c0cb14a604fc52c86bd019e295428787af0fc647b452b851905ba4b02065c0cb14a606b449580cf027e296435e850f0f621bcc03886590ab5032e495807114a604fc52c86bd019e295428787b10fae1bcc3d7876d145a034428e84570f7a166c07a8371217a032c42440cf94a604fc52c86bd019e0efc495819314ae1b2c22c82f5145a01bc44e9341024e291c40082e31a360c6a0c1c6bd113a060c8a142f58326295c22c82f5149e0efc495813f14b2294c06784611476291a230d2090c161b2c172880109f61a2c2da81d9113111660c98a5705ea293c30586cb14a604fc52c86bd035a033c165850f0f5a1f3c34592850b8e10fc526847f241215042aa866b0c9e29448478a48884f01bc21342f585ea1814523819314ae033c3658801027e4f2c1a7c2fb06350bd60958a53027e296435e81ad09621ebc3ca83b92636292a0c9c3bf1256294c09f8a590326293c16e81bb8d7a06b4258859f0f5d064e06786cf14a60efc4958193145a1b8439e8a4720de13ec35881d911324d420c9ca53027e296435e81ad09621eac3ce806f05be4e0c9638a4702fa186c09f8a5914a61e0c1a3926722720f0c7fa8a5123a2438209fca53035a033c2308a2d00ea064c1df892b027e295c6aa86c105be1e0c28f847126461ca48858347149e17dc34985fb0bf21ebc3d587b1030605f493386570c8e1db43f1874b0f3a1bcc07983c314a2292489e862904d6116414e84eb03760bd209fc1930d8e4bf42f2813f22ee293a09fca5308c228b497e85e511f2291c1a781ad027e1bec3a0830d117229221a7c46105b228b20c9c461145a01d452992fd0cca06b4067885d10b22954486851d259e1ebc3d886fd0eda1e543eb939b06e2291c30e8a5705c6183432091490cae10fc0688a51149e35b43a9812b069e139c2b7819320e5187652981ad08c228b496787af0a3a1eac3a587e305be4c8c67791270d2605f414e830d05e22922238c461145a0b7c52986c1035a04d496e851b00de1872230c47108c2295a238d2fd14a647b42f28471125623e452a8a470d860a1a230c0cf14a6357452a86e10c361b249888461125519669be8287148d156e522887320b5118652b8d5508c24df4522447185ce156a22bc92b00de07a452981ad14aa0344361911f237245b4475851d0f561ec41a38a4514961d4c3ce86f3209a1a543de8373070205fc528847108ad167e37e856d82564502255c0a300611186066857504de1f7209fc12b027d033e4c98a53000215b449584ab00e229542be80cf1496118452c456d8b3e28b41df8a550d8600042b6850f0a3a44722cfc59f23da295a2cfc6a50dc24c42255c6c3000215b488f87ab0f621dfc37987d70b3e12ac522858914961dec1b48658895706b40669160819f294c0d6800110b60efc2be85790af624ac52580cf1016295c4299353145a01bc07986f30f622334255480b877e24ac36080710ef51b8617089930fe2291a30eca55077e) (ReplayFast.packedGroup 6 0x2c44611803709d240cc389873704ee092c07c810100f62bec4c58cdf18ea343c1dd86e28ed32fe46908b1118461da46648397071a3464679837d03d207c40408c688ed32c44611803709421da468c838f13f233ca3b4cb1118461da438b875f07fa42f23b4cb1123dd013e27e84a1093e07c402790330ed20d5a588cb1107363322588cb11072633ca588c4a1093a14941bb877d0e32253c2df4afb86ca34820b9c08b011a05ca4efd1490b751a9658989df06261a9257cc2cb1ce521e603881ab0f5e1ec437e86f310f102be05792ca89472eec2514a61899a29841898b1294c313344ce86a582362982266c0db099a47b405180d3036a47b405180db15f5195689980ba80bb017468244cd8caa3384051937d133a195418984cc8cab2be42f78b11089219543ce845500024c1c7a9465581464df498886a508aa072432a4b1181b606d457dc103017a4f2257cc315062e4f2257bc1ad0e992b7e7248f511bda3d341be8f3e95b7456c10d4a0b94162b5615282990e210bc60a182f0959f0ad48324477807a39fa05dc47723b202ec5d7848117591f565618ac9157e1f545654aad93aa14644e94aa78822459a547c0a30fd5297e04c823e94b306ac8b04a5787024132290d1790a411d363a685191a9529562718ada94a714643354a51a16e19b2402c1e9014620423c6c809241107de3c6871b03ed11e62b785bf10d21c3c23c88048db30b7436c41d383a60982527c3691e75293627484e31eb1292e4ce81231321287e27192be93fb0e341db49b98bfe189a2fcc4e70bf241aa4aac4290881191e1df8646925710a492148b1a7824d4243ac40b2501216631c8fca90a72674037880a811f023c4aa4849874a40ba421c59301da41e21fcc3f907fe0fcc80947d99fc632ec1fe9020842b01d410a46f7880e1122087c3bf05162c5c4fe810f18cd1b961f6922110850e1e9e9905d051d0086010838686fb13a41be468b837e1a2a359c4e720d1193694486b28c2300445e443558d5e1b92172c2e50145096e12d88b0834f06a40d3409b877e026a078c35501e1133609084cc88572b7c11140af836202ba1c3c017070d10360df864c86bb07a46384257837e4352122c4f1081908ee4299114833f179488a411190424b7a05cc30904ad026e12180b9183a094412180b9183a044404d867b0d02028c3ce807907760e6465b830d1d8e04ee00086ee8173026c12180b88223090c29a8611036a0e84081409b813615a404d81110a6a06fc00085651496313a04dc19f022204ec04d884900f9026e09d82452116026a09dc243013604ec06d839910ea067c1ce83bb17f60404051831b23d610ac11d413b8222026c06d8569000204ea176c0db0277099c3ce825082230bb4088879d033e2d1a088c2ed0202028c03c83990222026c06d819f08aa0d7484886af0d5615941ce8a1f047632bc42c937d003e318c09d457fa05e1faa279c42f01c50bb6176809a884710a407141118486026c60e84f302220e741dd8d4901b62fec6cd41118136036c1d083bb02222fec845411188de3074279809b01b6067c0df8423046a1fac0518101104e17d411d81a10222106c937442390ea0c6a11dc10101b606fc11a88270bea3af471481110931026e43a85351372090c8b48877073a44cc04d84230fb2032c49591ed0afd026e29a82430476005c4dc8ffd10ee3074279839d22d244cc04d801f094a067c2118e290b3e079c09c86f70885292e5588833088d21d629a82431d6a0e7443a4a49a602271444889c6948f06fc33092351ffd291622486ee943f036c50f435d86ba167a51dc6c90675162e297858a945b15945c04507a05e167a21cc0db103910de21c84370a0e0d7a4fcc98f24d5264e1528fea88f70eb496d437d811a34dc1be85250ade11ec652498f89c61df43e087190f8a342428e90689317139c828495184962be24a7c1e90145252e1c7904c928f4ef47524597a0de165c27d490189e201842858361085e0d7c0de86350a6213642da85b922fe16244804939927225024a2caa7155924ae8e88b56921b2dcc5d848f59e520fbc7a248eba46e08fa45ec8bd200e2d8a466c039215121ce92b80550b3d100e201844890bb41a4046921290b73acc880421f843e00c242cc535013208f2424c0b30445202e08d939c827704ec04c471d8d521a8c2538d528dcb1a8c15c88e083d713d420892d282e738e40f58eb10dca202c6b08efb06d23bc4424850b00c23bfc059871d02e5202e37281eb0f3a3ac2372c29f1dc107be09c870a83d707ac77d880b1dd23bdc76a86f10e2e1d7c0f7803f09c60cfc15283fd1dfe497477c41ef83d607242cf41eb81d635840f58ee103de3ba41b58efa83df07bc38b86e51ac907be0f7885883d7358442481ea90b30e6c6f08d3707323bf2424c8491df507ae77d8eff1ac207241b581eb1dd121261b58ee91dee20be20892f2901720bc77f920f1ded07ae7588ed503d6171c40580b307363bec1df83991daa3bf412492b6905f0a9471c480b85423b823dec4f11f3e4c2c64b8e348e233c4c7cb87bd1d7e39940f587111eda0e641cd838d1f3237dc7bf859314111c463de8ebf1cca07ac378886906d60d941f68d871f1a3dd428b821b0e223e6491583ce8f7b39947898f9704061ef42c98f9907323db41ce886907fa3e4a3decf971cca))) (q (q (ReplayFast.packedGroup 6 0xf4c9f04207a6124c320ffc365009f00bc0278033072e0e341cc81ff040e483494383ed041e09ee24e849b19d248c4671420fa49e1de436d829d079a33da103c397040e262c13d820f06ef310414e8c3884f7345c14e8cf0841f127424d83771a2a33a438b81670f4e121a103c03309ea0fb48208011040e33a462083771a2d081e1f6803307e6081c13d85b721a20de4214820f06d24cc41bb8be686f333941bb8d0a84f7338c1bb8cfe841f33741bb8ccc840f00cc5eb8c3d18760da42db90d1085230d20ffcced1a3a0ddc622404f998207fc017804f040e3314107877906f1083e65e86db197200cc20383f51969081e02783ed03fe32f4017849d09362c4c0178715186234545f0894f1a6d013e1fd8cb106fe331465c81ff005e31e42c9804f17c20da4076820f195a0eb48568b1118aa012c27f872504f631b412589f6809f0dfc66281ff197a00bc1e88cad1862137401b804f18aa1e7464c84fd0942127c01b82071a121c3c38b87630dd625f41ab43fb83fe0dfc89743f587e60f321e8c37f00660fd423d83d10cee19fc28143f583fe0e8a1e8c0331d6611ea1bfc02f07224aba0ffc1ff005e0e3c6188cb106ef128493587c10f8a1df438c86ed0d3a05ec0c4869109d234dc50c88f720d109de9279059244507fe1ce8cc4805f00cc250849d005e0fb40ff8c07007a09dc60f8391181e304c2038c11079a1e2c36d87770eba0ddc25a833e84ef07fc603803d005e0fb401987a90eb21e241e68c11080e304a0ffc02f07da00cc2058c11079a1e2c3bb838d181e498c1cc8c1e805f306c0178c0b03fe0d9460341ff806648341b48bd4819f1d9c3bb9262805f033c5ea802f06d6301c1c68399181e2ff460f898f24c5033e60980cf182e00cc24f849b241a301c1fe88db0eb21e241e68c1108522eaa067c0cf072e301a067c0cf07ee30446098c1b00660dac1b28bd5181643e4214845b04f21102067c397180e00f41c78c0f073a139460f403386fe00cc06781ff072e305a0ffc37f019e07fc60f803304ee0ffc3d0838d181d033e1cd803384ee0fd401989f916ae00ce1fa83fb07a200cc0ff8277019e0d9c3c492a10f924b5a067c3fb07a200cc13b84eb019d0fee1fa837f03fe09dc6038cc50a4632f21e8c3f506fe07fc13b83d1180e331465e83fb0a471e841c98cb087f70f441fa852319790f4613b840107f60fd40ff83d11a2e310401f84e50bb50f461fd81ff04ee00f42a48bf703fe09dc01e854907a234740208277007a15240ff836522ea33721fdc27707ea0dfc60b83fb0bf600fc5fe45db872633a22a4c4eb0bb50f4613b82a30a92018c1df83f503fe0f446628c99016631e4660849b0b26083c58043d1805e09dc20084eb03fe127419f87590f120d9c1e887c906d634723e4c27709d60cfc3ae87a509ca49fc67b8ce919aa2c44681454987ea07fc13b8549080200f42fd80fd17ee13941c98be68bf709dc275837f03fe307c60b85db8bf649fa2a4c37f180e03f45f044e59a3e498a1fac37f03fe09dc1cf838f183e301c60792630f821d64830437f84ee0fd42ed837f0072139419f82a50eba1e9493f8549071e31022a4c4e5054a1da461c437f84ee15241bf838d054a30e23dac4a10936205c1e98b9a86ff152465885db07ea09dc61887b5196a317c1bf47b5871e32f493f87a50f921ed414d8c6d121232222a4c5db04ee0fd4272869d094205ec0c486910a4a49ac3be87c10dda1c643e28afb1862286469b88f70a912bee1cb84a124d61de43d2927f054a31022edc27707ea139458d85db15f62d5c250838f208e32c25abc40104ed2c96250849f1c452bee58d8afa8bb7176c13b4b1b84ee176c1fa827709ca148c2508397071a411c674452387fe09da14ec08d094212748fc829c87eb07fc1fa8cc5071a33c468e8c491636148c3874b1b83fe320a291c7c1249d0fd60ff8d0b04ee13ac0ff852319ba0fd467f8429162233c45f28768962310a41d6881687eb07fc13b84eb07ea1da49508cf10db60e3c3ae86091a2d148e0ff84df86ca34721bfc38f19790de61c8924f196108f6660836917c107fe1cc839103fe0e8413b849d093608f41bc8cb108022e021bcc277074207fc1c88399047a2c9426f8b1116ae2c9426f823d16222c6a14ec49d093647fa11ec4a1093a301c60790610eb21f041bf837906ee30040448523047a0bdc14e8c02964b306c5b9849d09362c946588b81873a41846748b130eb92dce2008b5787fe0e7465e4b25963613ac3b44b1b893a126c1ce924f25c632f2589c16725b12c4620087689317127424d8be725ce2fba0ffc39903fd1da6927906d25790836101886883ff0834557876904ee07fc64c83911962493c4c5877c83ff08345578b110ed209dc275803907220cfc3ac87c1249e328401c84eb07220cfc3ac87610f821c6492781ff187108361d08b11180e2abc6028c1b0ed208344348bfc96230e7457dc277080227e61ff8cbc93171c6461881ff89da07fc95f476984ee30a456c82a118ed09de13b8d2507323324626876919e60e741d08d191846493c3e0875907fa479a3b4c2770722349213bcc4d04ee1da4664836b1a411da63b4839b18451da613b838d19e62194642427789422fe45888c23006e1da4075915f19e609dc1c68cc884ef2fe43b48d21190a164c05181e901d6) (ReplayFast.packedGroup 6 0xf2c16a831500021f52127c3f50cfe0efc2dc824f01ba0dfa1fac5b901b60dfe0da830d0c010a7633f8c56822f02dc82e85b9022e4c6205bc29d07c616e49ba81c1016e172c07f40b7853a19fc05b84f5082211c498840b7853a0efc1f186850cfe1a0c33b85b907760e8c1bf85e30c1a200431c930f016e14dc43684fa86ff19fc1f185b90382111c2248617107e17a4107853716e10a76341829d0bd2178c224429d87a20ebc34283a30cfe19dc2dc81c107c60dfc14e83f510010a760e085b90cee19fc34283af07a20e8c1f1837f053a0fd640483c0853b0a741f1c30d24290f462dc830d0522004455385b9061a0a341e8820f0cfe19dc6af82c103ff0c540ff43d187c616e41e843f39cda3ed47dc8dfd06fa3ec21f1c5b909ea19fc0e086d487a313d40e087b707810ebe18683ae879b21a469d43cb894e078a1d7c3170b720a4418a81f886ff1edc1c18d2c86f30efc009880884d3092c134880c86ef086c41c822286c33c4414c8e4e853b111c30b820e805f00bc333427b805e412213bc02f097908f601787ba843f00bc3dc420f8cfe19dc20941ff8b3e087a0f5c03b007a39020c4cf37210d06061d687ea82df1e8c15a8b4682a322842f28f20829b24540a687af02a205ae4b78165862e054e08d80ca82a31fec065830b030a257a0a6c6c102c904561f681612791033e1d086cb0bc60efc0098640809f07840634045821a3d9a019c16b02dd00be067802f006601141cd8cac808b033c019818919b100ce022818100660dac6224033808a00cc0c0829f06d6329a022c14d008a30c4019829f193100ce0c08033009e053431c8045198230c40a98cbd022a32d41fa87910e32345208ac153006616dc203842912562c441f18019022a44a45ef8360808b0114017404f83020544019863902a60624689804f041e33ea027cc45009e1b6c3ae8d6283130dac0c0c033093a126c0c081eb03122fac5eb815317de0ff492f87590eba1e243d2804f090a2fa4332840724b106260c481fe841f101c4aa41ff83fe033c0198cd1199e18e437b41ff819e00bc0c48c3501fa462c1cf8c5919aa31f41fa878f0de107ae067802f03d62f7490e8c9c83d707ac14f8bd683d7033c0c4829f1869062690e802e8303033c0178033029a0604907921d195906060a6802f006607ac5f0417b9c2e1c2a0a8c36b1a0d0536017839b1971033e01780cf074206040ff40cf805e054407e81890302053465880cf02f50536017815101fa06241b28ced24c61dd43b28b25029905460a88181047907fe26f8cc483130e4c0174181873600ba022c045154e00ca0bdcb2518aa00bc660836917a62f820a9c39f005d05461b3836517e50536632918b188a0a7c653404f87ee0f32017c151093a126c017814d154a047450d402f893a126c0a8814d154a00bc0a98167093a126c250815117420eb4027838f19aa0d946894153893a126c0a68151154a00bc0b38bad00661a5c3488153030215040bd87d30d061f3c3388bc48303127424d814d02a22a940178167175a013c19e80330b8e1a5c3488153176605ec5e2910d0fa505ee24e849b02a212845d0802f009e00e434e817b03121a441dd83b9130e2f0447b859910d2139461c4153809e00bc01984e10ed233942078ce882a3013c01985c70d2e12840c0817b03121a4424d815308de0e3c244848d02a245440ff8b9b176a2e4c1dd83b912fe2ec433787f70fde1fd437a874b0fae0bcc11288ef0d4a2434901836b01e507fe091815102a612241c7814d005e013c01c849b152e09dc1fb8ce282a3054c1c7814d093e126c1e181ff02a22a820ffc03302a61234244838f08de00bc02780390b8e1a7434b817b03121a4424d81230f6a2ed41dd83b912fe2ec447b88690cde1fd43eb8c3909ca1da4270859882a707fc2c6814d009e00bc250849d093e126c1dc8a8d167e158c0a9827b041e42f44f7875909761e241e5816719ed083e250849b029a07fc1dc820e84f707fc25083b90936053454681230f69083e0918a8c840f13c433e8557110d07fe0ff80eb029a128424d83bb151a2cfc502820702a6083c18a8ba6841f128424d814d151a205c017804f00720cf401985c7023a1ed45cd90bd0cc210543b08b8f087e1bb45d2923902ce40da103c4a1093605341dd8a8d140a03ac017804f00720e4404d8173014e047437387b50f82493c13d41ff809e0cf4019849f09360f041c083a309e207fc5a8867908ca16dc1e986830bd615ac30586cd0a6107fe1e0804f067a0e041d18569155e00cc10383ed0ab607fa103d25b27c216d423241ff809e00bc434837682a700bc0b38d16829b05341ce81ff02a64cea0ffc49d093623520a6c161009e127424f849b029a0e3c2478495177a2eb41fb815182a200bc027803904ee33b467181ff25a10546017804f007209dc672414d841e0eec1dc804f067a1274348849b24fa0e8c1d68381040e2f044c3814d21ca44e45e18b870a32414c50d414d893a083c1dd849b0702261c1dc8bc1040e0eb41d7927d02c200bc02780390066171c34e869b0d2e0604348933b029a05445cb829d1786146431287e10fce1d2c3eb82f30ffa1c242938226853b182c31a843f11b210f2107c20f093a126c2508ba102a60e3c99d420f893a126c2508ba102a6205c027833d0066124424784670746)) (q (ReplayFast.packedGroup 6 0x2b407f8943158e16340d790c5026a05ac34a864f0ca22b3456286c9033a150495b80d10ea905ae09a831d02ba02b407f8943158e447c3d5874b0b1a06bc86286bf262e087c2c785910ae61c7c8528abf052e0bbc477413582ba02b407f8943158e447c3d5874b0f5e1f8c2c681af218a4c5c00086930b4204d40a180cb062e2b342e983e3256e1974314413581fe05742c680ad218a17fc55d86930bee250c563911f0f5a1f3c3d787e30f5606bc35f9387062e2b342e9866d04ee4adc165862881ff02b40ae8271122a0574056827102d602b40ae827112d21634862851b05be3a3a056c0ad04a205742c6865d0ab62b2c56389ab159a1ca42e981e1256e19aa056c2cb02ba00040ed9347015a072469980ff04da2c6458e81ad0a364cbc58682b50cd604d42e385d7162a2984445903b080a209207fc00103b602b40e4815d268e0b2c5658ac7265e2aec15a815d158e4d1c565858d0e521ebc3f182110c5902b60ae800103b64d1c19282cb036a163440284c715962b1c0d68211259e4c8c09a87af0f5617dc34985ff15861f8c3a5877f08262aec9c481391b3e09fc63780ad157a3ce484980ff18ce11241a382f1158a0f7445741e18f5a1f3c3d787e30236131446440ad864a0b2c09a80ad0c562b0c55d85f72712093c21e41db88aa44c406d88cb05d105760ae8ac91356078455d8129077e250c56381db159a0794165889c83cb057456489ab1ce6054a0edc31703b6032a0f0c15d159226ac1df894303561b3c00081db01960c5c0d9830b159a426c55e8acb0c9e174c563935507c5076e9b7815d812e05740ed8b6505b60c2c065830d16ce1a3c5af41db812e076c174855a83b70c3436780a30002169c0ed82aa82bb057406581e1000239cc04b82e9062e076c9a841e182ba032c0d98317012e2d945b3855503c2274c0f28b5f01be11bc239877b16b107964b5809716ca0b2c05089ed16bd078605e80a30596025c5b28b5f13a60c5c5b3833310561f7c5a541dd868e1e0a0aec28502c20c6c0008d5c80bb20140f480a3055607a4366832300ba057404b87a280bb419458b805c82bb07a481c80a3012e18e440740978d9a07a40518097100a05740ee81e5055640e419181e122120eec98b41e180b20c3414188ef03c236a45bc9042850714fc75a82ff00b907960ee80010d9a183447c82e3279620041078803069d07760f480a303ba0b8c95a41dd812e07a4402805903ba0c5436684a706122bba0eec1e9100a025c02c80a303ca34047e0801700320aac1c08de282bb0ee404b411583c2201204bc1dd0d9a07a404b88c7100a4ec42d3910303c2078c2bc803310ce4f2a07bc0f7053e22b207bd2a51a7d025e1e0880501ee0b8c04b81e9014606d405f8c4681ef1b347e340978d9a3f1c0f480a3102207a41e086cd0646028c1718c4701ee4bbc1cd80cb022a025c30586070e3a18cc31883eb0999025e19180a3188e00042098097023605720eec1e907ea2b640ee90ab05050fd60f480a32569077656c81e903ba225c8ca43e59eba188c7ac43e3911a1af452843758aca155c2514351814635d2195c4ef011a11e2181c03909ce1c5c38986eb0ebe1b7c1a887a90906153216ac94b078107d61dd850683171f440324131817a1f7a067c29f05463aa205ac42d0885017e4058a4a80670e8405a86cb00be4ec41cd80330fd502d61df832b10e5017e05a80c3073e0e6c019805f019e0e8436585a7077e004c27b8809025e04c42e18085178d04c61ba849880bf0efc00983a1118e0e7c79b86cb0b4e15e411d9201016a030c0628393073600cc41e805f0c723f9c0a585c12486119405d8ff680bf017c1df92f8819f0efc17392f880bf0efc00983a1118e1b2c2d38579107a0e7c79b823b27e603141cd803300be1e1440282190c8e18e47fb405f877e004c1d088c70d96169c2bc883d073e3cdc11d80b5018603141cd80330262017c0c582ab0432046414f87c680bf18e4051814a80b718fc606860d208500ce1fa80330c720e6c1cf83b907fe016c02f83bf171a40bc0678429087e0c641818811043a26d408d8a36819f0ee41d086cb03e900ce1f283b9019e0ffc02f83e31d6600cc1cd839f07720f8c81780cf077e2e3416a821d04322aa21f1c6cb07c60efc1d080130bce1b521ffc3a10d960fee8f185a687eb0ee4817839b077e2e3406343e587723dc21f1c8a30b6e15f438143d180a20eda0a6c14d12b90dfe14f8df8861f3a844348fe08573007c228429d92da25740a68968849f16743f941ff99b611220e0c2a31ccd067e1f286e7244504ee51188b2812720dc04941178d621daa05bcd311b6235146df837d1b75021e0e08e2901f204044138600803f19dc3418685010e067c18b93c9016e19dc34180870cfe178c1f18801003e092205bc6770d061a14043819f016e0c5c05f93c8816f1a0c34283af010e178c33f867707c6200400f8317033e02da00fc5b905ee2fd400f868a816f09249e4408787c6021c10782c1057202dc0ff4087822e02dc33f86830cee16e40e0824f07a2021c2f887b7053a211c09d40878d060f441d780b70b724dd434285e907ce021c18785b90522007c3f683a2861f0c3c17b800105d60f9c7a688f50da50a7605b8822849f045c05b867f077e16e433b829d07ea093c2f4830d03821edc148801916da) (q (ReplayFast.packedGroup 6 0x4d605480b300160294189924705c20c4c08d830914ed043e5818b770a3a01d41368d74815302cc0058315014a0c4c05440d980160c4c05283bf144102ce059800b017e02940da91ed01460b8c6238811137502ce00580bf064a0eec05283bf01660b8405180d321162b6406b80d9137502ce184831513d50296059811b0596002c18a807d0166043c0a180bf03520efc9ae8a2b14521464967931d214a1eac34985410149043e16583150612046c4ff868f140102ce0058315077e01f457082cb01660c241898a871506266454280dd21d6143a06ec5d319dd02ce00580bf05d601f40058315077e0b2c18980b3134e26a44d281850ba614644cb862905c21f9c05182fd0fae422c2458994816701f40058313062a0efc57081ad01662adc55a8891259e29f43d882e10fae028c5218aab211629b2059c1ad00fa002c1898315077e2b8416580dd15664b3c3d887d7021e171c09a82e1016629ec031938c826b0efc55980a311ba2904845909714d5043e0d692cf0f561d2c32782cb217e0f8c2a08249044a4e4c179828102fa29ec89382e11615037618983bf059606142e9866b0a3223741708a7881b309244088ddf14dd01f600583090d9a0b8c8f680a3036a02fc84490012116037406c80d7021e2b6405c824911e2377c8ae8cb707b1002e1df800b23da0b8c02e89ab15922aec56386c3035a046c065831706162af4444807c80170b2c005806301460b8409a813f034a22942e989d5271a2cba0d2c317061a032c1df811b07a104fe1df8b6113a22d7c5958c7f0d7e174c269813f16c504d61df813516c227445af8b2b18fe1afc15684d3027f0c5c0d2813e826b04d418683bf021a0f4652489d2869f11248124135877e0ab44e889d313aa27144eb88910d1e04d44e342ad877e04345b189cb061622fa086c10d269a2d92086cd3514a62cb2005c3bf05960fcc1fa82e1069e02cc10e85c70392043400583d1055a07ac3358b5e855b0ab41e8c9d113aa271431485ff0fc212cc38f42ad877e07ac35f866b23a907ae5b08b2f0b5e143c094811b0f5e032c3a282ad05020c2c59e400b83920efc63f8aad035a07ac00592cf0a321ebc5978745025216520f5c3bf155a31fc0f591cd0017002c5b241eb889210446e48118821b0b2c1f983f5043a02cc1ff810d1b920f42086c3f305960fd405983ff043a04346b883691b923cd2086c0b305c2111c22484070822107c1f681eb1a121c3c3c48869036a35ac7938369021a3c8c784842b01b627721ffce4d1e9e112420883ed09950fd603683dc87e70efc0f4881100da08441f5c2e9056a432a1efd2e1260d0f761df8ac713562b2c57b8ac887a334ec1b48e42869f02cc17383bf089d0ce656d80848657251428c888e859b13a4166431d80ae0f42070c0e113f9055e0ab886a85af13d443a41ed8a0a162a0f0c0a323da028c03c807b01024a242248447110a032c18d811b0d3e27444ea89d711fa492a0e2c1b510420c2c6338862824f018c8858127023638a441080ca81030c746c880810732028c0f481e0810307b47368fa11f6e02047dc8f19038a42ec1b285bf1f561c4c85686df0d663ec2040c08105ae07b40f48fa11cda0e846fe8391073a3ec41958fb485af01b478c40819cda3c6404080eb017e3edc0e28dfd09c61ba43ab8ee30e26026c39b90bb04f9020678c8081073207141ce8fa105ae0ff47da40819cda02047d08fb91e3207142df87130dbe07b47db834f1d2e0ce20f6c21b063a028c6c84081863a36440f081e9010207b21a7c1e10b550cae19588490b550c7618e8fb6867342b47d8431d863a3ee426e8f1906d60ce47d08fb1073603446fe431d8a820c7483f433986d6421218ec3991f710be67d482a51ccd07be0f788ec85e3295c1e042ef807a00ec99542b3835a1b0425887af0f2a454c37e85fd227e0da499142b192b625a432c896a852f274c48a89c319d62742149cded241e37c41528dca85071c649b54109821234da13bc2f90c01093e501841281ff03fc7e2421f836221fa103c6790cfa228c10341e5917a23045a441e187360e5c1c683f283b701b45ff419f8406138c290419d936626b44db86d1135d03ce06680f3223645f20b5c4e90add057601a8167033d03fe1528e7081a300b442140ad8cfe228a036c0ad012e2b1c05680970d9a05742c6800100da2aec5e5909b2796200498b8191036609fc17d826501962af411282b280db02b404b89ab01a202b404b89ab00da06b40ae86c3157a059403ecac517a2451489d406d815a025c4d581ad014605740368ac300fa00c416582e315764c7c3a388b9157a0346185815280fb02b404b89ab0d9a01f4319880302a501f60568097135601b456181ad0d9a05740008413211e195c3248abd159a01f424080cb0366200c84d82cb259e0ce455d407d863a02b404b89ab035a0574361911110fa1eac2c7821f26ba181406586ff157501b605680970d9a0004305908f0cae2af4566806d087e4264560406d82ba02b404b89ab035a4b3c3d787450dfa1eac000860b0cae2b342c6807d0d9a423c55e84130cb61924051803107be0b2c1718293157604a4140938d1cba01b47c58b230562476c03484e90c063bd2056c0ff01a22af4056830d159902b607f80d1157a05740568ac70b1a431432e868f026b0c2c06540d182ba) (ReplayFast.packedGroup 6 0x4c0494335877215fc10e42f3914a032c45f868f222d0bb61708142851f079480e4277875a0e8a0e9c277051d043e03b89d481b70b2c03e80da81530b840544021801a074a007c00f004100f601e810e804b009430842bf8146353a06ac0d504310ace3578cca83e307c452a42b18e220a5450542a992062012140cfd907fa405211ac5d51bcd07ae5818acb03d629041848ae927ce0c54565421580fa0942108c0590f0d07ae1898aca834b069403e8085062601b46a741a5842207ac0d2421180fa0214108806d06120c5418981eb1b7a0bf408d8ea2842301f410841eba6c2237408d81ea842302146b88f4f050207ac28c8e9483d714644df41a5814606946ba806d062a07ac10a83ed1a8e4c5442c88691b4106960d2821105510696158807d050208d40d242b180fa3a5403e82810d7e0b2c15886990c561fa43d987290e550ac603e828100fa4dc4165807112a619ac3a985d300da0c544ac41a585d20c8c192807d122626fc4d681a51376335c03682ad86120c5418982fc834b1afc16586990d2a15cc31589b30fc223bc3c38cfd0e96089417f81a5230226c211ac07d046a0a04156891319d626ea156c07d046a0b2c038895705520c54189895912521a3c4a942a980fa4eba140cd11137908d603e828104da08d2140c3eb100908d61358075124508561748805056a028c6c182991a8d0846189831500ea01cc03e82cb124e2494488868f124107ae0518313062a08440f5807d123a214c091812100e62642108c883024623720f5c5ef00fa35d46e391af15e903c61e380f083c301f498841cd91c241520e5c4f508e107162a8861283630dac78741a99c8234ec1b58e4c834b0aec485417da2d6134483d41698486201a0b2c24b04e905364ba8d8281b30b2c06c4143973e02a4975814d04de270c3f88b0c827f40841528e9c82630e0c1db4129a3da028a093c0f90202167c0898b6b1c520afc5f8411185ce028a070c01301c20f02087c03b006a374207dc017001a03ec26a93490d4d02be35e81ad00ee043c08d810d01960444057812726fa04a4170895b056225ac04085190a1e25b43d688f90f9e0c2c09f412780ee1af4087811b01960444057810d1286049c171896d0ba6147c3354127a75e1af40868943024e13ec0e48e7312d6143c28e8b910f5d049e9d786bd25ba2592057cbcb0a1e1ebc390807d01020efc22384fb039202bc108821507b902be03e86172386075c093830b015d0446087811b01961af408883bf00fa020428787af0fc604d419a80a9089203745978131271904d603e91488223043c03b86bd021a05344ae896d00ee1af4087810d0242258c08d80cb0a1e4e343d793af0e8a0b9c040830b087e257c45c8964821f0b3c16c810f1576050c41a410f826a0b2c16e82d9021e044435e81ad0236032c0b291ed163a0c2c1dd8b4310c62d520b2c2cb0236032c35e850f0f5a1f3c16e82d9021e04440d6896d12b60c2c67c88f9027f257c2e390990c9e258c3378495087e101c239896512ce23ec548838112c104d616e82d9021e2b2c5e5894282234df456591491285043e16c86bd00ee47c408d87ab0f62032c3a586f314b205fc0668295061647dc55e937d161d043643c91f080ef044403b85d305ba294c0d681350d720594036810f029a01c48f8810d07561eb445886930f9e1504336410f8ee6032c16e82e102520204401844708921a8495680df08e62d6203bc13502220b742e986b902ca01b44b481ab00e201dc0d18b2b16a2185c09c811b0196043c58c812911bd043e036810f25fd04d60a983bf02220b740b2806d026a2d7c19981ad056602a41d58b530bee04e403e830b03ae0714057c76f10c60ecc057413582220b742e9816514a601f418580811396111c1dd886282230594036813516ca2d8435d813f165e4df41708b2712da315c35181d70236032c1858111167a42645a64111919e044209fcb61119e0aa409082cf023602cc5a6813f0195059603681439032054a098c0630261044603680bd0222125405e81b10182087a09fc06d017a049c3ef413582a60efc4b6806d0cca2d843078287165e04a61708e72821f04140009351020a0294087896d00da0b2c17089d5165e04a45b091590ac2183a087c06d020a0b2c05282e111621504087814d0d8247c43d787ad0fc61f3c26285611149043e03682e1059602944b48b2b0bfe27441d38d570e020a043f48b3918a60c3445241058596029403682e701b70b8406cc0a90166146406c89691656072c4e840d9829a47042ff89c51d1e059459840b392da2d8459789d50b5e0a1a054cb5f020a2d92052c07d0166029400082ec814b02940008455039201b43cf83bf0152036403e93110d6e01b441a81eb0e7a475206cc0a90002115403683bf039a0364087879d0bea2ab4036800101b61e7c0da8113106a1e6a087c0a5015227542ff83bf13a6275c35d806d000211540e4879f2116028441a8185138e0c2c065816913a1036605489d513ae02940009131046a173a059c22300d902a68f6806c814b0004036879f014a47b459740a5800201b43cf8455014a422c4e2811b017a032a052c61b106a1e7412881e080fb01f409a80a30152036405980a500160c5405f80d32116035c56c810f049223c42e98519232648fc8078f5b205a3ab46e388651c41))))) (q (q (q (ReplayFast.packedGroup 6 0x3e408093110d4209fe1dd83a3013a108401486ad151509f610a81b90392091443d879d025217bc1f68301014601e40f480fd077e03ac12481d703ea334c0f3883f088e0c3c32583f3239a383c3748f00826f04dc122c07d0b3d04de3ce821502520c041dd92db0bde103c0e481b9077e0204377813703ae083e14f91cc826f085409485ef081e072407e840906020eec3ce93110d4604dc05181e903720fb418792db0dde00f4244849500f603ac1248127041e420c044905704fa1ce4375875f014e1ea4703420f877e415c1fa41ef9bd2382c2c98e0c839b3cbc72081091bd10726094821509e20e4405180092512026c0dc807900f603f42f78301247e466c1ce85b707760d7c4168447032a29ca0dcc07d09ea028c03d80fd00f20e5c080928910fe4a1c1c68fff241e0e641df812908a230cc4a284ae83070cc40dc415d866e39c20a3c29f1c01041603682e7020904fe085815c825720a410740a9827e2674054800b028e07340c18a930256447c3d786fd084e28dc88f87ab0e5a1b0c4ce81c9050e29c20e4d37d218e1a940e4857504de09520e6c1cd1339051e054899d028e073608d8a96828f04fc4ce80a9028e0c3418480af169d051e00586c3133a060c53f81cd153a01c48f882870f5e1eac3d88a710eda1d2c37982e30ede41bc1a3827f06de0db48fb851302fe051c46680ee839b0c5406541838236267209fc99d16fe02a60d980a9027e06cc18991eb158104fe0058097133a0c5c21a83131692453c08640a99032426c02e894c8017075c0058a99062a2ee45d8830926ba2e52005cbb100160c4c054400b94220c5c5dc86bd00162604287807103061eac3d882950e961bcc1858a5907a22e5206cc07105ba060a005ca1100fa45245db8449027d002606c8561001603642d285a305ce38bc1cc81cd042e002c17380d90b460e740ba8449088e0024286841a839b002c170839901b2168c2d282e71c5e08741ce817507721124223902f08360f5c0e641dba0620c1a06cc07d15b2002c17382e101b106c605e807900f6087a005cad90146076c005806d078207bc1c88059051e23bc29a80130b12091415a83990352283c2b88fd5053606c2147c06d03de0e646998a8e83df076c0058ad9100a0a2416581ef05c62b1c4d593af1ff507be0ed81a5900a06920f2c05d05d1076e2b1806d0732076c97d8a8e83b7158c4028561078d069e02b8b4080170efc56e800a82f7069c3918eb882eb034c0ba82e701460e6455781da82eb045c2b086cf073a0e842d18e2f02f606cc185817518de1daa0bdc1170ac2034c2b1817b059601b417082f282f7045c2b08391073a0e642ae8563105a3d3432a831a822f0e6408b868301a6045c2b4807d020a0c341e086c9064605ec17081e50f0e0ed43b541e5842e2ffa0bdc0a30b520692082c06d020a0bb208bc39d01a60e64557811707421ef425282f4822f034c56c80d30f7a0e6423040d381a615a42b285570d060944364867b002612ac10d84a7168e1364000811681a70abc06983b901d3079415792890446120c23880d3094a4c2c2b58c1d0a6623bc1dd831d01d206442338855244e079c193859681d3079411182af01a611c4241930b0ad614cc18e83bb183a23bc252847b25120e7419486a30b82215403f81e7008605ec0cb819b01d20e248f9843b057220545f18d4d051d05ee1dd8c1d094a119c0bd81ef26ea06820f2c4ab055e034c1dd80130ab2159c2b183dd03ca156c24542af897e132426783dd055e1074255856301461214155848b851218ec0f544858ac60eec0f244678f6e28320f2c0a303ca090c2ad88ef027e437a157c4711ffa12fc1c8839925760634739839d08f60abc233441d8956158c255831307824524184855b03d60bf409fc2dd0101034e09f83990956158c1e080a301a6234c0a541e5855607aa09fc39108f60e7409f84711c6a070c44c413f88e212141118483251204fc89990d913b104fe10d805500fe010c20e81e5027d1216944848308e2088c128807b00f20e641df8ffd0ad614cc1dd835f073a20ec7fb88fd110a0792241c47108ad11ee23d84f10c8511ee8f581912292004c366822307ba14cc29785530a62389c26b44718ab2159c2388479a292004c1ee447187320e7418985670ad220b485c87d9010204fc4ce82dd1535119e41690b9017604fa1eec6cd07b9036e06d806c88cb0d94746445b9cc20d9472b414d829a0d9c1b58f72876f0e4c1db445580be113e1898317078d10b66b382991a750a260eb8289062628fa144c1d705122c24580935d06122b9a144c31503ad08fe2688289047d1056907822288031b3477643ffa5da058a1facb8b01010fce2c980c087b701fc18e83c0866713a44bd424781360efc075854122920c54184831303d6091c17e8b070a320b747378ee51bfe0e6465486e8848b13c4122856a850b111c04041d793a6054c5af80af07e503065af80a993a602a414280cb062e2d9c69c806d066620640d9880316ca0c2c35186a101be2cec239818516b22cb4890872707b6075c060802881530a14065806d103202a21f9c31716cd0ac650582a305610fae57681fc87bb20cc32243d9925228bc51c8a310c3a28d21e8c17f23ed0f1e5668ac7015e26aa1d5c2cb02190e9e6f884011bd10e060f9829f023108f63f1823c8127) (ReplayFast.packedGroup 6 0x19aa015c2b713b9000e050807d00560c2405a806901363a6c98886a3036a000c0819001026a029c0a58b89008e207a034c31304a206d4001900125be319c8458103016204d41df80eb068e40bc0fd88d30442277c54084c909f20a240f582fd035a297c8b280a500d23b941268ec2816b01f40da80030142400496f8c67014e02f481781fb0442277c50a402b80fa000c0509001036a4b7c63380b5044240bc04d80a7185a06d400180a120024b7c633807d016a088481788d126221a8c0818135014e03ac0f985d1029620d42238b89058a218c2cd881f12120bac01582290b9102f600180a70fd502d612880b1078d02860508135017e0e7c1c980bd00fa078412886a126e6032c08d89fa816301f42ad409b816a02c4069809b00120efc669914904a2277c18480e90df6111a05ac0b101a6026c00480a7000607cc15480b481a7000c004822301a600248a4865c81a7000c004806d014e285205ac009048d02c600480b0814f0e6c001908b01a602d41cd83990776000c03e825122920c242238fcb014e218c59a82b081a702d41cd83bb00060efc03e8fc704a2422c8a490010d463f2c0b18b47085601b2068c44b1b3a212c23a8a42816b01f404080b113be0eec1cd839900060efc0da8fc721164b7c80081030d46035c163822301ea462482f40b18006088a053c0b101ae4222052c5190a3a07aa04fc019026610da04cc7e51d3d022e2c98288811345cc2094087847e08cc148407b8c3e1884311827a80f3002410d402f85ce0b84452402789ba0342007cead08ca3a0a001c0a323da003c03e8309077604dc0018447005e0f841584003801e01f400180fd004d00be0fd80a300f244e483781390192021a013c0d30491003e1df808901820294051807d077604dc07e806301d609440f086b701161464007837307220e343cb8027005e275c4e189c90aea1d3c3c08349226a032c1a389cd0fd20c2c3b7883501b900be0f4850f035a02643d787ab22ca1f8c0178077168900be197877f0b1e14641a5917d0752227c58f8273030e150c017870d0e65009e044807d04a2009a007c08900fa0944007802796c601dc4e8400f814601f494481e10d42029c1df80890182018c080808b0a321a8c12880a50776000c03d80fd01f2009c4eb89c31392271c327878106920d1c4e681951d7a10f4007809f0786273c0a280ca804f028c03e928903c21a84053808901160efc06080a50776009c04c40a78006028c07e80f90202209c0aa885e813306b428c85110792071a013c3bf01120304031807d03c21adc04585190a1e1ebc3b68371067a06b48b2834711fe0eec00180fd0a820e8c23780a7019602645998b210692009c59b40a780fa094409b849507be0d3a04cc0eb0ea204740b991aa811709440878b68811301f4128808916d227540578b608113078435080a304a2000c09b81e901fa03ac11a80890a323b6478e808b01320f940848e4c8133028c944807900f60e741c88f55036232ac47e4089877e075a001c21503820efc05a80c1014a000c0538101014606fc07c86ad0bea0264044838d072e026c03c807b01fa08e480f8cab10fe23f205ac1bf0006029c051810101f21ab42fa838d01fa056404c80890fe604dc3b540a78382000c1c68397013606fc09b80a300f201ec1df8fff014e01f412880b506260fe420c800b0176407a05ac07d014e070404d83bf0182083c04040a780fa028c03d810101f20eec1168137014e111c9338cc30561029e001838d01fa07bc1cb81bf014601e403d821f1ffe04dc21f81270561022620280b48007026c09b80a300f201ec0f480fd01f2040407581b9071e06f400180891e4a02340e640898006051c04d83bf018205e4051815b020203e407e80a300f601e409b81b9071e051c05281bd01361e5c0df81e901d604a422388b50ffe02240fa4003837a051c051807b026e026c3cb81bf01d600e40e080a50006072419f87610dda029c0448237104e38a43ff91ed088d0726051800302b70fb40e44003828e0efc0e080c1037a00e408080f901fa028c03d8079026e06e41c7809b0f2e07a4075800302b6022405386eb0e2e16fc8e6415b837e00a435687068007029401c81bf01d60cfc3b086ed014e000c0448161005214f43568fd102b6085424b422d97f61b8a0e0c13700fa2d1a0dec1bd0382051c04d80fd077e08b470d83f31c3108b60de83ed03df028c0e4d1ed0891070609b80fd074d06f60a3809b014607a407e83bf03ae070443481ee828f026c0de81c9028d07d601e80a70dda1bac3b087cd0e2e23148198e7f1cee3a5c74041c19bae37642c98dca828f040404481370f2e028c0f480fd01d601f48f5814707da112446b8e0f0212326a0a3c03d0382029c0fa81471bb507d60fa88690546373a0fac2a31bf1070601e86ed0dd61d8438b88c52066070474141c980fa07d20dec1bd1bbe040407c81bf014601ec03c80290d5a06f41dd81c90d4608b43719017252508b608080f9037e028c03d80790052044c09b88248393040407c80a300f601e409b81bf0052044c1dd8cb7104906f60518137013613dc0df807900f603e4080822d087200a408986ad0b8a07820dcc3bb013606fc1d1827f013a108432d845f0cbe291c27b8438826f09f4122879d037a04dc10a81c90372028c03c807b01fa)) (q (ReplayFast.packedGroup 6 0x28c0a584f5025e01b414e822f08f10cee051833f00da211419d847909ea052a19dc33f0c6a04bc3c38fc684cf1a84355837f0676099a1bfc12f041e01b4189806d11de08bc115833f0b6a0dfc33190c1025e025c02f8c1505e10dfe18a806c86eb0a2c146801924f10cfe430806d06121b3447c88e3056109763e1825d11c504be03683130d9601142d38375025e15f404b93f308aa23e421f819d833a046c19f4375808a1b2c2d38579118e08dc04b8454822b011446393f302290dc6150914c82630714116813086db48341d1435f84b220721adcc8b07e6226a1a9ca4d26d50d3e9418b28853b23bc107401380261e32094c0130251049e00981268007000c14e4011800600421a5c00315d504ae009812a8673000c19c40878026021a082c00302090d260018bbe82f7000c0bd40a9800602a219fc00307b10cde00183da8667000c1ff432f80064baa18ec003173d050e0018142861f000c75140e180060382059c00301650a5e0018296840f004c10342d580060b52178c00305e10c1e00983748607000c50642f580062fb2047c003011d08ee009823a85e7000c49c42ed80064a9a175c00310e50b7e009873a8593004c28a42c78026194a15fc003057d0b160098896856f000c61042af800622a20a7c003029d0aa60018bce8543000c2e0429b8006437a148c003114d0a3e0018704850f004c558427f80061c8a13ec0131a5909ee0098bba84e7000c4c64251802632ca126c0131439091e0098a88848b004c426423f8026210211cc003275d08de009883c846b000c2d64233802620ca118c003130908b600987b68453000c9b8421f800625e210ac00320cd083e00183c083ff000c491407f800601fa014c013005107ee001894283f3000c49441f58006258a0f7c00312dd0786001896883ab000c48a41cd800625b20e5c00312bd07260018948838f000c48d41c5802613620e1c00312590706001895a837f000c4b841bd8006249a0dcc003126906de0018982836b000c4c441b18006254a0d6c003122d069e0018972833f000c4b24195800624820c4c003123d061e001891882f3000c4ac4173800624f20afc00312610576001891082b7000c4974159800624fa0aac0031275053600189368293000c499414780062502009c003002503460688aff10962bf205fc045017d051664f829f02b905061cd86ee826f3d547968e4d1eb23b646f783030b7d04d631c821a825316042c2917a824f1edc03285b70bbe1dc208ec4fb06a6111a087c3ed27c2309a084c0452411040e476821a8127000c976408589ea10442f8401b862a011400d83bf00260c5c9c5857b0af217849e4401b808a3cdc8438397008a021418a830d0d1a4e2c2ec8f37210e1b1c9d880170cca438c1c78093109e01142c68f291ea23cfc76b852d0035024e18b849308922b8c02e80f9270d021602283150d8e4ec40228c251e6e421c064839709261124011884f1339005e1cf80450312024c1df80850cee01141df83af0206284c04986c70736031c1e59043001a005c9009082820704241cd81028213024c8694103812600cc50983b9077e0ebc1748c4b0232040614c810081270114049938a820305347b48f6306d235ea049c03307720efc00980452782281c1cd8a45205e2a8c10e4011802200640fc8133012503f61dc86cf088e04e430b8449077e0214022868d02020c8c07e935100da15ec184810318960b24896815e820701141ad87f307f6106c00c83c48203111c20f81fb20de166c896855f012a07cc2e1931901aa268416f888e81fb011434686cf0c2e0efc04283231e6e1fac483842918961cc49ba40fb808a480207cc2e701e30324111405987220162075c0fb192503a6046810b233e4932069c045184903261df80850b82004c0228f3724020324365928527e648240198c25118e15e441e84431ce6034c9e440c9877e021410d80550672011479b80130d1a4aec45886cf26a2063c1dc837721f21bbc06488130da9034e1bb915520dd02fe9008644816b13d415c40918822072a03cc63905ad01160ba80b50ac602fc1cc83a1077e00f400480a304360e741c881e90b4a168c03c858d0aba15842a980d309f207545ec80e901d639f440d8fc91dd63f947048fa3036e14b40488a1f09c6067c38782a10c361f043c48c09038a427c91289f305720fb47eb80f1008903ae0758f9d01f23812075c0eb06fe3742075c0eb192203e657c87dc81d7059c0f480cb0ade2be465440e99e1a366c79281410dae3902069c5a50b460efc00980090aba22640e18c2b03fd02fe1ce80a30742034c05f40d79a5e0a7c77340d383d201e400485611ce6032c23f80d310d20d940b38dd281a7032c23f8869128d02fe00480791ca602fc1b2829f1d4902fe00480791ca60a7c74340b58ac6002411180b4812b052404a836b279902d60368399016902f633a84a6816b1fac03cc07901460ee40048399205e031a058c413085e069a03cd2fb00f1029e73080a707323952053c0a70ad2002471e806d0002193422d821b145a23b2053c0a700120ac2053c3a11b9a0e4472c83991caa0e7427880091c7a0dac22d8d3d0a2e397410d8901213e397c72d8e79027d02868328688813713b4199407d966a0924118925080d3110404040478e521eb43e787af0fc60b742e984c50b26) (q (ReplayFast.packedGroup 6 0x22a097c3a5075a49ac6c6408b9b2a35a44028221011504ae6958d3f1b1200e46ca82ab1a121c3c3e081f3215a40bc93a8d8c81f341bc9e5844681eb03e42f74013826204bc009831501e9004e31880130256083a097c12f02632a7c2ee85e3045a0de4107412f82220bac00985e30bba17945e68233002a1a14107838306d9004e2ee85e30025049e27a84110be5004e0228012823b011445841178a822bc2010c0190041043e022935081cb01149d840e3808a169a06bc0451e6d033e02288c680cb019406a40bd801245aa053c199056101f635482b280f7092412e807c80b34bec10e40478f7e0c6200ac047001201ec00a805900da086c4768401120205d202cc015008e011402c814709e24c2c33c827902e9005603d8015008e011402c8ffd0766234a00ac175008e01641cc807b0012005410d831f073a3b040228e34802b01ec0238059008a12947fe8399014e0bd400a8857017a0c7c31e40bd808e115a053c047001212ac0238059008a01ec69983991ffa002405190a300da04742dd8a1480f70e6405e8a8f008e01641d08045073a083c03d84a51ffa00240538459060604c42788860814f02f41cc86ef008a083c004821b014e02f42238449107e2d1a05ec045008e0e841ce807b00021164181407b8742011c06580cf017a01ea067c39d0732366c0b38f0c817b011c022806d000247ac0c8830280f7011c02281d701960164004854100f602f4036821b03a20c741578673065d02f6004839901ad01ee022800900f6083c1cc80a704362a3a053cb83008e01640228ffd01c501ee023804500b23ff4004806d0002086c107804517060394181405980120164111804700f6002402c821b0aae159405380550002318436482de814f011c0008045001228ec181407b8012016410d80bd00aa011410780a71706155c2b2807b0cf61a041bb84a704fa07146ad8329031a076c3b78447022d02f605383990fd502ee40781630fd5029e2ab85650012016410d88ed050e011410783b1189d01ee02c80090d8a086c2b28557060e02f416440598012016416286831e410166022804700da1594107807b100a01641288399151e0ec4630918c80f70114023820f051207ac036839907420e441d280090d0e01140528a8f1e3a32047968f551e8237bc1d8808d040e3d6c30487590f820dec294852b00f5011e0ba804709e20024053831508a6310c2f783ed008a0c042f690b11f960c4c067820f0a9e043c05d80e2821f201410d80d10b99038e004924100b1033e0ba804709e20024053831508a6310c2f685b30602427c05d80d50446086c2238d2703cd02ee0b4812e808f002418a8313014e05d40228147041e0e4405d8223055603540238c43042102ee022856707320e441ce820f028e002418a8313014e028c10d80e306120ac43f9923d0632106c0ec800b0d4a091c13780bb036e08c40678fbe81c7029c0ba8b831746038a053c0a7012e028c1cc810f053e06a2087c0091429029e0ba8569008a049c107814d026a00241118155082a07a41ce810f065a42544348295014d055631a85670b72091411681d9054223820a6c127028f00245a341278ace002410d8175008a051c4308901025e07b40ba800923c2063c09341478ace1564004821b02ea01148f0824d03222404181412f808a2e0c10740c3a2ee211a041c0450d19011e03680830486020c061806d01aa08ac14482fd012e07ac08d8a43008e28f2061c68d01a9020e036812f008a092406a812f223206441cd819700da030c1cf8393100e020c04a821901a210cc0ab412f853a03560368313025e006c06a814704d6025c036814d14da29ac18485d30d720b6c4ca8a5d00de06ac0c281a314b6298c79c8a6701be11cc53281dd2259053606a814704d6025c0a6811b13c905360a380d504d6053408d89e6829b035416d868f04d6052608d89e0828f04bc0a38149003606f20a3c0970552035416d814702921a3c0ca41498236051e0978045012e01b40e181590642006c184815d028e057c2e981850c9e056c0aa910f01be06e423782f3077205242bb8161029a1bec79c813907a60e14191903b02ae297c07e83950491058635c85fd047a1b62097c0d500da0c4c18a8291025e05840e1826d02e5058604b827302c209b40ff8773036905860d68773037d04be04b827304e209ac1ae89e30ee631aa06ac06d025e0354131828881ab04bc04b806d00360c4c184874914862644519864f147a025c0f582dd14861ae42e981f9145e443c06f8a3708de212c1dc8a350aee06ec8ab8a3901aa0dcc0ab903a825f04bc03683090036058408d82fc825f01b418a83090522025c0f585d3056e27d41474097825e08bc04b829b023604bc1178097051201b4131c313145e09bc0fc422f845e09a4051826702960b8c131426980da0c4c117863904ce028c19d843f01c63502133c22f05c6098c6b9812f041d098e097903905e908be133833f00da098c2ef85e704d209e43668cf9045d098e1318267067e04bc03683150d9a0ca4759819106fe25dc67c93ce86ff09e42c4933705e90cee04b805e84c7098c051838084c7099c19f837f0c6a0cec1318d0504f70034553426384ce0cfc1bf862f0c6a1e4c13c8583046e09ec27a91a5279508be4bb864504c608bc1194389871a4134107437f867e) (ReplayFast.packedGroup 6 0x43c191830901aa092440280b9246a0bf409c844700590036018800d05c6006c002805d078d00c604186cb0772003417180050626045407180cf08aa15e411f819c801b005c01c801b0d960014041800d2576038c06780bf01a6063c1848579046e110c3b886fb170a013a006ce730d96020c002803b00b60ee400b8039002201142c6804b029e003408c8c2d0ba208e45048032801b001400b803100361b2c5538411001a216c0f1404b802e0aaa01dc017041500e606486cb07723ebc97d80c7008a02fc13d83fa806f07f40ef83ea805b0044022858d1ae23cfc7a88ded1c9200b450484e900de41e2019c06d03f62afc0798ab8805300446fd83691bfd005e00280a2802300140518005010603541cd8bff0736005c0028011031a0e7c1c983b9010606cc06a80d708d61fac6a4902f100a0342008c029006600141748033088e00dc04183b900220e7c1cd8449000a01b43f58033002e00142148c4b08360c041e2830b062100de014839b0066001418982e9073e03f2014c00500520e6c06392fb0fd500a604180d4800b03c401b8005018a03ac02c4005806e01641a482170736011443d839f005200cc00b800503d2163490e84490dde235c7fb8e1300764dac3ed870f048217bc76581f71e0500a601b803301f6011402c8041009601e410a8029243a014c046839b088e10f401c840709ee0de4087408d806e48740a040798542016601b839b066a012e01b8033023900e68ce8446806f020c0028045006e00e40258d7700b2293a025c08d000a012c01c803703d2163403c809506d23ccc5048e42812b35bc5048d3a811b00e401b80051a520da402c8dea80970e340468039006e035c00280450b1a3aec04a837303020e3c6a483630fd62ffc6a8809b0156033c29d86390476012c50783f10d4a19a404e8253173902ae2248447013a43fc801409da0d61f2c375812a813734342148109088d025601c803717fe01141d18039008a001401b8d5106c607a42c6809507da026c1b583cc813707a47928a0903510256046801b230e035c22493530d69023601b822280f300dc02c404b81ae1b2c0614039806e36dc08e4037806e051c01c80c905da014c07d8293009601360888332809700140f480450b1a3d4472484dd257e1c4c36f9069071a3cfa01cc037028e043c1dc8215007200dc0f480450b1a15ec87c88e5117622540988ee71832112429383ed10d23b4a01cc037000a07a4022858d0c361b2c08480e50afa43e44728895059a3b9a01bc10f0af2011410a88f0800f1bd452c400581e200141cd8007008a16340f4804b007201345049029006e001403c84b50136059c91186e705321f047ca924d003e2e1480c4079800e01142c681e9009600e40268a090dae40a2026c04b007200dc003800503d201142c6838d201640343ed8d37201e1c4c36f854b0cca21648044039809601145ae8e1f000a07a42c6838d00723852025cdd7008a3aac003804b009a00142c685251d4a351c4a380352446217437384db022e1f041a2840b249a3a62026c005071a3a42025c007000a01142c68eab1d4a0ee41c68e91011a1494025807918e63ab433485470f961bac4878e4c809701340258e89205e38c203cc005000e251c0228eab071a3a4429283310b1a3a94016885d096e03a474f80791d31001e1cb8005800a0e7c04a80451d56001c0f48124812b001c002801703d2025443483ed073e03d48154095800a001c23b8095073e3a9204ac58d07fa4a341c98e90800f001473f804510f607a400380451fd221ec2c6906907263f4a01cd069000f0a0c3e6400583d201142c68005000e3fa47058fd30a4a306473f4007808a00141d18039000e0fb404a90fb02224eea003c1e910d2001c6eb409587da04442244039808a163400283a303d2087497d8c2d0ba2052c08c8c1924ba149498a83671fe5001e0f480450b1a001c4348eaa800f00e4434928d1d2100161dc81e9008a16341c78135026e0554210853f013a112c04a821710f600f40038e0b1fca39fc7628d371832059c38b84b90dd602ac0028ef5049641ec284400783d2001c752812582ae21a2003c1e9029a00f410b80630596055c43482c313de42f4718894709721d643b0875d119a1c6c37c87a5000a001c0e78487271a04920abc3ed21de4bcc815414d9c3a22dc6eb4095829a0e3c0ab81e9043a4bec08c88b70129055e0f480451b42382c7f280ed10f639fc0b3936282ab4da409b414d871e3cb47aa81e9116e393209bc38f03d201140a38f2d1eaa053410b81371c9a21dc4348a13209e116423f414d871e051c7aa8f2d026a16345ff87eb029a3b64210809d10ee108c32f414d9bde36e42fc41478002043a09ac045071e40a47f481e9116e3aaa098c6ef25b62ffa097c12f01163c547d280151f4e164c7338203195200ec9b5870f0e2e1c4c3b186eb0dbe41c474b83cf09723e7430d8393071e37e47d18167015600140648289043642b47cd820f074a0d5c20f8284825f0ce4045c08b1b121cd469f82ab01163624097839b1a5504be0458d89026236341be812e8263022c1c68d88825f0e5c6c9412b82ce00d4908408b811600546cb408b9a7e04ac6c9833d01160aac43483ef03e6020418f8d8e82570cf41cf812b067a34ac69f80c710e234dc38781f30f8204bc107408b818e)))) (q (q (ReplayFast.packedGroup 6 0x19c18a815280cf0ab44d5405d8136370a02cd11f0f66036a022c045061a0c2458f805900ba011202cc045061202bc58c8309008b022c022806f1386279c18989e126ba2652022c04500b2016e08d80d680b301cc58f404580b201141898b18808b06cc02280f123d6019a02cc08b00b2193c0bd811b14ce070c0338c950d4a447c3d787ab0f621bf43a586f300b610fc53180710ada0a54151811f272647dc1f1852702fe089c077405b94ce0114078806705ce02041678cf914b5016602d80b706264d7402c408b811629741898b0e8117046c4ed40738626046c536406f862a270a033c0670382019c0d3806906261dcc0e1406780ce0c4c58e806f00ce06bc039808b05ba1d32045c313138501ce06c808c80df019c0378313017501be88f87af0fc6146403385d30c520b7418980a080cf019c53580590a32174c4ca82dd0cd5019e9ae8067163a0c245b740678ee601cc02ec309138501160f4804500ea03c2022c05d01e201bc18a83090626011403382d913ce2654039d35d13b5019e36680a301e2022c19182e3100a028c06a83050859011607880d500ce0d4428d804500b21dcc046406780ce1d0c535406f86260524533405d81e2017403981c080bb02dc02e8b1d01e2146c06a835080bb070407880d5014601744e182e300de0b646b440f195a62ae418a8ad701e228bc9ae830915a103c61898ab881db031c6ba40e9849648d2072ca75010101d6039807500d1038e03a8071018208a43a681b081c3025c5ff40d3853235fa067c61b019d032613b801681230dac28040798542006c1e281448037006c07f406b80da0242034c1d500d20c540de4069832a03a40ae830926ba071a025c5d707da186c064806b0096034c1e183e701ca01a407180ed00f2447c3d787e305c20382076c5d7019201ac06983c30c360fb41f380e50779038e071818881cb0a5418b85ef0e21038e2fe86270fd21e64212831702ee12b40de404b80d6032436085d70c36012c0c48187043e47143f087410a8a0c2c11a404b8bae038c02580f10f5e0b443f189b881a701ac30d83ed0192111418b85ef01a61c1a070c6290a3626da069c39707f101ae06481230bae0fb40ae827f00d6267c88f834d0f660b2c16d8e6300be4df406d89948193048c2eb83ed0c36034c064815d00d6447c3d787e301c2041c4cb40c9862e0322069c0c9062e032409185d707da0574035911f0f5e1f8c0708997061a1fcc83782cb05c2034c31440c9824603b406487f301ca0c2406540e58c36175c1f685ef01da039402587af0fc6038407980f08193175c072804b0f5e1f8c07080f107da186c2f7871120de0a5409686290192146c17089c081e704e430b83ed089210ec00b83ad076605b41f687bf0ed5039609181bd02ba426407240ed8c361b042eb80ed01e20b444dc87e90f66012c0de847d0951012e0d7911f2102012a078c123132e27c484c830b13d103b61f6810681d30c4c0ea40e58616071a071c12301ad038616889b881b709bc2ba872f1732095206bc315062e032a069c51b00bd033e28f80c68057066c01540c98096048400540c7814a0302002c00506b5031600283888187001417a40a9800a02a2005c005001503060028288817f00141f940bb800a030205cc005066d02de00281d68167001407040ad800a0caa055c005016502860028296813b001462d409b800a0b5204ac00505e1024600282be811f00145c5408d800a278a041c005144d01e60028a1680d700144d24067800a2dea02dc00516e901660028a68809f0014559404b800a28a2022c00516f900ee002821d034900e6152800c806700140824031800a00ec00a849300621b14171810501421e8a018c03b0072124c01887a3002e01140198416808b00141a08343092600546288447008a04cc21880e0808b111c00a90e702c60d6436482c6807700e45a3806d0672088a01cd14b00720014082802c807300149e3803907ae0f54214843f041e00b4002830d263203e4884814280734f1c00a8151088d00ce18687f28063001406d402d8f4642348928b4706d60d94234838b21f20a841aa8325049d0036006802d0146283a016ce511eb6003479881e906ca3d4c1c586e510d100365a38009001a39441cd83971be23d5c0b3803111d200b2018c39b1be20e5c7ab816700120034728894f005b05ac1c68f428053288c15a8374802f00141074011831602b2006cf59002200346a840119ea2393c00882a506c202447ae40119e3e0a7c727400d9ea2028c0f48e4f001a1d8438c8352801b0034727920f054a3d72006c0051e5e3d641b588db1aee0fb41fb83651e923cec9148a25041d00160088029000a028c00b800d05760af41dc810f010640bc03280ba8053020c0068005002e34cc06a802901462d1c01680b50ddd00a6008800d000a41bc223808301aa268a008c0050146005c00682e90b7640e40458011000a01142c6855b1e0e023c07680288023003400282e9014616ec0458017002201141ba82f7049208e2016c02d0fd5006e14f82a31d5d005e002808301aa006c00b80c7006200b45a340318036005c063838d072e00144388011008a163405b808f15be0354076824b00d6019c70c8dd503e23772016c00d2671006e0168005003620141e3402d8626005c006800505d20044022801b0106) (ReplayFast.packedGroup 6 0xa2c06a8022808f0c94191830900f60b84023405d84360172002c005013101161af804481ab092c1a740c5818a0112007c005001d021e125808681a7001477340d1800a06a2063c24b02f9030e12588ea8183001437040bfa6f6011205dc00518e502d613080448163092c21540af84962ca2056c005191d028600283e8813f092c478409b800a235a04ac0051921024600287f8803b0074022408d8496377a045c78700890226002811880cb092c0324085a6fa0112041c0051d1501d600291cc80e7084c0224071800a3932037c0051cc1019e0028e6e80a30964022404f800a3922026c0051ce100fe0028e4a807b001469d4039800a38fa01bc0051a8d00ae0028dca80530014712402384560112010c2650089007e0028e468033001415340098106046c02740058012001410082030051001600c800505323562004c0090045004e03a802280130014111802b0012007c0f48019000a08742848869006e418c1cf831f0501002600f803900120064002821d005200840098865006e42b430a40398032432a015c39b003e006464590cb000a08740089062804300648954013803211b2008c0090c7221640088012803f00840028db703d200e400f800505de342438986df0e2e1d7c01e800900320134859803f017e266c1b5802a807f00241208299007d00e60f4800500420bbc6db821d09c6002400c803900ce052c215824b20ae09d201cc03d001242cc1d190ad006d008601c8325000a36dc00c8051003613d49d28021072a01bc0198313062a0c0412380ad095d008627a80051b6e0874004806f0066062c18a802080df00644d14067800a2ffa00fc01f00320242028c0190ed501360028019212a0dac61f403f800a0bbc2718019009a0dac01f404d803242544cd875b1db500fe4498d80807b00640028c86807320bc00c8ad4806f00640028100805700640028d848053006400293668043228c2f6401f8032001406940198072001401b80210736008400f8039016a0064863802a803f00e4002802900da007a014c029007300840028223043a006400282231b660874192832304be0c2401c40298052017200fc469224a08240114019959e0ad42dc84f50026007c05a85b10be618dc64b80190b0e2ea201cc0330071004e0938013010900ee1458a95051900ae0f280228043008401f802b007600f415c403b805600ec00280e0808f0ad402e402b804200fc01d85b9000a087456789050b620ad491982f7008e0ae46a188ef013e00aa023c005043a16c400c82b5120a16e431b8c97070e2ea40b8814a807f001401d803f040a008a01fc005044500f60c9805c80570c8c0158325003e0c042dc9375000a08741708acf0c32117201dc021007a18e401f82b9000a064c01d403f864600ac2dc937503420c94002821d05c211740738016807b001411180378556008a010c021006e0134002802d007a21a41068201262900f61cf87d8806f001401680370402080c98a403780420e7c1c9803d10d20fb40234021804200141528da6804301340108009005a00fc01b8bdb159e1f442798325082500de01f800500a20dac01b83ed15e620c2028c00500a200de43482a5006d01461f68af310a10136440803d8042423401e8201000a264c01f8323064a013410e8db308562b3c58b84f3120d013604b80c6807f001467a403d800a3b32010c00501ee0a7c15282f906d63f0a00dc2d700262e12002c00507360014010801b007a00fc021916707da1134943920f002a253c14c838d009a13a49b580511be63e047c7813f1ef5014638986df1d2e3dda026cdf51f0630dc09f8f7c807f483c4d1403d816a0b941b8402195aa001401e8f0b00360a8410a82ed00a6014401084c30b860d1420b84891bc600ca01ec00500360a84176805306aa0132010c32303a5006e19c8005929e008c00d8005007a044401f80eb1926090418a805100ae00842f783ed10d242540328072807f00f4088879d000a006c01f803300c7085400a8315247e030c478403f929e42544d192f510d100f600d8015028a00fc01e80bf00dd00f6175801b062a00fc00a814509d2001410a894f007a40cc031923f00de23c42c9816480c7186c1e7806e807f0a7c78340058036085400a894f0f460ac43cb8cbf113600fc3b58825191600142c9832504ea092c033401b8542253c011801b229a0b84175894f0542006c8a683c505f6007c00a915500e217bc1f6886900c501c64a7802310321b34400801702524f22031c063053e04ba00dc2a1129e008c038801a80e70edc00b4071864a0b84470828b06120004016401b853e00544a78063025e0a9445b8fbf010221a400d886f0c36100a00dc797129e0a7c9b582a500362d1c1e78fc280df0a7c3cd4067a43a43e41248ddf0161017e12488e709ee0ac409d86b104ae0b040444029801200a202ec8050047113c051806f00ce08a4011806d06120174038830f02f206c49ae81c880bb025c06381eb01aa030400b88ef044a01741a3916506de2c1451e846315c9017604a80d100b9008e03783c700ce028c01181eb01da04f4071402380de030402f8b050d86008a02fc0c10d76008c033844f0db9008e039844f0146019c479810d019a0b2c02280c30046017c60a829f018a3bca039c44f00de05e40d881f926ba0c240e4406f862e)) (q (ReplayFast.packedGroup 5 0x103c014400d8016003416780430071001e02280590016011413780db019a001a00bc05b002d00de01b803c800b001418d4049800a01aa019c005006500c60028030800700140014047800a0d2a017c005005d011600280b68087001403b4041800a02aa01dc005139500de002806c806b0014169402d800a029a015c005019500a600293c8804f00144524025800a20d2000c0050001008e00281f4803f00140f7401d800a271200dc00503c1005e0028b62802700140e64011800a072a007c00513ad00360028b2a801700144e84009833e001600480050146004c01b40098016001406780a506260022002c00507360014006821d011240bc5ad83b3048202c4010400d800a003c0068217054201040058241072602d403280b8800b003c00a800d001609240118011002e0874002818b00c223b400e876b09ea006c4a88045064a228a00ec01504920ad4511807b051a00ec2de8024802f008c006804300160a8404980b300ca0312008c023002a003c0068017043a004400f889b2396322c048838d0039005e011800d002a483c05d80271136322c0488593071a028483487c50f8249ac1d28016804f008c00782ed00a60a8400583550665008e0078023015a009c10b800b00c5009e011800f003e1daa011c015001e008c10e8089215a0e8c92e801f190d008e007800b042e018c00782a1002a085c0058023104a288c05e828b1186111a011c0150492015c10a801700fa0c94013808a801f088c19c822305d6086c00a800d0016092400780810136040c85683a301ca4eec204895120ba008c90a80290289003e00a821b0016003c85983a3215a02540418309002a002c124800d01d202fc90a802980de023a007c01504360034005818b0492088c27b82b1144600a404a82a3001d00a610a850b054222ac145808700e50036006800b0052034499c804e80530034014920f009d00a602a800d002a034c02792f3081e4874064401f802a011a006c7a300aa0054016839b0492288c006821d02de096c057828b11c601441938112801b01540f4821700e200a427f802d00861e8c00a839b0492242400f810b005600d40068215054201fc063804903060e347224055968e00e411191a1002a0bac15091548017002c026c097007b004c051803c804f023496a841280170b9c005401d804e0282005c01d002a013401c805d0446019c19c8593010202544768429182a0304005401d80aa021418491eb03221b3400a881900ba088c1508339042a0bac03c828b00be00748d0806f01390156184801500ba088c10a805505d6027c12484c9098214e420680c280df164c14a806e80f7) (q (ReplayFast.packedGroup 3 0xac000811b00d1000601b8045000a000400582cb05c2001c88f802f0f5e1f8c0079301009600744ce800d1371003e022800b000e00cc36183aa800f0004003400d8b8e00c2005c045000a0004003911f00b21ebc042873f004e009418b830d005200ac018811b0b8e00d400c4007802e002a002c2e7103200ac00080150236003c0a88123015100060228001002a01d4027800180020b841738007035e22343d787e30009001e005803b02360c2c0154005800a0112000c045000e021400681af111a1ebc3f18001000b009406e80408003199440c91eb005600140c8848100720004010802d05fe09e201ccb47007e) (ReplayFast.packedGroup 1 0x140248045000201a400d80050026000c1708085064215d408d802b02420c5c401830b0046007c350801101be193c0238161255a0022002c04d1032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33059 : (runProg 6 (evenMask 217) (s33059,get4 s33059 0) p33059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h22 h26 h36 h44 h76 h82 h88 h90 h94 h96 h100 h102 h104 h112 h116
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33059 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,Z7793,(R u1 Z3 1)⟩,⟨Z982,(R Z5001 u76 76),Z982,Z982⟩,⟨(R u10 Z2156 10),Z6043,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R u63 Z3030 63),Z6981,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z190 u100 100),Z4188,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u26 Z1236 26),(R Z5134 u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2364,(R (R Z6389 u88 88) u116 116),Z2364,Z2364⟩,⟨(R u94 Z3218 94),(R Z7255 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4696 u112 112),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u94 Z1483 94),(R Z5307 u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2610 49),Z6672,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,(R (R Z7480 u44 44) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z734 15),Z4886,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1899 102),Z5595,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),Z6814,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3683,(R Z7620 u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4036 u112 112),(R Z7845 u44 44),(R u65 Z29 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5051 u76 76) u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2204,Z6096,Z2204,Z2204⟩,⟨Z3084,(R Z7035 u116 116),Z3084,Z3084⟩⟩,⟨⟨Z247,(R Z4254 u22 22),Z247,Z247⟩,⟨(R u26 Z1303 26),(R Z5179 u112 112),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6463,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7285 u44 44) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u26 (R u10 Z475 10) 26),(R (R Z4747 u76 76) u112 112),(R u26 (R u10 Z475 10) 26),(R u26 (R u10 Z475 10) 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5340 u22 22),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2669,(R Z6707 u116 116),Z2669,Z2669⟩,⟨Z3510,(R Z7511 u88 88),Z3510,Z3510⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4916 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5828 u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2885 u40 40),(R Z6845 u116 116),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3742,(R Z7647 u44 44),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4104 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1110 94),Z5071,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6219 u82 82),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3120,(R (R Z7205 u82 82) u88 88),Z3120,Z3120⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4298 u22 22) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1382,(R Z5201 u22 22),Z1382,Z1382⟩,⟨(R u113 Z2526 113),(R Z6559 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R Z7338 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z618,Z4767,Z618,Z618⟩,⟨(R u102 Z1755 102),(R Z5394 u22 22),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2753,(R Z6754 u82 82),Z2753,Z2753⟩,⟨Z3572,(R (R Z7543 u88 88) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4936 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5863 u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u113 Z2956 113),(R Z6877 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3794,(R Z7685 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5095,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2340,(R Z6276 u44 44),Z2340,Z2340⟩,⟨(R u127 Z3166 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4456 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 Z1425 96),Z5245,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u49 Z2544 49),Z6600,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z7426,Z3327,Z3327⟩⟩,⟨⟨Z671,(R Z4791 u22 22),Z671,Z671⟩,⟨(R Z1815 u100 100),(R (R Z5413 u22 22) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2793 102),Z6785,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3641,Z7576,Z3641,Z3641⟩⟩,⟨⟨Z965,(R (R Z4962 u76 76) u112 112),Z965,Z965⟩,⟨Z2125,Z5991,Z2125,Z2125⟩,⟨Z2997,Z6938,Z2997,Z2997⟩,⟨Z3858,(R Z7761 u44 44),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3980,(R (R Z7809 u44 44) u116 116),(R u1 Z15 1)⟩,⟨Z986,(R Z5034 u76 76),Z986,Z986⟩,⟨Z2168,Z6064,Z2168,Z2168⟩,⟨(R u127 Z3049 127),Z6997,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z194,Z4204,Z194,Z194⟩,⟨Z1274,Z5166,Z1274,Z1274⟩,⟨(R u102 Z2379 102),Z6411,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3224,(R (R Z7262 u82 82) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R Z4720 u112 112),(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5311,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u113 Z2635 113),(R (R Z6680 u44 44) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,(R Z7491 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z739 15),(R Z4898 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1911,(R Z5647 u112 112),Z1911,Z1911⟩,⟨(R u127 Z2852 127),Z6819,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3697,(R (R Z7624 u44 44) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4056 u76 76),(R Z7849 u116 116),(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),(R Z5055 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2217,(R (R Z6179 u82 82) u88 88),Z2217,Z2217⟩,⟨(R Z3095 u44 44),(R Z7176 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4263 u22 22),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1341,Z5185,Z1341,Z1341⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6484 u116 116),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R Z7289 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4751,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5347 u22 22),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2712 49),(R Z6717 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3524,(R (R Z7526 u44 44) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z762 15),(R Z4920 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2001 u40 40),Z5836,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,Z6852,Z2912,Z2912⟩,⟨Z3756,Z7651,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,(R Z4111 u76 76),Z88,Z88⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5076 u22 22),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6227 u82 82),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3124,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z300,(R Z4303 u22 22),Z300,Z300⟩,⟨(R Z1393 u95 95),(R Z5205 u22 22),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2530 113),Z6567,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7389 u44 44) u116 116),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4772,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1770 36),(R (R Z5399 u22 22) u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6762 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3579,(R Z7555 u88 88),Z3579,Z3579⟩⟩,⟨⟨Z917,(R (R Z4944 u22 22) u76 76),Z917,Z917⟩,⟨Z2096,Z5868,Z2096,Z2096⟩,⟨Z2966,(R Z6901 u82 82),Z2966,Z2966⟩,⟨Z3814,Z7737,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4164,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R Z1181 u95 95),Z5099,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2344,Z6291,Z2344,Z2344⟩,⟨Z3194,(R Z7229 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z349,(R Z4500 u112 112),Z349,Z349⟩,⟨(R (R Z1444 u76 76) u90 90),Z5256,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2548 49),Z6615,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,Z7445,Z3375,Z3375⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4795 u22 22) u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u36 Z1828 36),(R Z5417 u22 22),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2799 102),(R Z6794 u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3649,(R Z7594 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z970,(R Z4979 u76 76),Z970,Z970⟩,⟨Z2134,Z6007,Z2134,Z2134⟩,⟨Z3008,(R Z6949 u88 88),Z3008,Z3008⟩,⟨Z3863,(R Z7766 u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3986 u22 22),(R Z7833 u44 44),(R u65 Z21 65)⟩,⟨Z990,(R Z5039 u76 76),Z990,Z990⟩,⟨Z2176,Z6079,Z2176,Z2176⟩,⟨(R u127 Z3057 127),(R Z7006 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4232,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1286 u90 90),Z5171,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2384,Z6436,Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R (R Z7269 u82 82) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4733 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1536 94),(R Z5319 u22 22),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u36 Z2657 36),(R Z6688 u44 44),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3489,(R Z7499 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z744 79),(R Z4904 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5685,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2866,(R Z6824 u44 44),Z2866,Z2866⟩,⟨Z3706,Z7628,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4060 u22 22) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1057,Z5060,Z1057,Z1057⟩,⟨Z2224,(R Z6195 u82 82),Z2224,Z2224⟩,⟨Z3101,(R (R Z7185 u82 82) u116 116),Z3101,Z3101⟩⟩,⟨⟨Z276,(R Z4282 u22 22),Z276,Z276⟩,⟨Z1364,(R Z5189 u112 112),Z1364,Z1364⟩,⟨(R (R Z2479 u40 40) u44 44),Z6539,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3258 127),Z7299,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4756,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5351 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6726 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3543,(R Z7530 u88 88),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z786 79),(R Z4925 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2009 104),(R Z5847 u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2932 49),(R Z6858 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3761,(R Z7662 u44 44),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4119 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1142,(R Z5083 u22 22),Z1142,Z1142⟩,⟨Z2304,Z6244,Z2304,Z2304⟩,⟨(R u63 Z3140 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4307 u22 22),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1398 26),Z5210,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2534 113),(R Z6583 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7397,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z647 79),Z4779,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1774 36),(R (R Z5404 u22 22) u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2781,(R Z6774 u44 44),Z2781,Z2781⟩,⟨Z3595,(R (R Z7559 u44 44) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z948,(R (R (R Z4948 u22 22) u76 76) u112 112),Z948,Z948⟩,⟨Z2108,Z5872,Z2108,Z2108⟩,⟨Z2977,(R Z6907 u82 82),Z2977,Z2977⟩,⟨Z3826,Z7744,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4174 u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1201,Z5120,Z1201,Z1201⟩,⟨Z2349,Z6336,Z2349,Z2349⟩,⟨(R Z3201 u30 30),(R Z7236 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z377 u40 40),Z4632,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1470 u30 30),Z5295,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2572 113),Z6623,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3394,Z7453,Z3394,Z3394⟩⟩,⟨⟨(R u94 Z713 94),(R Z4809 u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z5484 u112 112),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u63 Z2811 63),(R (R Z6801 u44 44) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3658,Z7601,Z3658,Z3658⟩⟩,⟨⟨Z974,(R Z4990 u76 76),Z974,Z974⟩,⟨Z2142,Z6016,Z2142,Z2142⟩,⟨(R Z3015 u90 90),(R Z6958 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨Z3874,Z7772,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R Z7840 u116 116),(R u65 Z25 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5046 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2186 u74 74),Z6088,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3068,(R (R Z7028 u44 44) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z232 65),Z4244,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 (R u10 Z1296 10) 26),Z5175,(R u26 (R u10 Z1296 10) 26),(R u26 (R u10 Z1296 10) 26)⟩,⟨Z2401,Z6455,Z2401,Z2401⟩,⟨(R u63 Z3241 63),(R (R Z7280 u82 82) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u26 (R u10 Z465 10) 26),(R Z4738 u76 76),(R u26 (R u10 Z465 10) 26),(R u26 (R u10 Z465 10) 26)⟩,⟨(R u94 Z1546 94),(R (R Z5323 u22 22) u112 112),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u36 Z2664 36),Z6699,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3496,(R (R Z7507 u44 44) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z750 79),(R Z4909 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5705,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2880 u40 40),Z6828,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3722,Z7632,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4076 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1071,Z5067,Z1071,Z1071⟩,⟨Z2238,(R Z6203 u82 82),Z2238,Z2238⟩,⟨Z3113,(R Z7194 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u102 Z286 102),(R Z4290 u22 22),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1371,(R Z5193 u22 22),Z1371,Z1371⟩,⟨(R u49 Z2514 49),(R Z6551 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R Z7319 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4763,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5359 u22 22) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6749 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3550,(R (R Z7536 u88 88) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4932 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5851,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2947 113),Z6873,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3765,(R Z7680 u44 44),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4125 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R Z5087 u22 22),Z1167,Z1167⟩,⟨Z2321,Z6259,Z2321,Z2321⟩,⟨(R u127 Z3154 127),(R Z7219 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4320,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1408 26),Z5235,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2540 113),(R Z6591 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,(R (R Z7408 u88 88) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z658 79),Z4783,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1808,(R Z5409 u22 22),Z1808,Z1808⟩,⟨(R u102 Z2789 102),Z6778,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3632,(R (R Z7564 u88 88) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z952,(R Z4953 u76 76),Z952,Z952⟩,⟨Z2115,(R Z5964 u82 82),Z2115,Z2115⟩,⟨(R u26 Z2983 26),(R Z6915 u82 82),(R u26 Z2983 26),(R u26 Z2983 26)⟩,⟨Z3830,(R Z7756 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z173,Z4181,Z173,Z173⟩,⟨(R (R Z1206 u22 22) u32 32),Z5124,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2355,(R Z6363 u88 88),Z2355,Z2355⟩,⟨Z3211,(R Z7251 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u104 Z386 104),(R Z4660 u112 112),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u94 Z1479 94),Z5300,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2594,Z6660,Z2594,Z2594⟩,⟨Z3420,Z7464,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z728 15),Z4836,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1893 u38 38),(R Z5505 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6805 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3666,Z7608,Z3666,Z3666⟩⟩,⟨⟨Z978,(R Z4997 u76 76),Z978,Z978⟩,⟨(R u10 Z2146 10),Z6027,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R u63 Z3019 63),Z6972,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3880,(R (R Z7788 u44 44) u116 116),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R Z7794 u116 116),(R u1 Z4 1)⟩,⟨Z983,(R Z5031 u76 76),Z983,Z983⟩,⟨Z2163,Z6051,Z2163,Z2163⟩,⟨(R u63 Z3036 63),Z6992,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4190 u22 22),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 Z1238 26),Z5135,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2367,(R Z6395 u88 88),Z2367,Z2367⟩,⟨(R u94 Z3221 94),(R Z7256 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z400 u88 88),Z4708,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1490,(R Z5308 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2632 113),(R Z6675 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3439,(R Z7482 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z735 15),Z4887,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1900 102),Z5596,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),(R Z6815 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3684,Z7621,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4044,(R (R Z7846 u44 44) u116 116),(R u65 Z30 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z5052 u76 76) u112 112),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2209,Z6099,Z2209,Z2209⟩,⟨Z3086,Z7036,Z3086,Z3086⟩⟩,⟨⟨Z249,(R Z4256 u22 22),Z249,Z249⟩,⟨(R u26 (R u10 Z1304 10) 26),Z5181,(R u26 (R u10 Z1304 10) 26),(R u26 (R u10 Z1304 10) 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6472,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7286 u44 44) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u26 (R u10 Z478 10) 26),(R Z4748 u76 76),(R u26 (R u10 Z478 10) 26),(R u26 (R u10 Z478 10) 26)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5344 u22 22),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2700,(R Z6708 u116 116),Z2700,Z2700⟩,⟨Z3517,(R Z7522 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z758,(R (R Z4917 u76 76) u112 112),Z758,Z758⟩,⟨(R u102 Z1975 102),(R Z5832 u112 112),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u104 Z2888 104),Z6846,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3745,Z7648,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4106 u76 76) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1111 94),Z5072,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6220 u82 82),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R Z3121 u116 116),(R (R Z7206 u82 82) u88 88),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4299 u22 22) u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1389 u95 95),(R Z5202 u22 22),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2527 113),(R Z6560 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z7340 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4768 u22 22),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1756 102),(R Z5395 u22 22),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2755,(R Z6755 u82 82),Z2755,Z2755⟩,⟨Z3574,(R Z7545 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z4937 u22 22) u76 76),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z2083,(R Z5864 u112 112),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6878 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3800,(R Z7686 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,⟨(R (R Z1177 u88 88) u95 95),Z5096,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2341,Z6280,Z2341,Z2341⟩,⟨Z3175,(R Z7225 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z343 79),Z4460,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u96 Z1427 96),Z5246,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2545 49),Z6607,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R Z7429 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u10 Z678 10),(R Z4792 u22 22),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1817,(R (R Z5414 u22 22) u112 112),Z1817,Z1817⟩,⟨(R u102 Z2795 102),(R Z6790 u116 116),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3642,Z7588,Z3642,Z3642⟩⟩,⟨⟨Z966,(R Z4963 u76 76),Z966,Z966⟩,⟨Z2130,Z5992,Z2130,Z2130⟩,⟨Z3002,(R Z6943 u116 116),Z3002,Z3002⟩,⟨Z3860,(R Z7762 u44 44),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3981,(R Z7812 u116 116),(R u1 Z18 1)⟩,⟨Z987,(R Z5035 u76 76),Z987,Z987⟩,⟨Z2170,Z6067,Z2170,Z2170⟩,⟨(R u127 Z3050 127),(R Z6998 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4206,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1282 u90 90),Z5167,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2381,Z6412,Z2381,Z2381⟩,⟨(R u63 Z3232 63),(R Z7263 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4724,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5312,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2636 113),(R Z6683 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,(R (R Z7496 u44 44) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z741 15),(R Z4899 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z5650,Z1923,Z1923⟩,⟨Z2855,Z6820,Z2855,Z2855⟩,⟨Z3701,(R Z7625 u44 44),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4057 u22 22) u76 76),(R Z7850 u116 116),Z35⟩,⟨Z1051,(R Z5056 u76 76),Z1051,Z1051⟩,⟨Z2218,(R (R Z6180 u82 82) u88 88),Z2218,Z2218⟩,⟨(R Z3096 u44 44),(R Z7178 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4264 u22 22),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1343,Z5186,Z1343,Z1343⟩,⟨(R (R Z2476 u40 40) u44 44),Z6492,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4752 u22 22),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1659,(R (R Z5348 u22 22) u112 112),Z1659,Z1659⟩,⟨(R u49 Z2717 49),Z6719,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3525,(R Z7527 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4921 u22 22) u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2002 u40 40),(R Z5839 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2917 49),(R Z6853 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3758,(R Z7655 u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4112 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,(R Z5080 u22 22),Z1129,Z1129⟩,⟨Z2295,(R Z6228 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3125 63),(R (R Z7211 u82 82) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4304 u22 22),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1394,(R Z5206 u22 22),Z1394,Z1394⟩,⟨(R u113 Z2531 113),Z6568,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),(R Z7391 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z643,Z4776,Z643,Z643⟩,⟨(R u36 Z1771 36),(R Z5400 u22 22),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6763 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3589,(R Z7556 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z922,(R (R Z4945 u22 22) u76 76),Z922,Z922⟩,⟨Z2104,(R Z5869 u112 112),Z2104,Z2104⟩,⟨(R u26 Z2969 26),(R (R Z6903 u82 82) u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3816,Z7739,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4168,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1188,Z5100,Z1188,Z1188⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨Z3198,(R Z7232 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z353,Z4504,Z353,Z353⟩,⟨Z1447,(R Z5288 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2549 49),Z6616,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,Z7449,Z3378,Z3378⟩⟩,⟨⟨(R u94 Z705 94),(R Z4796 u22 22),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u36 Z1834 36),(R Z5439 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2801,(R Z6796 u88 88),Z2801,Z2801⟩,⟨Z3652,Z7595,Z3652,Z3652⟩⟩,⟨⟨Z971,(R (R Z4987 u76 76) u112 112),Z971,Z971⟩,⟨Z2135,(R Z6011 u44 44),Z2135,Z2135⟩,⟨Z3012,(R Z6950 u88 88),Z3012,Z3012⟩,⟨Z3866,(R Z7767 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3987 u22 22),(R Z7836 u44 44),(R u65 Z22 65)⟩,⟨Z993,(R Z5041 u76 76),Z993,Z993⟩,⟨Z2179,(R Z6083 u44 44),Z2179,Z2179⟩,⟨(R u127 Z3061 127),Z7007,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4236,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1287,Z5172,Z1287,Z1287⟩,⟨(R u102 Z2391 102),(R Z6440 u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3237 63),(R Z7271 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4734 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R u94 Z1540 94) 96),(R Z5320 u22 22),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u36 Z2659 36),(R Z6691 u116 116),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3491,(R Z7500 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4905 u22 22) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5689 u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2872,Z6825,Z2872,Z2872⟩,⟨Z3716,Z7629,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4062 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,Z5061,Z1058,Z1058⟩,⟨Z2230,(R Z6196 u82 82),Z2230,Z2230⟩,⟨Z3107,(R Z7187 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u102 Z277 102),(R Z4284 u22 22),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1366,Z5190,Z1366,Z1366⟩,⟨(R u49 Z2509 49),Z6540,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R Z7308 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4760,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5355 u22 22),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6728 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3545,(R Z7531 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4929 u76 76),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 Z2010 104),(R Z5848 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2940 113),(R Z6860 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3762,Z7677,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4120 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1153,(R (R Z5084 u22 22) u112 112),Z1153,Z1153⟩,⟨Z2315,Z6248,Z2315,Z2315⟩,⟨(R u127 Z3151 127),(R Z7215 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4308 u22 22),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1402,(R Z5218 u112 112),Z1402,Z1402⟩,⟨(R u113 Z2535 113),(R Z6584 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R Z7401 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z648 79),(R Z4780 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1782,(R Z5405 u22 22),Z1782,Z1782⟩,⟨(R u102 Z2782 102),Z6775,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3596,(R (R Z7560 u44 44) u88 88),Z3596,Z3596⟩⟩,⟨⟨Z949,(R (R Z4949 u22 22) u76 76),Z949,Z949⟩,⟨Z2110,(R Z5942 u116 116),Z2110,Z2110⟩,⟨(R u26 Z2978 26),(R Z6908 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3827,(R Z7745 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4175 u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5121,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2351,(R Z6340 u116 116),Z2351,Z2351⟩,⟨(R Z3203 u30 30),(R Z7237 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4636 u112 112),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1471 u30 30),Z5296,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2573 113),Z6627,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,(R Z7458 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u94 Z717 94),Z4811,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1871,(R Z5490 u112 112),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6802 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3661,(R Z7602 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z975,(R Z4994 u76 76),Z975,Z975⟩,⟨(R u10 Z2143 10),(R Z6019 u116 116),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨(R Z3016 u90 90),(R Z6968 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨Z3875,(R Z7773 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R Z7841 u116 116),(R u65 Z26 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5047 u76 76) u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z2187 u74 74),(R Z6091 u116 116),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3071,(R Z7029 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z237 65),Z4250,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1297 26),Z5176,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6456,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7281 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u26 (R u10 Z471 10) 26),(R Z4739 u76 76),(R u26 (R u10 Z471 10) 26),(R u26 (R u10 Z471 10) 26)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5324 u22 22),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2665,Z6700,Z2665,Z2665⟩,⟨Z3498,(R Z7508 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),(R Z4913 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5819 u112 112),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2882 u40 40),Z6842,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3724,Z7643,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4092 u76 76),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1072,Z5068,Z1072,Z1072⟩,⟨Z2240,(R Z6211 u82 82),Z2240,Z2240⟩,⟨Z3116,(R (R Z7199 u82 82) u116 116),Z3116,Z3116⟩⟩,⟨⟨Z287,(R Z4292 u22 22),Z287,Z287⟩,⟨Z1375,(R Z5195 u22 22),Z1375,Z1375⟩,⟨(R u49 Z2518 49),(R Z6552 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z7327 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4764 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5360 u22 22),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3551,(R Z7537 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4933 u76 76) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5852,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6874 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3769,(R Z7681 u44 44),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4126 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,Z5089,Z1168,Z1168⟩,⟨Z2327,Z6260,Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R Z7221 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4348,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1409 26),Z5240,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2541,(R Z6592 u116 116),Z2541,Z2541⟩,⟨Z3324,Z7413,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z659 79),(R Z4784 u22 22),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1812 u100 100),(R Z5410 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2790,(R Z6779 u88 88),Z2790,Z2790⟩,⟨Z3635,(R (R Z7565 u88 88) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z960,(R Z4954 u76 76),Z960,Z960⟩,⟨Z2116,Z5968,Z2116,Z2116⟩,⟨(R u26 Z2984 26),(R Z6916 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3831,Z7758,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z179,Z4182,Z179,Z179⟩,⟨(R Z1207 u32 32),Z5125,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2358,(R Z6364 u88 88),Z2358,Z2358⟩,⟨(R u94 Z3212 94),(R (R Z7252 u44 44) u82 82),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z390,Z4668,Z390,Z390⟩,⟨(R u94 Z1480 94),Z5302,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2596 49),(R Z6663 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3432,(R Z7465 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z730 15),Z4837,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1894 u38 38),Z5506,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),Z6808,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3668,(R Z7609 u116 116),Z3668,Z3668⟩⟩,⟨⟨Z979,(R (R Z4998 u76 76) u112 112),Z979,Z979⟩,⟨Z2153,Z6028,Z2153,Z2153⟩,⟨(R u63 Z3023 63),Z6973,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3881,(R Z7789 u44 44),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3958 u112 112),(R Z7795 u116 116),(R u1 Z8 1)⟩,⟨Z984,(R (R Z5032 u76 76) u112 112),Z984,Z984⟩,⟨Z2164,Z6055,Z2164,Z2164⟩,⟨(R u63 Z3037 63),Z6993,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4192 u22 22),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u26 Z1239 26),Z5136,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2369 u38 38),(R Z6399 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u94 Z3222 94),(R (R Z7260 u44 44) u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z406,(R Z4712 u112 112),Z406,Z406⟩,⟨Z1492,(R Z5309 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2633 113),(R Z6676 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3445,(R Z7486 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z737 15),Z4888,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1905 102),Z5627,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2849 127),Z6816,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3686,Z7622,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4048,(R (R Z7847 u44 44) u116 116),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5053 u76 76) u112 112),Z1023,Z1023⟩,⟨(R Z2212 u44 44),Z6100,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3092 u44 44),(R (R Z7174 u82 82) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z258,(R Z4261 u22 22),Z258,Z258⟩,⟨(R u26 (R u10 Z1308 10) 26),(R Z5183 u112 112),(R u26 (R u10 Z1308 10) 26),(R u26 (R u10 Z1308 10) 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6476 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z7287 u82 82) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4749 u76 76),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R Z5345 u22 22),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u49 Z2706 49),Z6711,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3519,(R Z7523 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z759 15),(R Z4918 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,(R Z5833 u112 112),Z1977,Z1977⟩,⟨(R u104 Z2899 104),Z6847,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3746,(R Z7649 u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4108 u76 76) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,(R Z5073 u22 22),Z1112,Z1112⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z6223 u82 82) u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R Z3122 u116 116),(R (R Z7207 u82 82) u88 88),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4300 u22 22) u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1390 u95 95),(R Z5203 u22 22),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2528 113),Z6563,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R Z7359 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4769,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1762 u100 100),(R Z5396 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2764,(R (R Z6759 u44 44) u82 82),Z2764,Z2764⟩,⟨Z3575,(R (R Z7552 u44 44) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4939 u22 22) u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2084,(R Z5865 u112 112),Z2084,Z2084⟩,⟨Z2961,(R Z6881 u116 116),Z2961,Z2961⟩,⟨Z3810,Z7687,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z146,Z4144,Z146,Z146⟩,⟨(R (R Z1179 u88 88) u95 95),Z5097,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2342,(R Z6283 u116 116),Z2342,Z2342⟩,⟨Z3177,(R Z7226 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z344 79),Z4468,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1429,(R Z5254 u112 112),Z1429,Z1429⟩,⟨(R u49 Z2546 49),(R Z6611 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R Z7431 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u10 Z684 10),(R Z4793 u22 22),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u36 Z1821 36),(R Z5415 u22 22),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2796 102),Z6791,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3644,(R Z7592 u44 44),Z3644,Z3644⟩⟩,⟨⟨Z967,(R Z4964 u76 76),Z967,Z967⟩,⟨Z2131,Z5996,Z2131,Z2131⟩,⟨Z3003,(R Z6946 u88 88),Z3003,Z3003⟩,⟨Z3861,(R Z7763 u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R Z7815 u116 116),(R u65 Z19 65)⟩,⟨Z988,(R Z5037 u76 76),Z988,Z988⟩,⟨Z2173,Z6068,Z2173,Z2173⟩,⟨(R u127 Z3051 127),Z6999,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4224,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1283 u90 90),(R Z5168 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2382 102),Z6416,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3233 63),(R Z7264 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4728,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5314 u22 22),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R Z2645 u116 116),(R Z6684 u44 44),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3465,(R Z7497 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z742 79),Z4901,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5651,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2859,Z6821,Z2859,Z2859⟩,⟨Z3703,(R Z7626 u44 44),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4058 u22 22) u76 76),(R Z7852 u116 116),(R u1 Z36 1)⟩,⟨Z1052,(R Z5057 u22 22),Z1052,Z1052⟩,⟨Z2219,(R Z6184 u82 82),Z2219,Z2219⟩,⟨(R Z3097 u44 44),(R Z7180 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4266 u22 22),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1362,(R Z5187 u112 112),Z1362,Z1362⟩,⟨(R Z2477 u44 44),Z6535,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3255 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4753,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5349 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),Z6721,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,(R (R Z7528 u88 88) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z765 15),(R Z4922 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2004 104),(R Z5843 u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2920 49),Z6854,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3759,Z7656,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4116 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1130,(R Z5081 u22 22),Z1130,Z1130⟩,⟨Z2300,(R Z6231 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4305 u22 22),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1396 26),(R Z5207 u22 22),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2532 113),Z6571,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7395 u116 116),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4777,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1772 36),(R Z5401 u22 22),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6765 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3591,(R (R Z7557 u44 44) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z940,(R (R Z4946 u22 22) u76 76),Z940,Z940⟩,⟨Z2105,(R Z5870 u112 112),Z2105,Z2105⟩,⟨(R u26 Z2972 26),(R Z6904 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3817,Z7740,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4172,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1189,Z5101,Z1189,Z1189⟩,⟨Z2347,Z6311,Z2347,Z2347⟩,⟨(R Z3199 u30 30),(R (R Z7233 u44 44) u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z365,Z4505,Z365,Z365⟩,⟨(R Z1468 u30 30),Z5292,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2550 49),(R Z6619 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,(R Z7450 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u94 Z707 94),(R Z4797 u22 22),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z5442,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨Z2806,(R Z6797 u88 88),Z2806,Z2806⟩,⟨Z3654,Z7596,Z3654,Z3654⟩⟩,⟨⟨Z972,(R Z4988 u76 76),Z972,Z972⟩,⟨Z2136,(R Z6012 u44 44),Z2136,Z2136⟩,⟨(R Z3013 u90 90),(R (R Z6954 u44 44) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3868,Z7768,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3988 u22 22),(R Z7837 u116 116),(R u65 Z23 65)⟩,⟨Z995,(R (R Z5043 u76 76) u112 112),Z995,Z995⟩,⟨(R Z2184 u74 74),(R Z6084 u44 44),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u127 Z3062 127),(R Z7013 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4238 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 (R u10 Z1291 10) 26),Z5173,(R u26 (R u10 Z1291 10) 26),(R u26 (R u10 Z1291 10) 26)⟩,⟨(R u102 Z2392 102),Z6447,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3238 63),(R (R Z7278 u44 44) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4735 u22 22) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5321 u22 22),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u36 Z2661 36),(R Z6692 u116 116),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3493,(R Z7502 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z747 79),(R Z4906 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1957 102),Z5690,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2874,(R Z6826 u116 116),Z2874,Z2874⟩,⟨Z3719,(R Z7630 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4064 u76 76),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1063,Z5065,Z1063,Z1063⟩,⟨Z2236,(R Z6199 u82 82),Z2236,Z2236⟩,⟨Z3109,(R Z7192 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u102 Z283 102),(R Z4286 u22 22),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1369,Z5191,Z1369,Z1369⟩,⟨(R u49 Z2510 49),Z6547,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7315 u44 44) u88 88),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4761,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5356 u22 22),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),Z6729,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3546,(R (R Z7534 u44 44) u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4930 u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 Z2013 104),(R Z5849 u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2943 113),Z6861,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3763,(R Z7678 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R Z5085 u22 22),Z1154,Z1154⟩,⟨Z2318,Z6255,Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R Z7217 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4310 u22 22),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1403,Z5220,Z1403,Z1403⟩,⟨(R u113 Z2537 113),Z6587,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,(R Z7403 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z656 79),Z4781,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,(R Z5406 u22 22),Z1783,Z1783⟩,⟨Z2783,(R Z6776 u116 116),Z2783,Z2783⟩,⟨Z3613,(R (R Z7561 u88 88) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z950,(R (R Z4950 u22 22) u76 76),Z950,Z950⟩,⟨Z2112,Z5955,Z2112,Z2112⟩,⟨(R u26 Z2980 26),(R (R Z6912 u44 44) u82 82),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3828,(R Z7754 u44 44),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4176 u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z1204 u22 22) u32 32),Z5122,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2352,Z6347,Z2352,Z2352⟩,⟨Z3208,(R Z7248 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z379 u40 40),Z4648,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1473,Z5297,Z1473,Z1473⟩,⟨(R u113 Z2575 113),(R Z6656 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3397,Z7459,Z3397,Z3397⟩⟩,⟨⟨(R Z719 u74 74),Z4812,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1885,(R Z5503 u112 112),Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R (R Z6803 u88 88) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3663,Z7604,Z3663,Z3663⟩⟩,⟨⟨Z976,(R Z4995 u76 76),Z976,Z976⟩,⟨Z2144,(R Z6020 u116 116),Z2144,Z2144⟩,⟨(R Z3017 u90 90),Z6969,(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨Z3877,Z7774,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4024,(R (R Z7843 u44 44) u116 116),(R u65 Z27 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5049 u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z2188 u74 74),(R Z6092 u116 116),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3073,(R Z7031 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z239 65),Z4252,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 (R u10 Z1298 10) 26),Z5177,(R u26 (R u10 Z1298 10) 26),(R u26 (R u10 Z1298 10) 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6459,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z7283 u44 44) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u10 Z472 10),(R Z4744 u76 76),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5325 u22 22),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2666 36),(R Z6703 u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3500,(R (R Z7509 u88 88) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z753 79),(R Z4914 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5822,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2883 u40 40),(R Z6843 u44 44),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3733,Z7644,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4098 u76 76),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1074,(R Z5069 u112 112),Z1074,Z1074⟩,⟨Z2241,(R (R Z6215 u44 44) u82 82),Z2241,Z2241⟩,⟨(R Z3118 u116 116),(R (R Z7202 u82 82) u88 88),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4296 u22 22),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1376,(R Z5196 u22 22),Z1376,Z1376⟩,⟨(R u49 Z2524 49),Z6555,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),Z7330,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u10 Z579 10),Z4765,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1712,(R Z5361 u22 22),Z1712,Z1712⟩,⟨(R u113 Z2744 113),(R Z6751 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3564,(R Z7538 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4934 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2066 104),(R Z5853 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2953 113),(R (R Z6875 u44 44) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3773,(R Z7682 u116 116),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4127 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,Z5090,Z1171,Z1171⟩,⟨Z2331,Z6264,Z2331,Z2331⟩,⟨(R u127 Z3163 127),(R (R Z7222 u44 44) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4356 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1410 26),(R Z5243 u112 112),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2542 49),Z6595,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z7415,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z660 79),(R Z4786 u22 22),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1813 u100 100),(R Z5411 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2791 102),Z6783,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3637,(R Z7566 u88 88),Z3637,Z3637⟩⟩,⟨⟨Z961,(R Z4958 u76 76),Z961,Z961⟩,⟨Z2121,Z5983,Z2121,Z2121⟩,⟨Z2992,(R Z6927 u44 44),Z2992,Z2992⟩,⟨Z3832,(R Z7759 u44 44),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4183,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5126,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2360,(R Z6367 u88 88),Z2360,Z2360⟩,⟨Z3214,(R Z7253 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u104 Z392 104),Z4672,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u94 Z1481 94),(R Z5303 u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2597 49),(R Z6664 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,Z7466,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z731 15),Z4847,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1896 u38 38),Z5507,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),Z6809,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3670,Z7610,Z3670,Z3670⟩⟩,⟨⟨Z980,(R Z4999 u76 76),Z980,Z980⟩,⟨(R u10 Z2154 10),(R Z6035 u82 82),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R u63 Z3024 63),(R Z6977 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3882,(R Z7790 u44 44),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3976 u76 76),(R Z7808 u44 44),(R u1 Z12 1)⟩,⟨Z985,(R Z5033 u76 76),Z985,Z985⟩,⟨Z2165,Z6063,Z2165,Z2165⟩,⟨(R u127 Z3045 127),(R Z6996 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4196,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u26 Z1242 26),Z5137,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2370 u38 38),(R Z6400 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u94 Z3223 94),(R Z7261 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4716 u112 112),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1499 u95 95),Z5310,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2634 113),(R (R Z6679 u44 44) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R Z7489 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z738 15),(R Z4894 u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1906 102),(R Z5643 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2850 127),Z6817,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3688,(R Z7623 u44 44),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4052 u76 76),(R Z7848 u44 44),(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),(R Z5054 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2214 u44 44),(R Z6172 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3094 u44 44),(R Z7175 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4262 u22 22),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u26 Z1310 26) u30 30),Z5184,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6483 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7288 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z512,(R Z4750 u76 76),Z512,Z512⟩,⟨(R u96 (R u94 Z1648 94) 96),(R Z5346 u22 22),(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R u49 Z2707 49),Z6715,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3521,(R Z7525 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z760 15),(R Z4919 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1989,(R Z5834 u112 112),Z1989,Z1989⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6851 u44 44),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3747,Z7650,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z4109 u76 76),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u94 Z1122 94),(R Z5075 u22 22),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z6224 u82 82) u116 116),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R Z3123 u116 116),(R (R Z7209 u82 82) u88 88),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z294,(R Z4302 u22 22),Z294,Z294⟩,⟨(R Z1392 u95 95),(R (R Z5204 u22 22) u112 112),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2529 113),Z6564,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R Z7374 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4771,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1765,(R Z5398 u22 22),Z1765,Z1765⟩,⟨(R Z2774 u38 38),(R (R Z6761 u82 82) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3578,(R Z7553 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4940 u22 22) u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2095,Z5867,Z2095,Z2095⟩,⟨Z2965,(R Z6882 u116 116),Z2965,Z2965⟩,⟨Z3813,(R Z7736 u44 44),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4160,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5098 u112 112),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2343,Z6288,Z2343,Z2343⟩,⟨Z3182,(R Z7228 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z346 79),Z4496,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 Z1438 96),Z5255,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u49 Z2547 49),(R Z6612 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,Z7444,Z3372,Z3372⟩⟩,⟨⟨(R u10 Z689 10),(R Z4794 u22 22),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u36 Z1822 36),(R Z5416 u22 22),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2798 102),(R Z6793 u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3645,Z7593,Z3645,Z3645⟩⟩,⟨⟨Z969,(R Z4965 u76 76),Z969,Z969⟩,⟨Z2133,Z5999,Z2133,Z2133⟩,⟨Z3005,(R Z6947 u88 88),Z3005,Z3005⟩,⟨Z3862,Z7765,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3985 u22 22),(R Z7816 u116 116),(R u65 Z20 65)⟩,⟨Z989,(R (R Z5038 u76 76) u112 112),Z989,Z989⟩,⟨Z2174,Z6071,Z2174,Z2174⟩,⟨(R u127 Z3056 127),(R Z7004 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4228,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1285 u90 90),Z5170,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u102 Z2383 102),(R Z6432 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3234 63),(R (R Z7267 u44 44) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4732,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1535 94),(R Z5315 u22 22),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u36 Z2655 36),(R Z6687 u44 44),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3488,(R (R Z7498 u88 88) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z743 79),Z4902,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5683 u112 112),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2863,Z6823,Z2863,Z2863⟩,⟨Z3704,(R Z7627 u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4059 u22 22) u76 76),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1053,Z5058,Z1053,Z1053⟩,⟨Z2223,(R Z6188 u82 82),Z2223,Z2223⟩,⟨Z3100,(R (R Z7183 u44 44) u82 82),Z3100,Z3100⟩⟩,⟨⟨Z275,(R Z4268 u22 22),Z275,Z275⟩,⟨Z1363,(R Z5188 u112 112),Z1363,Z1363⟩,⟨(R Z2478 u40 40),Z6536,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3257 127),(R Z7292 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4755,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5350 u22 22),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),Z6722,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,(R Z7529 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z767 15),(R Z4924 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2006 104),Z5846,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2921 49),Z6855,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3760,(R Z7657 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4117 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1133,(R Z5082 u22 22),Z1133,Z1133⟩,⟨Z2303,(R Z6232 u82 82),Z2303,Z2303⟩,⟨(R u63 Z3128 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4306 u22 22),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1397 26),Z5209,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2533 113),Z6579,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7396 u116 116),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4778,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1773 36),(R Z5402 u22 22),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6767,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3593,(R (R (R Z7558 u44 44) u88 88) u116 116),Z3593,Z3593⟩⟩,⟨⟨Z941,(R (R Z4947 u22 22) u76 76),Z941,Z941⟩,⟨Z2107,(R Z5871 u112 112),Z2107,Z2107⟩,⟨Z2976,(R Z6905 u82 82),Z2976,Z2976⟩,⟨Z3823,(R Z7743 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z158,(R Z4173 u112 112),Z158,Z158⟩,⟨Z1192,Z5119,Z1192,Z1192⟩,⟨Z2348,Z6312,Z2348,Z2348⟩,⟨(R Z3200 u30 30),(R (R Z7235 u82 82) u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z375 u40 40),Z4507,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1469 u30 30),(R Z5294 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2551 49),(R Z6620 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,Z7451,Z3392,Z3392⟩⟩,⟨⟨(R u94 Z711 94),(R Z4798 u22 22),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5452,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u63 Z2808 63),(R Z6798 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3656,(R Z7600 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z973,(R Z4989 u76 76),Z973,Z973⟩,⟨Z2141,Z6015,Z2141,Z2141⟩,⟨(R Z3014 u90 90),(R (R Z6956 u88 88) u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨Z3873,(R Z7771 u44 44),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4000,Z7839,(R u65 Z24 65)⟩,⟨Z1004,(R Z5044 u76 76),Z1004,Z1004⟩,⟨(R Z2185 u74 74),Z6087,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u127 Z3063 127),(R Z7027 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4240 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1292 26),(R Z5174 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2397 u112 112),Z6448,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3239 63),(R Z7279 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4736 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5322 u22 22),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u36 Z2663 36),Z6695,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3495,(R Z7503 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),(R Z4908 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5698 u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2877,Z6827,Z2877,Z2877⟩,⟨Z3721,(R Z7631 u116 116),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4072 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,Z5066,Z1070,Z1070⟩,⟨Z2237,(R Z6200 u82 82),Z2237,Z2237⟩,⟨Z3110,(R Z7193 u82 82),Z3110,Z3110⟩⟩,⟨⟨Z284,(R Z4288 u22 22),Z284,Z284⟩,⟨Z1370,Z5192,Z1370,Z1370⟩,⟨(R u49 Z2513 49),Z6548,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3264,(R (R Z7317 u88 88) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z556 79),Z4762,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5357 u22 22),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6748 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3547,(R Z7535 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4931 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,Z5850,Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R Z6871 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3764,(R (R Z7679 u44 44) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,(R Z5086 u22 22),Z1155,Z1155⟩,⟨Z2319,Z6256,Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R Z7218 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4312 u22 22),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1404,Z5221,Z1404,Z1404⟩,⟨(R u113 Z2539 113),Z6588,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,(R (R Z7406 u44 44) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z657 79),Z4782,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1791,(R (R Z5408 u22 22) u112 112),Z1791,Z1791⟩,⟨(R u102 Z2787 102),Z6777,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3620,(R Z7563 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z951,(R (R Z4951 u22 22) u76 76),Z951,Z951⟩,⟨Z2113,(R Z5963 u82 82),Z2113,Z2113⟩,⟨(R u26 Z2981 26),(R (R Z6914 u82 82) u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3829,Z7755,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z162,Z4180,Z162,Z162⟩,⟨(R Z1205 u22 22),(R Z5123 u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2354,(R Z6355 u88 88),Z2354,Z2354⟩,⟨(R u94 Z3210 94),(R Z7249 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u104 Z383 104),Z4656,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u94 Z1478 94),(R Z5299 u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6659,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3399,(R Z7463 u44 44),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z727 15),(R Z4834 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1892 u38 38),(R Z5504 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6804 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,(R Z7607 u44 44),Z3665,Z3665⟩⟩,⟨⟨Z977,(R Z4996 u76 76),Z977,Z977⟩,⟨(R u10 Z2145 10),Z6023,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3018,Z6970,Z3018,Z3018⟩,⟨Z3878,(R Z7787 u44 44),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4032,(R Z7844 u44 44),(R u65 Z28 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z5050 u76 76),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2189,Z6095,Z2189,Z2189⟩,⟨Z3075,(R Z7034 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z244,(R Z4253 u22 22),Z244,Z244⟩,⟨(R u26 (R u10 Z1302 10) 26),Z5178,(R u26 (R u10 Z1302 10) 26),(R u26 (R u10 Z1302 10) 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6460,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u26 (R u10 Z473 10) 26),(R Z4745 u76 76),(R u26 (R u10 Z473 10) 26),(R u26 (R u10 Z473 10) 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5326 u22 22),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2667 36),(R Z6704 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3501,(R Z7510 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z755 79),(R Z4915 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5824 u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2884 u40 40),Z6844,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3735,Z7646,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4100 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1075,Z5070,Z1075,Z1075⟩,⟨Z2271,(R (R Z6216 u44 44) u82 82),Z2271,Z2271⟩,⟨(R Z3119 u116 116),(R (R Z7203 u82 82) u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4297 u22 22) u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1381,(R Z5200 u22 22),Z1381,Z1381⟩,⟨(R u113 Z2525 113),Z6556,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z7331,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4766,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1737 u38 38),(R (R Z5393 u22 22) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6752 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3566,(R (R Z7541 u44 44) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4935 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5861,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6876 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3774,Z7684,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4128 u22 22),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1174,Z5094,Z1174,Z1174⟩,⟨Z2338,Z6272,Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R Z7223 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4440,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1414,Z5244,Z1414,Z1414⟩,⟨(R u49 Z2543 49),Z6599,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z7422,Z3326,Z3326⟩⟩,⟨⟨Z669,(R Z4787 u22 22),Z669,Z669⟩,⟨(R Z1814 u100 100),(R (R Z5412 u22 22) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2792,Z6784,Z2792,Z2792⟩,⟨Z3639,(R Z7575 u116 116),Z3639,Z3639⟩⟩,⟨⟨Z964,(R Z4959 u76 76),Z964,Z964⟩,⟨Z2122,Z5984,Z2122,Z2122⟩,⟨Z2994,(R Z6929 u116 116),Z2994,Z2994⟩,⟨Z3854,(R (R Z7760 u44 44) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4184,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1235,Z5131,Z1235,Z1235⟩,⟨Z2361,(R Z6388 u88 88),Z2361,Z2361⟩,⟨(R u94 Z3216 94),(R (R Z7254 u82 82) u116 116),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4680 u112 112),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u94 Z1482 94),Z5306,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2598 49),Z6667,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,Z7467,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z732 15),(R Z4885 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,Z5508,Z1897,Z1897⟩,⟨(R u127 Z2841 127),(R Z6813 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3680,Z7611,Z3680,Z3680⟩⟩,⟨⟨Z981,(R Z5000 u76 76),Z981,Z981⟩,⟨(R u10 Z2155 10),Z6040,(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨(R u63 Z3025 63),(R Z6979 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3883,(R Z7791 u116 116),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33059 ok33059)
