import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s19620 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 6420169578360718196752) (lf 155655) (lf 155655)) (node (lf 7315267597) (lf 972880879981101116) (lf 7315267597) (lf 7315267597)) (node (lf 1794205) (lf 9002956974950468698186) (lf 1794205) (lf 1794205)) (lf 17249050873)) (node (node (lf 9731940485) (lf 954858784151683096) (lf 9731940485) (lf 9731940485)) (node (lf 1548349) (lf 6936741460621285212172) (lf 1548349) (lf 1548349)) (lf 16577781959) (lf 3457359)) (node (node (lf 954848892909928580) (lf 1080987067146436704) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1712269) (lf 7305793440084505690132) (lf 1712269) (lf 1712269)) (lf 132507192107217) (lf 981891930814890000)) (node (node (lf 516119) (lf 136354475212896) (lf 516119) (lf 516119)) (node (lf 119311307530437) (lf 945863679390810160) (lf 119311307530437) (lf 119311307530437)) (lf 136905641238745) (lf 954870335600754742))) (node (node (node (lf 7158066364012550996100) (lf 6715398548333900709904) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62125695688721) (lf 1062960569982378058) (lf 62125695688721) (lf 62125695688721)) (lf 1827031) (lf 3293449)) (node (node (lf 7600842263877932630150) (lf 1008923970718318616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516143) (lf 1098955282677366796) (lf 516143) (lf 516143)) (lf 1080992019110461608) (lf 3318163)) (node (node (lf 48929945329673) (lf 123156980039726) (lf 48929945329673) (lf 48929945329673)) (node (lf 8781650092566125297862) (lf 9002983966861419020308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16443662547) (lf 117660831105048)) (node (node (lf 6509830169) (lf 9150666047623862812768) (lf 6509830169) (lf 6509830169)) (node (lf 134704470204565) (lf 1044953867785797680) (lf 134704470204565) (lf 134704470204565)) (lf 16846315707) (lf 16107044931))) (node (node (node (lf 13355835527) (lf 116557896908816) (lf 13355835527) (lf 13355835527)) (node (lf 499769) (lf 1099005860212703327) (lf 499769) (lf 499769)) (lf 1925349) (lf 3440927)) (node (node (lf 114908697043081) (lf 113260167282716) (lf 114908697043081) (lf 114908697043081)) (node (lf 15369674949) (lf 9002983962463372509196) (lf 15369674949) (lf 15369674949)) (lf 8389501035) (lf 3441009)) (node (node (lf 14698127515) (lf 9298239972726016966702) (lf 14698127515) (lf 14698127515)) (node (lf 132506252353743) (lf 972870983906361386) (lf 132506252353743) (lf 132506252353743)) (lf 136905641205973) (lf 981891931620196380)) (node (node (lf 96218610196615) (lf 936825694683004940) (lf 96218610196615) (lf 96218610196615)) (node (lf 9076798002144061472918) (lf 972880879511109688) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304224719037) (lf 1117009268907638868))) (node (node (node (lf 5033271307) (lf 9298239956233342550032) (lf 5033271307) (lf 5033271307)) (node (lf 3825655833) (lf 972852292208754696) (lf 3825655833) (lf 3825655833)) (lf 15638241477) (lf 3350935)) (node (node (lf 12013723795) (lf 1116988376374771758) (lf 12013723795) (lf 12013723795)) (node (lf 12175328513094792527882) (lf 1062930883168043028) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16040943823) (lf 3359103)) (node (node (lf 10537361557) (lf 138552290541646) (lf 10537361557) (lf 10537361557)) (node (lf 133605361377491) (lf 972875381952888880) (lf 133605361377491) (lf 133605361377491)) (lf 16577781975) (lf 136352529449080)) (node (node (lf 3959808043) (lf 882796792805621798) (lf 3959808043) (lf 3959808043)) (node (lf 136904298930391) (lf 9003074060844199149628) (lf 136904298930391) (lf 136904298930391)) (lf 2105595) (lf 1135043458626453624)))) (node (node (node (node (lf 1138821) (lf 7822122127965194256400) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1044942872669577284) (lf 1433647) (lf 1433647)) (node (lf 1843357) (lf 8560262142076933308496) (lf 1843357) (lf 1843357)) (lf 17249018081)) (node (node (lf 3154255887) (lf 1116988373152940056) (lf 3154255887) (lf 3154255887)) (node (lf 8389107771) (lf 7969759128750899150860) (lf 8389107771) (lf 8389107771)) (lf 1908841) (lf 3293521)) (node (node (lf 3691192343) (lf 1135039058768003184) (lf 3691192343) (lf 3691192343)) (node (lf 15906414733) (lf 9002893894868871446548) (lf 15906414733) (lf 15906414733)) (lf 141303419347153) (lf 1116999919636250640)) (node (node (lf 1319063) (lf 138555109113976) (lf 1319063) (lf 1319063)) (node (lf 16443416787) (lf 972886377069330480) (lf 16443416787) (lf 16443416787)) (lf 1121531563521933528) (lf 1080971125167358006))) (node (node (node (lf 10000375941) (lf 8264925050528321617936) (lf 10000375941) (lf 10000375941)) (node (lf 3959873587) (lf 972891875097378896) (lf 3959873587) (lf 3959873587)) (lf 12986944728738332016672) (lf 3326231)) (node (node (lf 26939175854089) (lf 11275567132) (lf 26939175854089) (lf 26939175854089)) (node (lf 2097312) (lf 936825693676175372) (lf 2097312) (lf 2097312)) (lf 7315742795) (lf 3473761)) (node (node (lf 84628054144109948558278664) (lf 8265069182209072152622) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8781650092016033906830) (lf 765703199339659302) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846315731) (lf 131954482479128)) (node (node (lf 15100813469) (lf 74773166489608) (lf 15100813469) (lf 15100813469)) (node (lf 48934106587159) (lf 1099005860212703280) (lf 48934106587159) (lf 48934106587159)) (lf 14020102025499227619436) (lf 16913031292))) (node (node (node (lf 1122313) (lf 138548129792016) (lf 1122313) (lf 1122313)) (node (lf 958525) (lf 630578718380752904) (lf 958525) (lf 958525)) (lf 1925351) (lf 3326247)) (node (node (lf 936836693155233932) (lf 131951865233436) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12027664488512300269574) (lf 765693304271880212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16980517101) (lf 3252619)) (node (node (lf 14698373275) (lf 136351656640566) (lf 14698373275) (lf 14698373275)) (node (lf 16174948497) (lf 936842186350592042) (lf 16174948497) (lf 16174948497)) (lf 1117027414004498644) (lf 1116999920441557020)) (node (node (lf 6715398561535624495238) (lf 1062926485121916940) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48934106603545) (lf 972891874627551288) (lf 48934106603545) (lf 48934106603545)) (lf 139104664527037) (lf 1008923977362178134))) (node (node (node (lf 11476770955) (lf 1080949679992307736) (lf 11476770955) (lf 11476770955)) (node (lf 1531963) (lf 8707800026287440527368) (lf 1531963) (lf 1531963)) (lf 1099008067021611204) (lf 3227973)) (node (node (lf 14161436819) (lf 1116992774421282870) (lf 14161436819) (lf 14161436819)) (node (lf 8634058124478159274122) (lf 7674647256766074994708) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040714415) (lf 3506559)) (node (node (lf 103914654638221) (lf 131955623329876) (lf 103914654638221) (lf 103914654638221)) (node (lf 1744981) (lf 103358120001584) (lf 1744981) (lf 1744981)) (lf 66528306077785) (lf 13087653934)) (node (node (lf 1053937981793255562) (lf 1062942977796333610) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 136354006221012) (lf 8707800059272789360708) (lf 136354006221012) (lf 136354006221012)) (lf 2056439) (lf 819734300642705424)))) (node (node (node (node (lf 1138823) (lf 783718703803252752) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 936857580520210502) (lf 131403384971431) (lf 131403384971431)) (node (lf 1135030266031145116) (lf 8707908156658962727000) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 2105569)) (node (node (lf 9731956871) (lf 13825064984) (lf 9731956871) (lf 9731956871)) (node (lf 8389107741) (lf 76969572433932) (lf 8389107741) (lf 8389107741)) (lf 132506789404841) (lf 3277139)) (node (node (lf 12282159251) (lf 8855256906177794457646) (lf 12282159251) (lf 12282159251)) (node (lf 61028331806795) (lf 9002920916466635718676) (lf 61028331806795) (lf 61028331806795)) (lf 1085498367919587536) (lf 107214061027352)) (node (node (lf 1269903) (lf 8265123246295321624660) (lf 1269903) (lf 1269903)) (node (lf 16443449557) (lf 1062960569982206000) (lf 16443449557) (lf 16443449557)) (lf 8389615707) (lf 1008913531397734458))) (node (node (node (lf 2617319431) (lf 7822239221555506102288) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376620322978) (lf 972892974609006674) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 15101272273) (lf 3375389)) (node (node (lf 44533509398541) (lf 95667980976156) (lf 44533509398541) (lf 44533509398541)) (node (lf 680003) (lf 7674692288364302270476) (lf 680003) (lf 680003)) (lf 15906726091) (lf 3260771)) (node (node (lf 84628054252200188107194376) (lf 9298113871936450363438) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62127843434513) (lf 972868784883171366) (lf 62127843434513) (lf 62127843434513)) (lf 68727597867093) (lf 783715955829489692)) (node (node (lf 1368227) (lf 972852292678778888) (lf 1368227) (lf 1368227)) (node (lf 119311441748119) (lf 972875381952938034) (lf 119311441748119) (lf 119311441748119)) (lf 139105067245805) (lf 1008919579315667022))) (node (node (node (lf 92918464454789) (lf 9150539902853831098384) (lf 92918464454789) (lf 92918464454789)) (node (lf 93696104730989123407855638) (lf 666607514862911496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990891) (lf 3359031)) (node (node (lf 5570207763) (lf 8855392004271011168284) (lf 5570207763) (lf 5570207763)) (node (lf 127008023109831) (lf 801722100888240148) (lf 127008023109831) (lf 127008023109831)) (lf 7584211023) (lf 3506553)) (node (node (lf 85835946946058649289785356) (lf 123157785346106) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 102158438020456222141603906) (lf 7674692304856976687146) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8121147479) (lf 1376419)) (node (node (lf 8486322024707295297670) (lf 81370236256276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 66526963769429) (lf 1099008059235991608) (lf 66526963769429) (lf 66526963769429)) (lf 1056891) (lf 1080983770423492698))) (node (node (node (lf 13624500363) (lf 123156577386520) (lf 13624500363) (lf 13624500363)) (node (lf 103916399648939) (lf 6936642381429482881036) (lf 103916399648939) (lf 103916399648939)) (lf 6912794663) (lf 3162439)) (node (node (lf 5704458261) (lf 14362673238) (lf 5704458261) (lf 5704458261)) (node (lf 1663173) (lf 9002812830075578630164) (lf 1663173) (lf 1663173)) (lf 62129722695729) (lf 878287698908119056)) (node (node (lf 12684861581) (lf 123159664394326) (lf 12684861581) (lf 12684861581)) (node (lf 64327135158341) (lf 118753161838640) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955258445950943288) (lf 981891932828155950)) (node (node (lf 352269) (lf 129749620351024) (lf 352269) (lf 352269)) (node (lf 12765696389844703002650) (lf 9002983993249698086980) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 1153058960071049438) (lf 954842291477086224)))) (node (node (node (node (lf 1204363) (lf 1008898685172187152) (lf 1204363) (lf 1204363)) (node (lf 130853629149326) (lf 1098987168514752575) (lf 130853629149326) (lf 130853629149326)) (lf 778327) (lf 3285391)) (node (node (lf 13892706443) (lf 15033171992) (lf 13892706443) (lf 13892706443)) (node (lf 16980091037) (lf 936825693676109836) (lf 16980091037) (lf 16980091037)) (lf 136904835899561) (lf 3277145)) (node (node (lf 14429905047) (lf 8855274920576303972398) (lf 14429905047) (lf 14429905047)) (node (lf 100949364644900102929432590) (lf 9002947938064399990804) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7852679251) (lf 1597464)) (node (node (lf 2214830105) (lf 8265123247394833252438) (lf 2214830105) (lf 2214830105)) (node (lf 134704738771093) (lf 1098992666072973360) (lf 134704738771093) (lf 134704738771093)) (lf 16980599019) (lf 14362894422))) (node (node (node (lf 10134560903) (lf 7822257235954015617040) (lf 10134560903) (lf 10134560903)) (node (lf 499763) (lf 1044953867785855064) (lf 499763) (lf 499763)) (lf 942183) (lf 3490077)) (node (node (lf 79724190736521) (lf 8264925057125391384604) (lf 79724190736521) (lf 79724190736521)) (node (lf 1728707) (lf 8707754992490189996044) (lf 1728707) (lf 1728707)) (lf 16846250155) (lf 3309929)) (node (node (lf 6107389979) (lf 8855446057362144362542) (lf 6107389979) (lf 6107389979)) (node (lf 1513271052884099088) (lf 846770192460939306) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 139104933028083) (lf 13087506460)) (node (node (lf 56628540203047) (lf 76972189679628) (lf 56628540203047) (lf 56628540203047)) (node (lf 135804116164807) (lf 9002902918560800620594) (lf 135804116164807) (lf 135804116164807)) (lf 139105067180221) (lf 963886881576763476))) (node (node (node (lf 92368641532038) (lf 8855446040869469945872) (lf 92368641532038) (lf 92368641532038)) (node (lf 100617260679318) (lf 74770549178376) (lf 100617260679318) (lf 100617260679318)) (lf 1990819) (lf 3359035)) (node (node (lf 10134659219) (lf 9150666010240467468316) (lf 10134659219) (lf 10134659219)) (node (lf 1035945575395639430) (lf 936830091722620948) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175194347) (lf 3391869)) (node (node (lf 10478020865789331144716) (lf 119860592590926) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 120410953392339) (lf 8707908131370195288106) (lf 120410953392339) (lf 120410953392339)) (lf 16712130775) (lf 116561320149076)) (node (node (lf 127554691580040) (lf 936830092729516052) (lf 127554691580040) (lf 127554691580040)) (node (lf 12691900407449987498068) (lf 8707773033276978577468) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 1007727) (lf 1117015865977405536))) (node (node (node (lf 1206980094371930122) (lf 819750793317302296) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 138001394393259) (lf 9002677717688710758412) (lf 138001394393259) (lf 138001394393259)) (lf 15638257863) (lf 3162443)) (node (node (lf 85771907383428) (lf 16644374648) (lf 85771907383428) (lf 85771907383428)) (node (lf 1712325) (lf 1062930883168108564) (lf 1712325) (lf 1712325)) (lf 111225898279995991998988336) (lf 13087408144)) (node (node (lf 221207) (lf 131956025983066) (lf 221207) (lf 221207)) (node (lf 48933972254741) (lf 936852081955274800) (lf 48933972254741) (lf 48933972254741)) (lf 136905775554777) (lf 1135014320159031342)) (node (node (lf 499761) (lf 108858027065400) (lf 499761) (lf 499761)) (node (lf 1843419) (lf 9002956972751445442630) (lf 1843419) (lf 1843419)) (lf 8658067553) (lf 1080943082922508304))))) (node (node (node (node (node (lf 155659) (lf 6715317483540607893520) (lf 155659) (lf 155659)) (node (lf 499725) (lf 909834883244310596) (lf 499725) (lf 499725)) (node (lf 1843413) (lf 9002983996548232970314) (lf 1843413) (lf 1843413)) (lf 17249050865)) (node (node (lf 10537279629) (lf 981880382318559256) (lf 10537279629) (lf 10537279629)) (node (lf 4094124061) (lf 7231889365801174908940) (lf 4094124061) (lf 4094124061)) (lf 16577781927) (lf 3178833)) (node (node (lf 116558702747780) (lf 1117015864165466208) (lf 116558702747780) (lf 116558702747780)) (node (lf 15906513037) (lf 7674728321559367811092) (lf 15906513037) (lf 15906513037)) (lf 132507192074449) (lf 1008895936393117712)) (node (node (lf 778263) (lf 138553498501216) (lf 778263) (lf 778263)) (node (lf 134704738771155) (lf 972885277557686320) (lf 134704738771155) (lf 134704738771155)) (lf 141303956185305) (lf 963877534855512118))) (node (node (node (lf 9463472261) (lf 6862972500923845558288) (lf 9463472261) (lf 9463472261)) (node (lf 7583703057) (lf 1098989367538040895) (lf 7583703057) (lf 7583703057)) (lf 1827023) (lf 3326217)) (node (node (lf 1187857) (lf 1080983764853276696) (lf 1187857) (lf 1187857)) (node (lf 1540256) (lf 6936777489418304241676) (lf 1540256) (lf 1540256)) (lf 1117020816129425576) (lf 3375457)) (node (node (lf 48932092846101) (lf 131953073193006) (lf 48932092846101) (lf 48932092846101)) (node (lf 8191291231262545068174) (lf 8707908119275567382548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16443662515) (lf 119859854393368)) (node (node (lf 6509830161) (lf 9298276037806919712880) (lf 6509830161) (lf 6509830161)) (node (lf 9002984002601856041108) (lf 1062968266563715120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16846250203) (lf 16107724912))) (node (node (node (lf 11208417415) (lf 123154966773776) (lf 11208417415) (lf 11208417415)) (node (lf 466965) (lf 1099008059235991647) (lf 466965) (lf 466965)) (lf 1990885) (lf 3490079)) (node (node (lf 114909770817677) (lf 116558702215196) (lf 114909770817677) (lf 114909770817677)) (node (lf 1026937276495052932) (lf 8707908114877520871436) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8389533805) (lf 3457393)) (node (node (lf 12550627475) (lf 9298276001523035996206) (lf 12550627475) (lf 12550627475)) (node (lf 132505178595473) (lf 1044928579018031146) (lf 132505178595473) (lf 132505178595473)) (lf 9298276040563618513108) (lf 1008913529384468508)) (node (node (lf 127005338443943) (lf 945832893937762316) (lf 127005338443943) (lf 127005338443943)) (node (lf 9076798001593970114710) (lf 1062952873400696888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249050861) (lf 1135023667417153620))) (node (node (node (lf 5033517067) (lf 9298275985030361579536) (lf 5033517067) (lf 5033517067)) (node (lf 8120639543) (lf 1062924286098341896) (lf 8120639543) (lf 8120639543)) (lf 16443613413) (lf 3547567)) (node (node (lf 14161207443) (lf 1135002774884286510) (lf 14161207443) (lf 14161207443)) (node (lf 99740291233317385788735498) (lf 1098959680723877908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16040943791) (lf 3383707)) (node (node (lf 103914386186381) (lf 117661971955796) (lf 103914386186381) (lf 103914386186381)) (node (lf 8929188018558074372242) (lf 1044932977064558640) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577781943) (lf 138551552704636)) (node (node (lf 129205167055019) (lf 972868785353195558) (lf 129205167055019) (lf 129205167055019)) (node (lf 136904298930389) (lf 7969885260326791331908) (lf 136904298930389) (lf 136904298930389)) (lf 2105591) (lf 702640708586242064)))) (node (node (node (node (lf 1204357) (lf 8264843985735028801552) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169870) (lf 1062957271447494724) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2072789) (lf 8707836094666878156880) (lf 2072789) (lf 2072789)) (lf 2105593)) (node (node (lf 5301739535) (lf 1135002771930857496) (lf 5301739535) (lf 5301739535)) (node (lf 68723570860061) (lf 8560054939110678544396) (lf 68723570860061) (lf 68723570860061)) (lf 197919610052710) (lf 3342673)) (node (node (lf 5838675991) (lf 100067235512366) (lf 5838675991) (lf 5838675991)) (node (lf 1941645) (lf 7748524305053594992660) (lf 1941645) (lf 1941645)) (lf 141303419314385) (lf 1135014318145765392)) (node (node (lf 1319055) (lf 8043735292514105196622) (lf 1319055) (lf 1319055)) (node (lf 14295916693) (lf 1062958370958917680) (lf 14295916693) (lf 14295916693)) (lf 1153058410315186392) (lf 1116999922186387510))) (node (node (node (lf 13221601413) (lf 9150368766067990708240) (lf 13221601413) (lf 13221601413)) (node (lf 102816619585683) (lf 1044949469739343952) (lf 102816619585683) (lf 102816619585683)) (lf 12987084341976450662432) (lf 3375385)) (node (node (lf 18143082815497) (lf 1080956280015552540) (lf 18143082815497) (lf 18143082815497)) (node (lf 565315) (lf 972854491232010252) (lf 565315) (lf 565315)) (lf 7181262891) (lf 3490145)) (node (node (lf 84628054252200188107210772) (lf 9150512897748741242926) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1712209) (lf 91263223595046) (lf 1712209) (lf 1712209)) (lf 16846315699) (lf 136352529055768)) (node (node (lf 1319057) (lf 882780300131205128) (lf 1319057) (lf 1319057)) (node (lf 103367511432038939215151126) (lf 1099008059235991600) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14020102025499227619388) (lf 954876383787122766))) (node (node (node (lf 145136608681990) (lf 8265069165716397735952) (lf 145136608681990) (lf 145136608681990)) (node (lf 958485) (lf 7969624018563054534664) (lf 958485) (lf 958485)) (lf 1990887) (lf 3359023)) (node (node (lf 936836693155233928) (lf 136349911810076) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12027736546106338197510) (lf 7969759133148945661972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16980484325) (lf 3375481)) (node (node (lf 8043618171440365453450) (lf 138550679928886) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1080987069898670224) (lf 972870983906426922) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1135041812513980628) (lf 1135014318951071772)) (node (node (lf 8486322024707362447522) (lf 1098955282677751820) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 66526963769431) (lf 1098992666072973368) (lf 66526963769431) (lf 66526963769431)) (lf 16980549821) (lf 1080981571400237142))) (node (node (node (lf 13624254603) (lf 1116978477548142616) (lf 13624254603) (lf 13624254603)) (node (lf 94905178124558541550665770) (lf 8707836055084459556872) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1892455) (lf 3260741)) (node (node (lf 1220629) (lf 12483625018) (lf 1220629) (lf 1220629)) (node (lf 14027415749) (lf 7969795161945964691476) (lf 14027415749) (lf 14027415749)) (lf 8855513644349823500462) (lf 89619861536784)) (node (node (lf 103914386137229) (lf 136353669906516) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933972369477) (lf 107756703383600) (lf 48933972369477) (lf 48933972369477)) (lf 66528306077753) (lf 927848737299611694)) (node (node (lf 1053944578863022218) (lf 107758515421232) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 136354476007638) (lf 9002947964452679057476) (lf 136354476007638) (lf 136354476007638)) (lf 2056431) (lf 837748699420622864)))) (node (node (node (node (lf 1204359) (lf 819747500822282256) (lf 1204359) (lf 1204359)) (node (lf 131403384971407) (lf 945864779774967878) (lf 131403384971407) (lf 131403384971407)) (node (lf 1826911) (lf 9003074076237361938520) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 11745239183) (lf 14227767320) (lf 11745239183) (lf 11745239183)) (node (lf 8389107741) (lf 846753699786522636) (lf 8389107741) (lf 8389107741)) (lf 136904835915945) (lf 3342675)) (node (node (lf 14429642899) (lf 9150404811357684154414) (lf 14429642899) (lf 14429642899)) (node (lf 61028331806791) (lf 7748569341049868779540) (lf 61028331806791) (lf 61028331806791)) (lf 1153054011731837136) (lf 107214597963800)) (node (node (lf 1237135) (lf 9298167936022699835476) (lf 1237135) (lf 1237135)) (node (lf 14564368533) (lf 1098989367538040880) (lf 14564368533) (lf 14564368533)) (lf 8389615675) (lf 1135014320964337722))) (node (node (node (lf 4764803079) (lf 8264961079325340647440) (lf 4764803079) (lf 4764803079)) (node (lf 1089971177395601554) (lf 1044950569250971730) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15101272225) (lf 3391773)) (node (node (lf 44533509398537) (lf 7600842270470639566876) (lf 44533509398537) (lf 44533509398537)) (node (lf 1614019) (lf 8560136003903971360780) (lf 1614019) (lf 1614019)) (lf 15906726059) (lf 3506535)) (node (node (lf 1269787) (lf 8265105211006091182126) (lf 1269787) (lf 1269787)) (node (lf 62128917192721) (lf 8707709970787567370278) (lf 62128917192721) (lf 62128917192721)) (lf 8389599349) (lf 878297595318222876)) (node (node (lf 1400995) (lf 1044909887320743944) (lf 1400995) (lf 1400995)) (node (lf 135804250415303) (lf 1098976173398360114) (lf 135804250415303) (lf 135804250415303)) (lf 16980599029) (lf 1080977173353726030))) (node (node (node (lf 79174032212100) (lf 8265105194513416765456) (lf 79174032212100) (lf 79174032212100)) (node (lf 93696104730989123407757334) (lf 8707529810309797806088) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1925315) (lf 3408183)) (node (node (lf 5570224147) (lf 9150539909450900865052) (lf 5570224147) (lf 5570224147)) (node (lf 1035945575865442498) (lf 81367618945044) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7584210991) (lf 3187075)) (node (node (lf 10477894764999764770828) (lf 131953878499386) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 102157552558725185994768402) (lf 8707709972986590625834) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8121147447) (lf 1597608)) (node (node (lf 128104447402121) (lf 882786897200971796) (lf 128104447402121) (lf 128104447402121)) (node (lf 53332287332377) (lf 8707746011679214305340) (lf 53332287332377) (lf 53332287332377)) (lf 1056879) (lf 1117012567442522202))) (node (node (node (lf 7453250302387237781643) (lf 131952670539800) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916399648923) (lf 7674512144379207122956) (lf 103916399648923) (lf 103916399648923)) (lf 108203214782563847118569510) (lf 3211591)) (node (node (lf 5704491029) (lf 14631108698) (lf 5704491029) (lf 5704491029)) (node (lf 13624713357) (lf 846758097833099284) (lf 13624713357) (lf 13624713357)) (lf 62129722499121) (lf 107213659176976)) (node (node (lf 270363) (lf 131955757547606) (lf 270363) (lf 270363)) (node (lf 46734814781461) (lf 127550328602672) (lf 46734814781461) (lf 46734814781461)) (lf 113643749955258445950812216) (lf 1008901984982138926)) (node (node (lf 892971) (lf 129749620613168) (lf 892971) (lf 892971)) (node (lf 12765696389844702937114) (lf 9002920943954426413126) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 2105473) (lf 963849490866044944)))) (node (node (node (node (lf 1597579) (lf 1080956279210246160) (lf 1597579) (lf 1597579)) (node (lf 130853629116558) (lf 936859779543466058) (lf 130853629116558) (lf 130853629116558)) (lf 778319) (lf 3326211)) (node (node (lf 11745222791) (lf 16107044888) (lf 11745222791) (lf 11745222791)) (node (lf 138551150198940) (lf 972854491231944716) (lf 138551150198940) (lf 138551150198940)) (lf 136905372803241) (lf 3359067)) (node (node (lf 963870385950048390) (lf 9150422825756193669166) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 131405532717255) (lf 7969939277134040809492) (lf 131405532717255) (lf 131405532717255)) (lf 7718199347) (lf 113262784528408)) (node (node (lf 2214830097) (lf 9150593984532266614870) (lf 2214830097) (lf 2214830097)) (node (lf 16443416773) (lf 972892974139195440) (lf 16443416773) (lf 16443416773)) (lf 16980599003) (lf 14631329882))) (node (node (node (lf 11208302727) (lf 8264979093723850162192) (lf 11208302727) (lf 11208302727)) (node (lf 417813) (lf 1062968266563772504) (lf 417813) (lf 417813)) (lf 942187) (lf 3522845)) (node (node (lf 114908697059469) (lf 8855220867485170778140) (lf 114908697059469) (lf 114908697059469)) (node (lf 178126521409602) (lf 7969930265536739541004) (lf 178126521409602) (lf 178126521409602)) (lf 15772246187) (lf 3285391)) (node (node (lf 10537361555) (lf 9150593962542034059310) (lf 10537361555) (lf 10537361555)) (node (lf 15101206735) (lf 882798990016774186) (lf 15101206735) (lf 15101206735)) (lf 136905641320661) (lf 927848736091652124)) (node (node (lf 1324114368627269638) (lf 846753702135431180) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 9076798002144061571270) (lf 9002983983354093436978) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980598973) (lf 981901280086278228))) (node (node (node (lf 92368641532036) (lf 9150593946049359642640) (lf 92368641532036) (lf 92368641532036)) (node (lf 135252212596902) (lf 972852292208689160) (lf 135252212596902) (lf 135252212596902)) (lf 8929278100447367282850) (lf 3391803)) (node (node (lf 10403094675) (lf 11678318638) (lf 10403094675) (lf 10403094675)) (node (lf 1663051) (lf 945837291111579668) (lf 1663051) (lf 1663051)) (lf 16175194343) (lf 3416479)) (node (node (lf 10478020867438799912972) (lf 123159127523406) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 133605092925651) (lf 9003074050948594499626) (lf 133605092925651) (lf 133605092925651)) (lf 16712130743) (lf 117660831776854)) (node (node (lf 127554691580040) (lf 1044916484390510612) (lf 127554691580040) (lf 127554691580040)) (node (lf 12691792317210438565912) (lf 8707800054874742849596) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 1007711) (lf 1135030264486920288))) (node (node (node (lf 9731940491) (lf 837765192095219736) (lf 9731940491) (lf 9731940491)) (node (lf 1126003273486450842) (lf 8707610877302113878028) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15638257831) (lf 3195211)) (node (node (lf 954848892909928580) (lf 16912810108) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15906513093) (lf 1098959680723943444) (lf 15906513093) (lf 15906513093)) (lf 111225898279995991730552880) (lf 927848735286345744)) (node (node (lf 221199) (lf 136354072559706) (lf 221199) (lf 221199)) (node (lf 64327403610133) (lf 972880879511109680) (lf 64327403610133) (lf 64327403610133)) (lf 136905775456473) (lf 878304194132918326)) (node (node (lf 401421) (lf 114355585286200) (lf 401421) (lf 401421)) (node (lf 1794261) (lf 9002983994349209714758) (lf 1794261) (lf 1794261)) (lf 8658034801) (lf 1116971880478343184))))) (node (node (node (node (node (lf 1161964988953346054) (lf 6862891436130552741904) (lf 1161964988953346054) (lf 1161964988953346054)) (node (lf 892989) (lf 936856481008582724) (lf 892989) (lf 892989)) (node (lf 15101239453) (lf 9003074068540780544074) (lf 15101239453) (lf 15101239453)) (lf 2105597)) (node (node (lf 702640716170477700) (lf 1008901980485435416) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8389107771) (lf 7305676342096147333132) (lf 8389107771) (lf 8389107771)) (lf 15503777959) (lf 3211601)) (node (node (lf 1237015) (lf 1135030262674980960) (lf 1237015) (lf 1237015)) (node (lf 1941701) (lf 7748515297854340235284) (lf 1941701) (lf 1941701)) (lf 141303419347177) (lf 1008913528579162128)) (node (node (lf 86441664369572614215221262) (lf 136355548954736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 119311307530389) (lf 1062957271447273520) (lf 119311307530389) (lf 119311307530389)) (lf 1153058410315284712) (lf 981891933365026870))) (node (node (node (lf 10000343173) (lf 95667175669776) (lf 10000343173) (lf 10000343173)) (node (lf 1369155862660497424) (lf 1098989367538212938) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 1843297) (lf 3326221)) (node (node (lf 9346855575561) (lf 1080987063388209176) (lf 9346855575561) (lf 9346855575561)) (node (lf 2097340) (lf 8707664920497642422284) (lf 2097340) (lf 2097340)) (lf 1117024664621465768) (lf 3408225)) (node (node (lf 48932092846089) (lf 136351119769646) (lf 48932092846089) (lf 48932092846089)) (node (lf 8781650092566125297806) (lf 9003056024455457079316) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577880275) (lf 123158389325848)) (node (node (lf 10805813393) (lf 666607518017028104) (lf 10805813393) (lf 10805813393)) (node (lf 1761367) (lf 1098997064119550000) (lf 1761367) (lf 1761367)) (lf 16846250171) (lf 16644333688))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (node (lf 958521) (lf 6272523563778688778248) (lf 958521) (lf 958521)) (lf 1876163) (lf 3522847)) (node (node (lf 114909770817673) (lf 119857237147676) (lf 114909770817673) (lf 114909770817673)) (node (lf 1630279) (lf 9003074034455920082956) (lf 1630279) (lf 1630279)) (lf 16175177963) (lf 3482023)) (node (node (lf 14698111123) (lf 123157516910646) (lf 14698111123) (lf 14698111123)) (node (lf 16175079633) (lf 1062942977795948586) (lf 16175079633) (lf 16175079633)) (lf 1135043461982863588) (lf 1080953531236483100)) (node (node (lf 100616656707719) (lf 972854491702034444) (lf 100616656707719) (lf 100616656707719)) (node (lf 1777753) (lf 1098981670956531768) (lf 1777753) (lf 1777753)) (lf 141304224653501) (lf 981902379597906006))) (node (node (node (lf 9597722763) (lf 783712100156669976) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136281) (lf 8707709954294892953608) (lf 66524279136281) (lf 66524279136281)) (lf 15906676933) (lf 3178821)) (node (node (lf 12013756563) (lf 12215189558) (lf 12013756563) (lf 12013756563)) (node (lf 14698537163) (lf 7231925398996240449556) (lf 14698537163) (lf 14698537163)) (lf 16040911055) (lf 3408255)) (node (node (lf 88521223348365) (lf 119860995244116) (lf 88521223348365) (lf 88521223348365)) (node (lf 8929206032956583854226) (lf 1062947375842476080) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577650871) (lf 878301994572759086)) (node (node (lf 837765199679471754) (lf 1044926379995160614) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123159866687700) (lf 9002902928456405270596) (lf 123159866687700) (lf 123159866687700)) (lf 2105583) (lf 92368640606224)))) (node (node (node (node (lf 1335429) (lf 8855139796094808195088) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122137102) (lf 1098986069003329604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1745053) (lf 9003074071839315427408) (lf 1745053) (lf 1745053)) (lf 17248952545)) (node (node (lf 5301985295) (lf 12214255640) (lf 5301985295) (lf 5301985295)) (node (lf 499741) (lf 8707628891700623392780) (lf 499741) (lf 499741)) (lf 197920146923622) (lf 3162451)) (node (node (lf 5838921751) (lf 7600878309163263246382) (lf 5838921751) (lf 5838921751)) (node (lf 1062963874826322060) (lf 9002902902068126203924) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 9445818464107210014928) (lf 107212852920344)) (node (node (lf 1826977) (lf 9298140911126400680014) (lf 1826977) (lf 1826977)) (node (lf 134704470319301) (lf 1098987168514752560) (lf 134704470319301) (lf 134704470319301)) (lf 1153058410180968664) (lf 1135014320695902262))) (node (node (node (lf 13221666949) (lf 9297942718657935556624) (lf 13221666949) (lf 13221666949)) (node (lf 133603213631667) (lf 1062963868517261392) (lf 133603213631667) (lf 133603213631667)) (lf 12987084341976450596896) (lf 3424537)) (node (node (lf 26939175837705) (lf 6715398554930970476572) (lf 26939175837705) (lf 26939175837705)) (node (lf 581699) (lf 1062926485121597452) (lf 581699) (lf 581699)) (lf 16040960235) (lf 3514795)) (node (node (lf 84628054252196339615170568) (lf 9298086850338686091310) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62128917192783) (lf 972868784883105830) (lf 62128917192783) (lf 62128917192783)) (lf 16309182643) (lf 138551552344088)) (node (node (lf 15100813457) (lf 909801897895477256) (lf 15100813457) (lf 15100813457)) (node (lf 103367511432038939215052822) (lf 846774590507515954) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 14020102025499227553852) (lf 963883583041880142))) (node (node (node (lf 145137145552902) (lf 9150512881256066826256) (lf 145137145552902) (lf 145137145552902)) (node (lf 11363716799950966112276) (lf 8707493781512778776584) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 1892547) (lf 3326257)) (node (node (lf 936836693155217544) (lf 138548935098396) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12027736550504384708614) (lf 8707628896098669903892) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1135039063399416036) (lf 3424633)) (node (node (lf 1286173) (lf 8265105215404137693238) (lf 1286173) (lf 1286173)) (node (lf 1728595) (lf 1062942977796014122) (lf 1728595) (lf 1728595)) (lf 1135043461982748884) (lf 107214598897718)) (node (node (lf 8486285992611741450374) (lf 747678908379611156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53332287348761) (lf 1062968266563715128) (lf 53332287348761) (lf 53332287348761)) (lf 16980484285) (lf 1135024766928781398))) (node (node (node (lf 11476787339) (lf 1376280) (lf 11476787339) (lf 11476787339)) (node (lf 94905178124558541550665754) (lf 666609713886167052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7047274567) (lf 3293509)) (node (node (lf 1946361877) (lf 13825802318) (lf 1946361877) (lf 1946361877)) (node (lf 1712331) (lf 8560090972305744085012) (lf 1712331) (lf 1712331)) (lf 1974385) (lf 107212047581200)) (node (node (lf 10537312397) (lf 138552693194836) (lf 10537312397) (lf 10537312397)) (node (lf 64327403610195) (lf 108856349229104) (lf 64327403610195) (lf 64327403610195)) (lf 66528305946681) (lf 954870335063883822)) (node (node (lf 401451) (lf 111057050353712) (lf 401451) (lf 401451)) (node (lf 136354476007636) (lf 7969939303522319876164) (lf 136354476007636) (lf 136354476007636)) (lf 2023663) (lf 9663873040)))) (node (node (node (node (lf 1335431) (lf 11275468816) (lf 1335431) (lf 1335431)) (node (lf 96218677297294) (lf 1044943972181205062) (lf 96218677297294) (lf 96218677297294)) (lf 794719) (lf 3187075)) (node (node (lf 13892722831) (lf 14362001432) (lf 13892722831) (lf 13892722831)) (node (lf 12685107357) (lf 891789696731316236) (lf 12685107357) (lf 12685107357)) (lf 136905372803301) (lf 3408215)) (node (node (lf 12282159239) (lf 9297978763947629002798) (lf 12282159239) (lf 12282159239)) (node (lf 61028197556295) (lf 8560226080294565445652) (lf 61028197556295) (lf 61028197556295)) (lf 1153054011731804368) (lf 107214866432024)) (node (node (lf 999887088542466190) (lf 9150666041026793046100) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 134704738771141) (lf 972891874627551280) (lf 134704738771141) (lf 134704738771141)) (lf 8255135803) (lf 13826023502))) (node (node (node (lf 4765048839) (lf 8855256889685120040976) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376418857106) (lf 1062964968028889170) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 9445746397715736690848) (lf 3440925)) (node (node (lf 82208726765350394861289480) (lf 7822203199355556839452) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1630403) (lf 8707709956493916209164) (lf 1630403) (lf 1630403)) (lf 16040943819) (lf 3178857)) (node (node (lf 3959660571) (lf 9150548926545760272430) (lf 3959660571) (lf 3959660571)) (node (lf 1513271053890756686) (lf 8707800042780114944038) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8121131093) (lf 878301993364799516)) (node (node (lf 1466531) (lf 1062924286098661384) (lf 1466531) (lf 1466531)) (node (lf 119311441649815) (lf 9002857882564526833714) (lf 119311441649815) (lf 119311441649815)) (lf 139105067245757) (lf 1117005970372755534))) (node (node (node (lf 756683911430455428) (lf 8265123208911926280208) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 100617327796375) (lf 765686707202113544) (lf 100617327796375) (lf 100617327796375)) (lf 1925283) (lf 3424567)) (node (node (lf 3422773267) (lf 8265105201110486532124) (lf 3422773267) (lf 3422773267)) (node (lf 963883583311200390) (lf 846758097833033748) (lf 963883583311200390) (lf 963883583311200390)) (lf 7449927727) (lf 3219847)) (node (node (lf 10478020867438799962132) (lf 116562057658446) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 102158438002440724053245970) (lf 8707800044979138199594) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16712130803) (lf 113260973285454)) (node (node (lf 11342758024) (lf 891794096455729172) (lf 11342758024) (lf 11342758024)) (node (lf 66526426865689) (lf 9002893916859104002108) (lf 66526426865689) (lf 66526426865689)) (lf 1056863) (lf 1135026965952036954))) (node (node (node (lf 1155085) (lf 136350717116440) (lf 1155085) (lf 1155085)) (node (lf 138001394393267) (lf 7969660049559096819724) (lf 138001394393267) (lf 138001394393267)) (lf 16040927463) (lf 3227975)) (node (node (lf 117108525670547) (lf 15033761888) (lf 117108525670547) (lf 117108525670547)) (node (lf 1941707) (lf 936830091722686484) (lf 1941707) (lf 1941707)) (lf 62129454063665) (lf 878297594512916496)) (node (node (lf 270359) (lf 136353804124246) (lf 270359) (lf 270359)) (node (lf 64327135158293) (lf 129749620293680) (lf 64327135158293) (lf 64327135158293)) (lf 113643749955258445145505848) (lf 1008913530592428078)) (node (node (lf 7315365931) (lf 134148203995184) (lf 7315365931) (lf 7315365931)) (node (lf 14698569931) (lf 9002947965552190685254) (lf 14698569931) (lf 14698569931)) (lf 8658067577) (lf 981863889643962384)))) (node (node (node (node (lf 1335443) (lf 1116985076229275664) (lf 1335443) (lf 1335443)) (node (lf 3288719377) (lf 972888576562495562) (lf 3288719377) (lf 3288719377)) (lf 1843423) (lf 3350935)) (node (node (lf 13892706439) (lf 16643981336) (lf 13892706439) (lf 13892706439)) (node (lf 516155) (lf 1044912086343614476) (lf 516155) (lf 516155)) (lf 1117024664621465828) (lf 3391835)) (node (node (lf 48929945346057) (lf 113261375242286) (lf 48929945346057) (lf 48929945346057)) (node (lf 113813078204559) (lf 9002956945263654748180) (lf 113813078204559) (lf 113813078204559)) (lf 16577896691) (lf 116561319460888)) (node (node (lf 6509830173) (lf 9298167937122211463254) (lf 6509830173) (lf 6509830173)) (node (lf 14295802005) (lf 1062964968028782640) (lf 14295802005) (lf 14295802005)) (lf 16980598971) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 9150422809263519252496) (lf 13355786375) (lf 13355786375)) (node (lf 958515) (lf 1098997064119550015) (lf 958515) (lf 958515)) (lf 1594336947366314050) (lf 3359007)) (node (node (lf 114908697059465) (lf 9150368772665060474908) (lf 114908697059465) (lf 114908697059465)) (node (lf 21743837250) (lf 8707800028486463782924) (lf 21743837250) (lf 21743837250)) (lf 9224444023324234301610) (lf 3375473)) (node (node (lf 10537361547) (lf 9298167915131978907694) (lf 10537361547) (lf 10537361547)) (node (lf 16174948559) (lf 891806189405732906) (lf 16174948559) (lf 16174948559)) (lf 139104933028069) (lf 954870333855924252)) (node (node (lf 1324114369164140550) (lf 882782499154460684) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8191327264458147414166) (lf 9003056040948131495986) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304224719085) (lf 1008922877850550356))) (node (node (node (lf 1138699) (lf 9298167898639304491024) (lf 1138699) (lf 1138699)) (node (lf 135252212596886) (lf 1062924286098276360) (lf 135252212596886) (lf 135252212596886)) (lf 15906709733) (lf 3440955)) (node (node (lf 12013707411) (lf 1008901985317683246) (lf 12013707411) (lf 12013707411)) (node (lf 12175328519692063694914) (lf 972858889278455828) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16175194319) (lf 3506557)) (node (node (lf 86322065875085) (lf 131955220676686) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211795902611) (lf 97860293378096) (lf 118211795902611) (lf 118211795902611)) (lf 16577880279) (lf 123158389915744)) (node (node (lf 127554691580040) (lf 1062930883168428052) (lf 127554691580040) (lf 127554691580040)) (node (lf 123709622509781) (lf 9002956967253887303740) (lf 123709622509781) (lf 123709622509781)) (lf 974943) (lf 1117024662070427760))) (node (node (node (lf 10537246859) (lf 11677319192) (lf 10537246859) (lf 10537246859)) (node (lf 1126003273486385306) (lf 765688905688498188) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 16040911047) (lf 3244363)) (node (node (lf 116558702747794) (lf 1080977171541786702) (lf 116558702747794) (lf 116558702747794)) (node (lf 14027366541) (lf 8707709960891962720276) (lf 14027366541) (lf 14027366541)) (lf 111225898279994892218925104) (lf 954870333050617872)) (node (node (lf 778267) (lf 138553095848026) (lf 778267) (lf 778267)) (node (lf 64327135043605) (lf 1062952873400696880) (lf 64327135043605) (lf 64327135043605)) (lf 141303956283625) (lf 13087719478)) (node (node (lf 892977) (lf 129749620613176) (lf 892977) (lf 892977)) (node (lf 14698586269) (lf 9003074066341757288518) (lf 14698586269) (lf 14698586269)) (lf 8658034785) (lf 1134986279256260624))))) (node (node (node (node (node (lf 1106053) (lf 85771570872336) (lf 1106053) (lf 1106053)) (node (lf 892941) (lf 972885278027612228) (lf 892941) (lf 892941)) (node (lf 2072801) (lf 9002956978249003581520) (lf 2072801) (lf 2072801)) (lf 17249018097)) (node (node (lf 1171471) (lf 1080959575597105176) (lf 1171471) (lf 1171471)) (node (lf 4094124061) (lf 7674611223571009454092) (lf 4094124061) (lf 4094124061)) (lf 9076870068535266164902) (lf 3244369)) (node (node (lf 1677910023) (lf 1117024660258488432) (lf 1677910023) (lf 1677910023)) (node (lf 1613965) (lf 7969876226739257507860) (lf 1613965) (lf 1613965)) (lf 132507057856721) (lf 1116982327450206224)) (node (node (lf 1319067) (lf 138554572243056) (lf 1319067) (lf 1319067)) (node (lf 14295916741) (lf 1098986069003108400) (lf 14295916741) (lf 14295916741)) (lf 1153058410315284696) (lf 1008913531129298998))) (node (node (node (lf 13221568645) (lf 8043564121643404345360) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 945870277333106768) (lf 1466419) (lf 1466419)) (lf 12987084341976450662480) (lf 3457297)) (node (node (lf 26939175854093) (lf 1117024657037197336) (lf 26939175854093) (lf 26939175854093)) (node (lf 17181409440) (lf 846753699786588172) (lf 17181409440) (lf 17181409440)) (lf 1117024664621449384) (lf 3440993)) (node (node (lf 84626873552489231146975240) (lf 138550143057966) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8781650092566125265038) (lf 9003074038853966594068) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16577880243) (lf 131952334995480)) (node (node (lf 1319069) (lf 801715506838388744) (lf 1319069) (lf 1319069)) (node (lf 48934106587207) (lf 1062977062656868400) (lf 48934106587207) (lf 48934106587207)) (lf 16846119099) (lf 16644595832))) (node (node (node (lf 13356032135) (lf 136349106503696) (lf 13356032135) (lf 13356032135)) (node (lf 499733) (lf 630578717843881992) (lf 499733) (lf 499733)) (lf 1876131) (lf 3162407)) (node (node (lf 720655664502898824) (lf 123155772080156) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12027736550504854511682) (lf 765693303735009300) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16175177957) (lf 3506545)) (node (node (lf 12550627467) (lf 131953610063926) (lf 12550627467) (lf 12550627467)) (node (lf 15101206673) (lf 1098971775351783466) (lf 15101206673) (lf 15101206673)) (lf 1135043461982863572) (lf 1080971123422527516)) (node (node (lf 127005875314855) (lf 1044912086343999500) (lf 127005875314855) (lf 127005875314855)) (node (lf 66526426882133) (lf 972885277557686328) (lf 66526426882133) (lf 66526426882133)) (lf 16980549869) (lf 1008923975214694486))) (node (node (node (lf 10403029131) (lf 10469212184) (lf 10403029131) (lf 10403029131)) (node (lf 8120639513) (lf 7969930263337716285448) (lf 8120639513) (lf 8120639513)) (lf 16443547845) (lf 3195205)) (node (node (lf 14161240211) (lf 1080963977402253366) (lf 14161240211) (lf 14161240211)) (node (lf 129207314800843) (lf 7305712375291212873748) (lf 129207314800843) (lf 129207314800843)) (lf 16040911023) (lf 3441023)) (node (node (lf 103914654638229) (lf 123159530176596) (lf 103914654638229) (lf 103914654638229)) (node (lf 8929206034056095482002) (lf 1098976173398310960) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2039929) (lf 11678277678)) (node (node (lf 1053944579064422562) (lf 909820589593149482) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1117015867454570708) (lf 9002920942854914785348) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 2105567) (lf 783705503086870544)))) (node (node (node (node (lf 1597573) (lf 9150287701274697891856) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 909835982755938374) (lf 96218744414351) (lf 96218744414351)) (node (lf 2072733) (lf 9002984000946279481426) (lf 2072733) (lf 2072733)) (lf 2105585)) (node (node (lf 9731956875) (lf 1080963973643681816) (lf 9731956875) (lf 9731956875)) (node (lf 1024061) (lf 9002776796880513089548) (lf 1024061) (lf 1024061)) (lf 136905372803303) (lf 3195219)) (node (node (lf 84023517546404981246148614) (lf 8264961095818015064110) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 44535523139655) (lf 7748542319452104507412) (lf 44535523139655) (lf 44535523139655)) (lf 1153054011731837160) (lf 95668450738200)) (node (node (lf 1269911) (lf 8265105231896812109908) (lf 1269911) (lf 1269911)) (node (lf 14564368581) (lf 972888576092618800) (lf 14564368581) (lf 14564368581)) (lf 2056315) (lf 13087752250))) (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (node (lf 133603213598867) (lf 1098992666072973375) (lf 133603213598867) (lf 133603213598867)) (lf 106390194929471083827036192) (lf 3490073)) (node (node (lf 44531361882121) (lf 6862972507520915324956) (lf 44531361882121) (lf 44531361882121)) (node (lf 614467) (lf 1098955282677432332) (lf 614467) (lf 614467)) (lf 16846266603) (lf 3539297)) (node (node (lf 84628054252200188107210760) (lf 8265096203806836424750) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 53331750412305) (lf 1062940778772693030) (lf 53331750412305) (lf 53331750412305)) (lf 2007157) (lf 107213659275292)) (node (node (lf 1843361) (lf 945830694914506760) (lf 1843361) (lf 1843361)) (node (lf 119311441748167) (lf 936846584397103154) (lf 119311441748167) (lf 119311441748167)) (lf 14020102025498824900668) (lf 981897981551394894))) (node (node (node (lf 92918464454791) (lf 8265096187314162008080) (lf 92918464454791) (lf 92918464454791)) (node (lf 1499191) (lf 6272559592575707807752) (lf 1499191) (lf 1499191)) (lf 1892515) (lf 3391797)) (node (node (lf 1204243) (lf 8043708243428550230044) (lf 1204243) (lf 1204243)) (node (lf 98531217821735768159698950) (lf 9002776801278559600660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1957999) (lf 3449251)) (node (node (lf 33537050976269) (lf 9150666024534118629430) (lf 33537050976269) (lf 33537050976269)) (node (lf 50033618231379) (lf 1098971775351849002) (lf 50033618231379) (lf 50033618231379)) (lf 2023543) (lf 107214867333178)) (node (node (lf 8486322021408760414342) (lf 81370236190740) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 66526426882073) (lf 1098997064119550008) (lf 66526426882073) (lf 66526426882073)) (lf 9445872513900345131196) (lf 1008926176385433690))) (node (node (node (lf 11476885643) (lf 117659019165720) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550600218) (lf 666609714423037964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7047274535) (lf 3342661)) (node (node (lf 46731190542357) (lf 14228455508) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906513099) (lf 8707664924895688933396) (lf 15906513099) (lf 15906513099)) (lf 62129722695761) (lf 734172510832263184)) (node (node (lf 12684861589) (lf 119861129461846) (lf 12684861589) (lf 12684861589)) (node (lf 48933972369429) (lf 114354578456624) (lf 48933972369429) (lf 48933972369429)) (lf 66527500640313) (lf 963877534318641198)) (node (node (lf 499755) (lf 114355585286192) (lf 499755) (lf 499755)) (node (lf 67626072694859) (lf 9002956971651933814852) (lf 67626072694859) (lf 67626072694859)) (lf 1958111) (lf 927820693310210064)))) (node (node (node (node (lf 1597575) (lf 963862688898400272) (lf 1597575) (lf 1597575)) (node (lf 130853629149350) (lf 1062958370959122502) (lf 130853629149350) (lf 130853629149350)) (lf 778331) (lf 3219847)) (node (node (lf 11745222795) (lf 14630469656) (lf 11745222795) (lf 11745222795)) (node (lf 16980091067) (lf 909804095509233676) (lf 16980091067) (lf 16980091067)) (lf 132506789388457) (lf 3490135)) (node (node (lf 14429642887) (lf 8264979110216524578862) (lf 14429642887) (lf 14429642887)) (node (lf 100949364644900102929465358) (lf 8707800032884510294036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1153054011597586640) (lf 1335320)) (node (node (lf 1318945) (lf 9298239993616737894484) (lf 1318945) (lf 1318945)) (node (lf 119311307415701) (lf 1062963868517138480) (lf 119311307415701) (lf 119311307415701)) (lf 16980599027) (lf 14228676692))) (node (node (node (lf 9597689991) (lf 9150404794865009737744) (lf 9597689991) (lf 9597689991)) (node (lf 466995) (lf 1098993765584617535) (lf 466995) (lf 466995)) (lf 876647) (lf 3473693)) (node (node (lf 82209907429036952849072140) (lf 8043564128240474112028) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1663171) (lf 9002857861673805905932) (lf 1663171) (lf 1663171)) (lf 16040943787) (lf 3211625)) (node (node (lf 6107144219) (lf 8265123225404600696878) (lf 6107144219) (lf 6107144219)) (node (lf 1513262256791076880) (lf 93462246850602) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 8389566549) (lf 878304192388087836)) (node (node (lf 1368103) (lf 666609717040283660) (lf 1368103) (lf 1368103)) (node (lf 135804250415255) (lf 9002893911361545863218) (lf 135804250415255) (lf 135804250415255)) (lf 16980599021) (lf 1135020368882270286))) (node (node (node (lf 92368171745412) (lf 9150566924451595370512) (lf 92368171745412) (lf 92368171745412)) (node (lf 135801968418983) (lf 8707628889501600137224) (lf 135801968418983) (lf 135801968418983)) (lf 1990851) (lf 3506487)) (node (node (lf 5570453523) (lf 8855446047466539712540) (lf 5570453523) (lf 5570453523)) (node (lf 1035941177349128326) (lf 882786895388868628) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7449731119) (lf 3375485)) (node (node (lf 10478020867438799962124) (lf 117661569302606) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 102158438020456222074355730) (lf 8707836073776157229098) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16712130791) (lf 113262785265742)) (node (node (lf 15570641062) (lf 909808494965243924) (lf 15570641062) (lf 15570641062)) (node (lf 66526963769369) (lf 8707755018878469062716) (lf 66526963769369) (lf 66526963769369)) (lf 1007735) (lf 1080987068958376032))) (node (node (node (lf 1946296333) (lf 138549740404760) (lf 1946296333) (lf 1946296333)) (node (lf 103916399583387) (lf 8707529812508821061644) (lf 103916399583387) (lf 103916399583387)) (lf 16577798375) (lf 3342663)) (node (node (lf 117108525670533) (lf 16107503728) (lf 117108525670533) (lf 117108525670533)) (node (lf 1663117) (lf 972858889278521364) (lf 1663117) (lf 1663117)) (lf 111225344864161882050265136) (lf 878301992559493136)) (node (node (lf 778273) (lf 123159932829786) (lf 778273) (lf 778273)) (node (lf 64327403610181) (lf 134148203675696) (lf 64327403610181) (lf 64327403610181)) (lf 136905775554793) (lf 1080971124630487086)) (node (node (lf 7315218445) (lf 936846585403932722) (lf 7315218445) (lf 7315218445)) (node (lf 9224371956382669815962) (lf 7969939304621831503942) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067569) (lf 1008885487810838544)))) (node (node (node (node (lf 1597587) (lf 1134999474738790416) (lf 1597587) (lf 1597587)) (node (lf 7583703087) (lf 1044946171204460618) (lf 7583703087) (lf 7583703087)) (lf 1827035) (lf 3211529)) (node (node (lf 13892968591) (lf 16912449560) (lf 13892968591) (lf 13892968591)) (node (lf 516151) (lf 1062926485121531916) (lf 516151) (lf 516151)) (lf 9150666052579048063144) (lf 3490139)) (node (node (lf 31337759285257) (lf 116559910174766) (lf 31337759285257) (lf 31337759285257)) (node (lf 131405532684431) (lf 8707836061681529323540) (lf 131405532684431) (lf 131405532684431)) (lf 16846332147) (lf 117658683621400)) (node (node (lf 2214797329) (lf 9150593986731289870426) (lf 2214797329) (lf 2214797329)) (node (lf 16443416725) (lf 1098993765584617520) (lf 16443416725) (lf 16443416725)) (lf 16846315739) (lf 15033983072))) (node (node (node (lf 11208351879) (lf 113259361976336) (lf 11208351879) (lf 11208351879)) (node (lf 7852154901) (lf 1062977062656868447) (lf 7852154901) (lf 7852154901)) (lf 1892581) (lf 3408159)) (node (node (lf 88520417976457) (lf 9297942725255005323292) (lf 88520417976457) (lf 88520417976457)) (node (lf 178126521409602) (lf 8707836057283482812428) (lf 178126521409602) (lf 178126521409602)) (lf 1941613) (lf 3408241)) (node (node (lf 12550643867) (lf 9150666020136072118318) (lf 12550643867) (lf 12550643867)) (node (lf 14027448465) (lf 936842186350526506) (lf 14027448465) (lf 14027448465)) (lf 139104933028053) (lf 963877533110681628)) (node (node (lf 100617059377319) (lf 909804096918732812) (lf 100617059377319) (lf 100617059377319)) (node (lf 9076798002144061571222) (lf 9003074055346641010738) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249050869) (lf 1080980471888609364))) (node (node (node (lf 1812045835) (lf 9150666003643397701648) (lf 1812045835) (lf 1812045835)) (node (lf 135252212498582) (lf 936823494652919816) (lf 135252212498582) (lf 135252212498582)) (lf 16443580645) (lf 3506491)) (node (node (lf 14161191059) (lf 1080959579355742254) (lf 14161191059) (lf 14161191059)) (node (lf 12175256455500754599946) (lf 1044916484390125588) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16175194287) (lf 3539325)) (node (node (lf 103914386186389) (lf 136353267253326) (lf 103914386186389) (lf 103914386186389)) (node (lf 133605361361107) (lf 936846584397054000) (lf 133605361361107) (lf 133605361361107)) (lf 16577880247) (lf 131954482937968)) (node (node (lf 15570641032) (lf 1098959680724262932) (lf 15570641032) (lf 15570641032)) (node (lf 136903762043093) (lf 8707908141265799938108) (lf 136903762043093) (lf 136903762043093)) (lf 115457138689183988937637950) (lf 1135039060579942512))) (node (node (node (lf 86321394720901) (lf 927837185984806936) (lf 86321394720901) (lf 86321394720901)) (node (lf 1126002723126591642) (lf 765688906225369100) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16040911015) (lf 3359055)) (node (node (lf 116558232961156) (lf 1080981569588297814) (lf 116558232961156) (lf 116558232961156)) (node (lf 1941713) (lf 9002857866071852417044) (lf 1941713) (lf 1941713)) (lf 132507192107241) (lf 963877532305375248)) (node (node (lf 188431) (lf 131956428636256) (lf 188431) (lf 188431)) (node (lf 14564368595) (lf 1098981670956531760) (lf 14564368595) (lf 14564368595)) (lf 141303956283609) (lf 927848737836482614)) (node (node (lf 4094042125) (lf 134148203995192) (lf 4094042125) (lf 4094042125)) (node (lf 2072795) (lf 9002947967751213940810) (lf 2072795) (lf 2072795)) (lf 8657969249) (lf 756690508969115664))))))
set_option maxRecDepth 524288 in
private def p19620 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb1a166c2ad0599094e14f8252841b0a8410642e1855e0b82135c29d04d50ac6158835485930ab416442cb855a0b2a167c2ad059d0d46158835086af0ac41ab435385620d4a1f9c41707e50c5e20d83168c7b198c31e41858d5a061231cc6ad0c711986356869e8c5f1ab4317410f8cc2043a002c66100091936330864c8c4b198431246238cc2188a344c6a10d111ace36286c28d031b1434046b18db61b6234ec6db0d39196e36d865a8c9f1b6c32746418dc6190230dc6e30c351a6e371869a8cff1b8c33f46598dc61962328c6e30ca11a6635d86988d0f1b24343467d8d9219f2342c6d50d09184e36986128d1b1b4c34645df8dca177a322c6e90bbd190e37385de8c831b842ef44738d6611ca21ec6b10879061632181848c7b19140c246298c82061230dc63d0309043e314810e800b186c00246138c260012136c29d04d909be14e826e87e3105c1f843ab88320eaa1d6c41907590c6620d831885bf0abc16f42dd855e0b72215c4150855109e20a84268853105421442c385660b0a640c1af190132560d88c94993306cc64c4c978572325a633c1a318cd31b60d58c6c857f0aac15f4c51853a31425d8c2ad176130be2308c2e8653108c19441e5836607920f4c1b303d1079e0d981e685d30adc1744c1b836a306a191c42306450c862118320864f108c19341cf8362073a0e5c1b1039507460d881d083d706cc0f54233836a08ca1b3c2b906cd0b6615a82d8878710841e143c188420f021dfc421077d08c60da8230846b06d411a42d7856a0b5a169c2b505a50b5615a82d486cb0ae41b243bb88420eea1dec42107790fde20f83f6991b06cc6464299834e0a6261ec421187932c622f8544995f137c28a4cad82561b3e353862d8d9e18b20e4c1c9039e11fc10c463f8c7e0612655c44b0a891a5e35686968cab1b3c32a4bed89be143a58dc09b012e0082583cc5d19352c16226801703990db6583836d06f60ddc5824b0796360dd41b88b0696372c6c1be8bec86c70ae41b14ca98bfa1064651834f0d361a7437186db0d461a5463981750755329e22e84a2994b17f41e88c9b033a1abc0aa863b8cc618ea651c1390b2a0d3c1f8442f882a10ba161c0270585328623d84a2993f136c26c845a993b1a9c366c6cf0d99326e20a819d08552f765848bf106de2fba1b1c52d06c52f5657f8bdd06e62f525cfcb8715c60dcc5cf436381d20d8a623c603188e324c22d4c99856e12ec22d4c9781be0d9264ac03b039d324e241847f0be1324615c80df06c5323e2ce827a988f180c62346218d721a843104b93856a11e416b4b8d971a2e4c1878b9897cb2f945f3830f17d51ade0d8847b0395192e35b864a991b12ec03881ea991717d429985aa9913069c1514c87842e321627384e308b50aee15582ba99070f3c1e68980990318441544a49949229640578a90949302c40598a4896972b4c52c812116e1295652a8ac902422d2a63fc5e90bc2162a63ec5f70b5519b6350866c98f7172c63cc3910a8d308e2428c2298ef03cc0aa4c7588ba11ec2cb4c7387a210aa638c611035e0a9a637c4d305420884044820a8d7f1b6436d86be98db024c0644299853231ae30282a698d3134c26184f898cf10542ff8333085931960d582a698c7165c30085f0886b184420e81af0869094614f82508c3f187c333413b884230a4010813b03293186371864a98bf1054216815318bb1a94319c6db0c6516661eb81028b2f16642cb845a98b706ac62cc093019507360d881cc984706c46114c578c160aa2066c1ab0199315609b83f2864b108c04f83248d571ab43554c53805203640104c518b2a04e41364c4f8b4a311e26c85f0979f107c2d385f09783024c0d580c6976311c401a82cc8c3f1b5430f4af789be144a555cc47179e111c221824b049208f457b8bc11762037411a8271169607c4555802902d603e22c6c59d0be116262c685e30b11313630a8664989702140ae8165032931260b480bf0109311e2318bcd03fa2dc2622c5650232097233cc6790da61992621c0110012014a620c0c100a50af615582bc857f0df415f4c3f8a0a13fc2f84c3d8aca04641df4c3b833a0614215863d0dc61a8a2bbc5770afa17c261cc62f0d5a1b4261bc33d186b13742894c338316062410d85ed04bd1b2e26f821a82070a7c084855304a615d432886e30d9503f6081800b01f929360fe81fb1499016e034808480b3016c00380589863107421a45178af6160c2f8451181b203e206dc5110bca145a06cc0db01b20652192c4e906492eb621184e906511af60da8bac8c93108c192461d8c3a192235bc6e30d7919c636986788c2b18543384691810a006407c46198c321a4230bc6170d6d19ce30b8672985f0e5c61646478da6191a616c2b3058530ae35486278d8a189a614c113022e0082613c11502220082612c51308ba1452611c047039d308614a8c1f834e0a9a60ec6590dc61b5a60dc0dd046515360278051004102d603b80b48a8f1534221854694fb2a3453e820716892a360fe81fb03da2a325dac20703fa2a825d6c0dd0a4608ca55bc1b1089608b40e8423984722ed45d64aa3954608f455b4bb5848a08dc5da4239848208e260cc241183104fe2f0813f04f52eb65d68239849208e45d94c1984922dda5d6cbad047a2f1260bc03f0086065260ac0290201) (ReplayFast.packedGroup 6 0x4641c183c08e3f1c7c390845a93370f2c6df48d3882a10644cd486b90d603c44694dcb833e068442d424d845209326e4c4e108b5371e2f586489b8b130c2fb84f8883f01a40f54145883e05126e1c1371b8306740ab4dbf8bfa33426dec03b00a536ee29185449b7309c412e4db78bfa34ea6dac0dd020136ce0b58cfc9b6301a40f44daf807634b26d6c16f01f936ae30a8bb0932f14d44cb4da9803204026d3c0dd01f10b2e18782ca9b4b11bc01881ba9b4712cc0f54d798a460e7c6bc4da18966133265bccb709f1367e29180dd046936764b8832d12e50b2e01a84710595366e08581a1079a17e4656842a9a97119c1ca8d4a9b3310842118d8c9b2f01c425d82e89b2b148c11a4d259a4a26026c9c0110109364665b84fa8b2b165432d8d0e9b1f00ec02b4d8d807a0b526c5c5f90b5d36260d881d69b0f105429886bb193a15ca69ecd3d11813616303858a8b1b180c2c6448b99e6122a309c0350375017e02f8612828305041fb4d8387da15641f24d8184e208d20dec46f037935fe2b28d309afb0fd464b4d7b9ac219126bcc5c708c6152a620c023188135de06f838b0201187630e866e9aeb11b46b9c4f5091535c6236848a9adf00ec6894d6d8b0212726b5c2bb0c3e012a6aec1e71aba07926b4c10b19a2359e61c812a9acb11442a24d63800e004c07f4cdd99ba195a429c3cf07ae214a6b0c41b011a06126afc485008e07426aec44900220742163c46d058d356e01e82d8988300f46204c2f805a30ba6acc39f02da03f21d0c02d0741355e2308c2c9a9b00946a64d5582da30526a9c5c70a8d354603481e4859b11b401982cc9a9f11b42464c91875e32426a6c0df01fd0e8623383a09a9700b46164d4988c20b0a110c4d30441351e14e85930c8135166a28d4712b60cc44214d4786660cb441f4d45908a2574197897e842f06cc0d882168a57181c24d850e8a4f14ac2934d438b2616b26a0c18f07ed341e2c885f9033a0d541488d068d03068c0458681085d34262fc8d08811f023c04880209a7f06ac62b426f85260784137465b8cb6177a629c0690366314a692cd25130934f619688c89a77067409b8cc3998610aa073c26501cd094e13281090aa6094a69cc20703fa2a7269bc20703fa2a4269ac1fb155934ce5d381fb1585320e44c8c8312e134a6694889c87e316441f84abf957e081c0fe8a9a957f2e8c0fd8abe9a6304641e14ccb8b22332a697cd2f12ea0f5c44a4d2f87960f3444e4cd18aa215ca073c10919a1038e07380e3032934b601380569a570f4c4b54d2987a2224a693c0090022015a668c5fd03420f5c6684d25865a257a691c4e9013e0c9a690c847130a0ccc4c04d1f80d2311a67accf50579311e25981e898572604314c847065e257a253c5230a911296252843f094d02de1aa8c2b016d049e0118084815310541e6810b188e10ba053c135053a066c0548151014e02b4314862d024d02a631a86310c5a186c05481269a3b118c2a241bd806206f2681c4e91a05346e25c81ea9a3314dc5d54d1781da06640aa4d158b2216b2110c22109f1344e012805284b3044412c4d1197ba014a340c3170d021aa2687c22918a1342e0d08d0a9a1b04641e04d0b87a634262158d0798aa16aa682c08b011224aa665c5f91995340e04f821a991b0c946468cb299f700940298c67802603e20a2c1450329317e15485e30bca33ea371c63b02ad17662618223066617e46338c5f0d5217643714d018052016a67fc63b0b5533f6014808487e304dc1f84cfb837e086c0c9825e99f3121402382d89967027c6594cf78c4a19ba67ac48d19e7185c3334cf1809206dc24481dc99df00945ee802099db31542154ceb8322032a367c19d07a603bc3678c9a87430e846164ce981ba03fa673c205172d337e3078c6480ff01fc09d4c6b835631aa367c6cf026131be26980890d461aa463086270d6631bc66f80b699cb15742f845278a4e17c2671c1a719c3183c1534cdf83ee13e266ec6ab085d336e2d2827c86ab17e41aa426f826a164c1374cd98966079a66bc46718592a1e0fd8a8699ab183c28a4cd383c209ba65eccbd09f1334621786cf025d317e2ff8c5f18cd333e10a821b09c607aa664c4211991169e2d383f68ba70674199822300ee319c2e986a902f6189c05b4ccd950e07b454c46df8b42050c117827e8c7f18cc31f463b8c761b7a594c1f31651332e62f8354999315942f84cc588f607321f9c59107e5174e0ce8cc489fb03bc0aa44f789fa174c27b4cc781260862662cc67198731740ab4cc188be128a65fc13502ad32f665b842e9977008c5ee8054997304dc2c8834f07e132de35586c6996b137c10c4cb389d20862654c4d70419328e2308479094531d630c866a98e71ac42ef4c698856317e2d68c558d621a92625c6410d4531261c980fc988f186c3514c3b834e0aa25eec0370072065224fc45d093d1ba60c28644885b164421646e78bf210aa372c37115ad1b8e35984f88dc303a429682348db701d406646d98362311a36ac02918951b4e20a8c3a839306c40e446c98aa232a2362c19d18bd1b0e1b68bdc8d7717f463946ad8bee31a2081c265020516661328598816b066c05a46a1882e328a34fc1b118e9198e3078512885b105c62a42e380463122105c2a104150abe15782e286ab105421642c7855a)) (q (ReplayFast.packedGroup 6 0x5cc44d815b044605cc3f6410d821a0eaa468c0ed01e22342430c1fb14f113c62a985fb050204dc2ca883b052e217427881548b2b0a7c2ca417382b605cc22e84630bca333c71b8861054a077c0eb82a918ba06246c38e3314fd2186221817308ba32fc0ad8ccf08c638dc2f285ed038a0a940ef81d70552014c0df8189034e002c012825d1c02218253fc1fb03da29fa42cc859043a24e26f8c80d043a22ea667c8f7197f37c470e81730bca37c40d582a71c4a32fc66782ff1bf137c60b9845d08c6056c6f88cdd1c6f17942f685849bf7087c111882a9be3056c6f8817308ba32046fd4e35843e088c4104dfb809237ec36884e91a8a088c41780e7108537ee0eb81bf0da3087c11188248c5f18bc36885749be305cc68ac45d03bd33761118846997f06ac6f883031bf521ae076886a96b726141ea89688cb7196c1354ac183f62b02362c1790d892c960848250850f06741438cbe95872294451c8691a76228a55cc5fd04a706841294aad8bfe10ba552c5ff084d29ee0f68ace84a7094c1eb8cdc94d3020461348fd87da0d641f5417382b605ca2d7c3a507d511c623882ce89d70f5c2fe812f825e30e42b941738b5e11042f2817309d207f454681fb11fa079c0f48c2104e2002400c8aa501f229a20b9c1730b5e2b0c220843f09d607f454681fb042229ec22f8ac5048a2ab253dca7b088210fc27582091a6607646f18ab9164a191c35a8d70966b046412f4ac39586117c5ad88fc9587088c10f81fb03fa2cd456184f5157934461c98dac95df004c02945af82e631742d781ed03fa34a42748aef18ba13a40ea8c81042235145aa4c5d8bca34446218c1f024d16be0fe85ae97d30a945dfc2a9034e0a6a2d7c223043e16bc59ac82509d22bbe640834a8b5f088c10f8825044607b422084e9177e117c23085af1a8a31c43488aee8b5f2d5410885af16692efe0ec821116aa13d45ac461388e2184a534c23b14ed206e09b86e31a2916be5348e1917d105ce40d815b8bca37da0acc15902e6056a278c5330bee18d431c86cd0dba322c2d785d709e1206e40d8bbe82630e2461e412d826205d40964bbf977e317470e81fd03f622ac43980ed14ee0e7c07e4e1b81e63292708c17902a9317622184410bca307c61081fd151a07ec0f58019046a2a9411d816f14ed2efe2f282a516b707f454681fb16b609c4562823d15492d6e221844103fa2a340fd81eb158a006411e8235154923f60fc81fd03f62ad240dc5e5054a32041548197034e1a441408075102213a42208e1d11fa206c4808873115607f40f6832f01da15c45668e1b12112bbe577824b04762d6c7088bbe95df2c9c566823d083e09c457745719bbe31740ad44f189e215c23ffc2230ffd36e616b809b0429361e220843f0bda00ec1088d871b720742719ce2d0446223a718c3ed07d60dfc1e14e2f8286153249fc25d03a1217e49f821d10bd38b6716826704c61fa2716c83704c21fea483c81d0446241a430ce2f043a218442f8e2d101938be49f8941117638b6133853301da2bea4a7c80101da1f9a447c94f04ce098c447494f929e09844534df9888210fc6368df901912c9601a8b249c570fac20183e89c53250410e88609c1f019c7074d119886008c7078c430bde008c1718d1091bf00e41e1481191be088c10f8810999f024c05f80231b1e333a713c8f71c4b087c46d4e2398b60c045e04e21808e073270fc89b130a0f5c4bf4e1d8446205270dc297083d381e04b8e069c3300c46f549978a66265a70bc5531a7138260c88e090429237e40d821d11bd38563fc821d110d34a6422821d1245302e6958d289813251c58bc1a107ae154c08485fd085e1a9c11fc62d0caa1b34128812b047e15ca58acb1716292c8e60484f118152c5e27a84f316452c5658b84f11629384e2fe81a107ae10ba6c9c0071b253846138841e9c1f058c042469180521a426fdc441087e37ea706c30118b5333e02b85ef00222f746f48277199d382e1a383ec9c1309dc0378cce9c0f01a410a4e0581da380e656842e9c030a5c11a4dff825605e40a84df19be237f60c980c69bf7316c0658df9812a13aa310c621009537de0d582a89beb14cc5e8469182d61a426f9c019010937c6220843f1bca031c211809309d537be1c883ec8aeb154c2ba4ded807a2e4a6f5c04b0c3f187c15e4de9812608526f3c5e5054937960c38191018d378e01e82d68917122c15e4d878422079a6b4c3cf1ad102a60d080a898df088c6374abb9576210a69cc5f51b0d1a0619786809a6734e46994d0b8bf2342a364c3cb0d9136fe23a8dbe9ac30a846b04d2b87ae34aa35dc4150d751ab610f86ac8b3317f42cc4dd383a6374a6f0c60f0551071608a81c48e4315943904c91870a32426efc19d06a937760c3819101912d460fc81ed16a1376e006800f193d376666781e49baf03640804dd5804a03fa686c5651a19374e22f85811941374623a84770be1361e1e88d8684a3154c1284dcf80d2019410c4dcd808a0b5225ac4b505d136fe256845d08b52ef623e82d6977301040ca41c5838a097a55dc7ed07a62102525ca4b015e02cc54d4a4b949602c452d4a6794ce02b455d4b2588de06ea573cae7047a08ec5864ae795ce092c5dc4aed964a2ef41258aec964b08f411d8b249a63149c11a4423884602540ca47219a62) (q (ReplayFast.packedGroup 6 0x190c1338227115a154c0848e05081622d2113c197053213c4321885311761374459817309b613641eb85fd0bd6179426785ed1bee0a644008e630d021a8c16d82a9054a19640c3818905020a5c12e88af044e15d462883f7116d190e13383d70bfa13ae1468e4a832f17946fb826710a613c42f284cf032e1cc4430864309ba13ac49e88b91252243c2fa8c21183e106c2a983fd122e0a042ca893689d713742758733105913ae1eb85fd03421794275880110420a3c11f8c2107fa19744118d0f104d13ae1eb84dd0bca21ac60f8281115604242a981a10a662c5c05984ea9157137465f890c90d722b472a88b28c8724e445d8941122210540d085fd07ae308414f85531232164c11f864290c31cc4435892107ae218471f882c90c313743298733925a0cbc48a47318bca22ac4308c3b02e617942f687330e62327c15482a5031238e414d48ab90d605340b985e50bda0aa41528e4303120a6c12e8271045a376c64f801b010a29fa435c9391282194e1eb8e3e832f13c42f2865310d60aa415281a7050222fc0cb88b890d730ec45a4861987622ea329c4f1029a21ac077854701fa13c429a865314f6347c430486b833224bc49885fd1c9107fe2fe81fe90bb12dc0f3485389e217946fb86d083ff0f5c0d088ab01de326c65681ff0d4a05e43198152909f042c2a883d504ce3812278c5e51bee13c2419c0f310cd13c626f883309e2226a419ccdd09e3302426f84f11066268420484df181213c441989a1080e137c46c80ed02e630244d08e450806268c4ca85370ca520ce41988530806214c42784f110d603f420384df02e6391471d83471629215662d83031781214e60484f11301213e111884709e313c4419c5e5187513c64278403109e13c426f84071065213e60484df09e225fa327c5f50c9d20e60fe81fb14ed20ce0b98e4511a2265c329c0fd0a8e07f4593464f83320f5407785311cc113c62f28df70bca30ec6048853190213c2126c1091072213c402880904a214d407886530c9e0932381c223105d13c611184e902e61c143818833190a0994278485384a63872427c83904522012425c59118e520e60cc81090aa603b4702812b107218ac11488e089e317ec11185e5099e17b442588331016106c0cc80ed10ba0f141ea8853109e0d6c1df8189054e13c41fd885490bb04242a98e051cc2213c299840b10b9224619688909813056c6044d3585321c32604c4df1812226c6048cdd84461fb2604cc0909be26142f28df719ba30260ad84e909be34d46c58253084a35147198c089b17137c47b8d3589d2137c2128d45044638741298e2d1b1530ce1088c32994b34dc69a4acd8bd6179418585ce921307f40f68acc915732b40bc80ef1949039e13280e6847f04242a9823e8de71bcc111875e8fff1ffc455481f9212088c40f4e698b92152a733c475094139960d881d49cc7068c197842e99170c2c06d463b826e186a0aac1370b22055431d8c8a9cc304242a986c49cbf1a9c215411584ba096c08a81cc9cbb17e47254e5b832603226c3c3d70bfa392a64ec3490199039e0d08d87193a039a72cc283014d039e1eb85fd01cd395e1ad83be997f0cbc65f4e55865e2c5a71fc5f5033a38fa729c2d71afd394609a828318ed393e0d280950106393619f80c89c9703b47084e4987ae38fa69cc1a11a7118be1eb81a1021217ec58b80ed09ea18bc0954e47805203e2722c4ad0999390e0d881b504b5390625b8db09c7f0a4471f4e11833210ac35386a50c5a18cc708812a9c7f14cc2ebc5d7085532e636b85aa8bbf106465c85910d3a177a71ec40901f938ee23a849c9b9313946e44e39845a0972712c5f50a6215ca0d7c1af18ad381607885350d8933c608481a104c2381208bc3bf0776045c16b4c5f85720ad41dd4575836a0ae4296845a84a7317c0df8c3281cf094c0738cf10ae938060118056995b0f4c0d080ef195a326a6fccc290781359e2e58546999f131c5ab40a18142065265fc5330bfa32fa32dc2290cb523863288250903b238410e881c997f109c2ebc6a70d4a1b3435885730bae322a62ec06d03d12d5e1a480da955707f45554915927a250c58b891496ab16ac55dc63b02a92aae0f68b5494af06dc0eb482583da07f45ab417382b605ca390c1ed14ad1b3e0f38a8c832f068469c85310bae342a0acc0ef02b105ce0b98c5d092e333c0cb46c59ace15ca0cbc6c50fda05cc62e86c50e42065c0d38c57108d065e0b98c5d092e1b1441286cf0e422aec26f85e5054a2aac0cb4abb82e6317424b86cf0d8a210a555c441081632fc14b886b15760fb407e81e7107a078456541978bca1b141548197100e21240fd891e8e43125c36784c709ba17b46fc81c5177a210c133856707ae2aac1f583ed05821c842344df99086099c6c5cb17105d20960b984df104a1b160b98c5d092e333c3624a79921e08a448b491f81da29e2362c21d02e6137c43e817318ba125c367821d09be24842f28c3b02e6317424b84df033e0874458807701da29e4493840b197e247c36289249b0f0f5c676c5fd085d333e19584c701b51b3e263834501b510a665684288d8b067c13385fd0d8a02b43674cbf8a7a38da362c0ed04ce0f5c2fe86c51c0531760b9881509be087446d4a79852215c2471c8e3043a207a1d5c1990bea0f5c6768d8a82e7) (ReplayFast.packedGroup 6 0x1f441a787be910f003400a8056910b00f45de48838d860db41bc836b163921666d586648dcb21643728b9e910317fc65b8aa490ff11fc0e5487b83e629f2214c1a108511bae375889a90d72d040f98ba290cb2e941be8adc86f72e1c5c1837b15ad21860148d7690b32e7c1ba837d17010b8633c82e090af0d3c0778b1290a725a44aa832d12cd21465cb81f3167d213623a845d094120f647c88f507ae21b241dc211050d0d962968364906f07f40fd8abc9053081c54c41ef83de20a2418c1f3167520ae0f98b3c83df08140f78b4490532ce40f98b7c904f17fc6c8464384ca39821e3c3c70c8625ac1e4897490472a6c0f88b4083c3302c0f0889890430f042eb46e58dca2b6a406cb71174215ac5d2480b8bfe32f2402c2e50645200e03d8a6890030e4c1f647fd918e0f5c43347fb87da0d741f547f981d20e8a2d6cabb0b591fbe1e287ee84db118c6dd425184a205e413643d18a620f4468441d980a607623f9caa9015a297a329c2670ca51b863708d7e8fdf16542eb47eb982610c460647e98666226a3b9c1d70e67008c6de473181ba391a1b2c0e906c911c601a84708e23008c029470f833203b46ff457589fe15d21b3c3fb06ce0e8a0f0cc0b03c20f544b347078602036a377ca4b14cd1bae44888988dbf03b469e46d9812a39320a3c1471c5d1a061eb879c8cff06d4072854c8cbf148c119465d812a0c8a32dc04304d5195e1ae83be8c9f2c8c27a84f31821190e1ea83cf12c50f1e4498895078e227231dcd0d0bad18ae22f8e3a8c5317fc708447d88fa0b4a2f7c1891bf9175e6978c828b2b317c6fc4571833a15c22bac45d1c7509ae2f585ef0bca09aa278c06700ca0652275c8ff0446205a1e5ce1d11ed0d7e02082d6862f236c10e8814850f12dc0f4426f80de0652135cc9303a1061e0c38cea849b25ac29b8988847f007c00e86df193d07866958980832f099432740a782b6029a0aac1891cb504ce2c982891a15029e0b980a70266087410f87fb0dd61bb43fc8c9f02aa065c20387f6832f0a643f1828d099209343f581351c36102c3f841558266029c10e821f0ff205cc37586ed193e1fec3fe81970fc6055464087f6832f1ff42fa84dd0fde106c15085e5099e308467187eb050208fc2c981e10fd2154c32d4155814e04cc10e87fb0bea087c3fc84dd0fde106c0b986eb0dda327c15084cf0bda06740aa87eb032e1fa47168e3f0aa6385c1e283cb0fe21fcc1fd835b077e1fd408281370b2235ea0aac26f0aea197c1008639050d04ce27880a7111204cc442840702aa10244324155911631c414087e70336100c44080f307f20554441413382e61c3c38887e70446221c64f81330532219414684c9049a21ec09a8e1b08162202126c5eb0bca0a5c2e78ce10a46061c647413389ba21fc2fe841b0e1e1c4464f85e5099e222c09988651842338c43d8281047e21e42a985950802220a099c1a309ba21fc197808b0e1e1c4464f85eb099e0a4c03b8ddf0ae21a8c352867f0c660c5c6e18dc105b6220c09983f706be03cc44040a79902029a0ffc63b0c55029e0b980a709e207fc126821d0e0e214c42f8709193e218c26e884d0bca372c275880f1842338c41e8281047e164c0f08837021208a413584010cbe215c09c8d6089d7029c27881ff049a0874431885b0bf205cc383885310be1c2464f829309d621441e980ef19363844351865904de20f40cb8e2c89d7087442d84dd0c5213aa2bac29304de30746a144eb8526087442d8dcb07f6215c48f8201199509362788853014e07fc42f882b190213c44a1893b049a22f418cc1a71bc1093626e892b065e067c03b891e814f214c27885e5099e17b414c80a710be13742038dcb049a22f4415892b127601dc14680ed1a0a106c1978de1054a062414b891b053a04d40a886310cfe186c18c810b02120b1449a8913188a1b841e1424d814e08be10e8846814f101c053422781da06642fa85331cc107fe64080a782b6089c05384f103fe0a6410e880b04ce03b46f3829710ba20ec0f08ac90d2229fa0ffc3d70bfa13ac1138299014e087427882670aea379c140829703fe093440141ff84ce08740ff822f081620c2126c40b049915d61338299043a05cc2f585ef0bca17b42ba885d054a0a04154818904ba097c2eb86f1100a1b640f08523169e14d420588088baf099c6c345758bca0a5c15244eb844e029c10e885309e217946fb84ea845f06842fe83d7045d13ae42c83d70bfa0a64406826709d5089e053822702b60874421423f8bca065c5f442278c86029c42985e5044e136426d8df7047d09f629985fd0bad08fe0b985e517d20f5c2fe81a1043a179461086ef0de2116c1338197045e200a113c5e51bee089a117c23f1cbd089e10e85e5187620320cbc5e50bda08b4154818904b9029e0cb829910a613c40b9822712721dcc3ba88b909b2137426d845b0332099c14680ed1252106c053890f021208bc4148c6b052e245c53c813504a2195c31c81fb02a108be14c88b901da0a342f585e500ee396448b8297054e061c647827d045e07a4034800901f229c2053c4f1044e214c49c84dd032e05cc26d84d90bca17b40538df71051029e494841b053222e4076828d04ce23740e282a9054a062414b825d122e15d4053810b1ca624ca113c197053213c40d085fd07ae)))) (q (q (ReplayFast.packedGroup 6 0x7cc51f43598bda262c1df831b07ed0b9e20a83f90f3900be33d83f9083610544ad867b07ba00bc3458413082a0cac2d182b912e20d641b0879d12ce372417383b905a2167c2f883ff130614c4305898085cf3724190832705ce064c3f0845a92e3106420a89708b47106420a89b50cf61a2c4c885a30a6e263a1fbc18f0326371c1fb49b58cf60f74195898b136a17b42f5831b1a820efa4dac32b0cf626d40c989ae936b0cac1ee898b0cf60efc2f4831d135f0b94324431d83220c741fb498b877a0eec0c985ed064d25f6201898a8cf71a0c2018683080e1a2c20b8965082e14dc4be43dd87ba105c20a867b12ed267e19083230bda264e0c983c28cf70f7433d841507fe260a4c8c419082a0ffc4ce467b8cf614dc34545a788f20f0a0a4c1490b4d19ee33d899f13220f7420a899307be26ba4c9c3ff132526be4cf83dd07f60fb24cfc3dd0d0526461ee868b082e105433d89af13220f7c299899e935f0fec1ee841512cd19ee20c841507ba25c22d1c419082a105c1fd899887bb0fe4035868b07ba0f84203841707f219ea2cfc59f0b46116a4d6c4dd0c9125be470891c8e6302541934689882e10541f089768d0b38ec24e8479064d1a0e20b841512ed19ee4b2897d0a6225ea334c0091b51157623b855d08b50b7627782dc83e707cc4f94623805630b202ec05d066b19e415e42dd8836105425483350d0a19ea017c02f05ba118423286690656036c27786228cd31194230832b13e6036c27a8623882e10544bf83f912f10b76017868b08c20b0416e8385882e1054200840912ed0b7612580fd13b500be017838505ba0bd450142dd88ba0b745044385805e106c20a8a0b070a188c34189d50669188e33884a9086f0bdc5014385805e282c10389bc866f03746c042df82d61cc216ec9eb03e7106c20b841509ea0cd434186890ce21ae416e84371ae501ae20b841912dd00be017848908d201ac49684f5061626e2035c2bd0cd21994058867100ba0bd44f6405d8836105c4e5402f8d16110c017805d08ba0af4332867100d626d42548995135a26bc1fa89e904962692035c6670d0a106c20a82df066e02bc05186650ce212a44ca844303e6092c03589c30c4626da035c06b05ee275a035c38500d601a44f3462393ba26fa1c2c16d19f90b7e33480b313e501764d989951466110c20c841505be27a44ed837d05760174335837f0d32188c51c42df8836105c1fa8a1f057a199433884a905be28fc030830b138d00be017868a80bb105c4b2402f80ba110c20d8419141a00bc01e83850576199430a86710d1a0b2425489ff1426283c4ee89ce93d30e2c64b4385941a00f4017805d0886106c20c8371057a199430a8671139e0b2425489e9070a284a506ca0d1a26273a4f4c36906ee28c46be8a1c93bb0e2c6be49cf80ba24b4279824b139d01764ca82bd0cca19c430a8a1508ba28d450b805d0496277202ec447088a106c20b802501be008402e82df144201ac03889c903e227a250bc41b083200bc01e82c9142d285615e86650c2a106c20c824b13b62904017803d05922852520c99514660af43328671088e1114221841b082e00941c580df192e00841fa805d05be287a506c0a30cd127fe20b84190a320d424efc06b0041275627989ea932b105c20c83710a32265415d4385849627541c28d4c932b31d41a8468b93fe265412189de80cb019403586488953106c20b84a905b9188e09083da8097012c311868a858f106c20c82c69397018416f40d1882e10640688352932b265450689cb14822896230802d073a30b24e5c995141a297c51289cb0d06106c20a833509ea27d24e5c41b082e19c416e82df0952018452183091395297e4ca82f114190b3630a82cc9497106c20a895a932f00cc16446698836105415e8669066d26564fa841b082a0af449686670d0a088c19b492d8836105449649758c0a0a924b1c5390a7a37224a1c55b0be122f626f88bc92830d0c04986cb1267011c499493d892a123c22d493b82e6309249cc1fb03da2a3a49bcc1703a124d6125823d15c924ce24282d68fc315841e047c184f2346a29ac7c10f8614d43f047c18a6e14cc3e0493184f20a6a294c011012e073c36545258a5214942f8492f8aba17c429483c2925b0af4334833486bf2e4c23c835f008e1b2a343c47b039d19a634386688a3f0d1428a451d8a3e14742f8492b83360a4c03b8156925316442d4491f811a32a248ec45d0939246e2ab855508b510be2ff81a3066610ba48cc02b1aad245e6e8849c90cb2194252491589a2134c48e424d849a14d4299896c88fb33e410d84e908f9243e10b8021163600ec10d464b84762bea27cc4d309f2192c106454988961522448c041064121960ea847b09390dee448886506f52436225835e91c310fc22484cc91bf015401b803d064d010616c80410c91206e0cd829300ee206a46ec4af0999236e2f585e10a1d22fe2f585e10a25165e24a848f0b2d18263048c30917b126c45dc6070a2922e623a8d6c916f2a740f88b4290f72a3443d486182da218245ac55d1cad22ce1328b24915f159459a48ad890a3882455c03d11bd209e4138aac909b13fc42644ab87860faa170c80d0ada15bc5d44063857a12ac031830f05c12256005801300ad21ee43d8a7d03e22a7a448c37b06ee0de4571488b8f96) (ReplayFast.packedGroup 6 0x5c414a8a30879f34d413ec27d079e094c14c872e879f0a6439a427d8df227a422b84450b52159c2a286f30a6609f412987350efe0a3c1e78ce316fe088c3c443cf8036114c15a82b702e20a540f5887b12720bfc5c6427d8e9a17d4133819f056a0ae46bf872f0eb60a3c1e7884f04fa1d64202875c8de71e3412987628b531bcc2d487628de7094c39a8a070f1516a637c89e90ec21d5c39785a9034e0a3c6f082950de61d7c3a783310bee134450b8a1482af28cc64086f913d21e7c3ca819b0f520a4c03b832f1bbe1a9431981571b861e3a38ac72302921c523c7c2b705721e3c0a4879a9467053400d800f010a181400d8453054a0a5c2e68a3183d621ea50fc2b5057204240858a1d8f0e35fc3e44a178d7e371250ac4c31a85284e37b8d7f0dfd283e50787d90bfe1f72507c5fb0bfa1f5a506c3df13e5281e0d38c569407099458b473f8e6a35fc39f49ff89a2202a4f9c55918bd27b6079853716a90f862ac83e118bd27a627482b5056e027c19449e789ba0c824eac2b5056e022404589d493bf0ad415c81090216277209fc13f183d27763c08d7f0f7127563d58bad0ed927462ad825d0312315a4c9c33d12651b6669f80588b872bf41258be08b6f170c2db85f08ca3118c4c943438ca224cc02c803d1c020d0c19f8c6c8ca30d0c01e8d03177a086c04980588687016469f80a7007a38041a181ab13a2194424086d893a334fc0538343066a389a328c1ab1b322744328843f0db127460d584490db31b646f146518ca2272c26646518c0a194463549cf835603224e5c34919a9271e2f18df693870cb447643439a7e129423c8ded0c12128c1a1860f184914fe30085850b1614fc1f249b9890215646ad49b5807a34b2304c4dd110906b60d68608935f12b425785f0814313c4050495592aa0a9a4cec4630a42152a4cccb21047a2baa4c9cc8508b612cc10c486991a203cc4344991895a12cc663498f88823592074c0e91879195e2ac86568a7b17b42f2858a8a7314e429e845a8b47182c2d1491384c2244a4c5c5e5198d25ee2ac83be92e3181c172496584361b2c0b98e4492c70e7c6d6406d896601b24aac18b04352546237848a929b178c2f6851480db368c0f3806d043524d6049821a925b12cc20f48d5834633b2469c1f9040a080c54f48a196ce08ec571489797562a840fb8b46900b125448d47c78896110c24e479d839e1adc01f821882af04d414581568dc31b84622442188423392371c44b0886128a362c3450a251a760e98575043518f614f81090c791a5626e833d0a291a2e30782a48d13238424f467b8c1e37da328c5b90be1177643f86b70a2908a614282288b53182c60f426f83ca01b413745a38ab6162a2cfc5ff085e0ccc637436586ca35fa2cdccf700f114ee2278447093913f649a8bb704762c22128c25117c513be4aa824d1719138622484410939104e30684df0be10fde24d8d8487bb327c28743c18032002407c43a78b0233021acc30f074e255a128cbfb06e22fda114c2630452164c2fa853304a232e219ac60f0a1d0946328865904a10c7e0ce8d088637062415441ff8d3a1a52095c1ff02550b9e2a0853b08b50b9664f851480d711e4169402f805e106c20b895907f201aa0f9c02313bd060e2c083ec82a71b8c2d5406b949600be017832b0306118c22f80db063e0b9419a818305ce0cac035841512fe00bc2318467063e14bc2ed817d02ee17542df81f30636260c200830d147616a450588c700ea1b741bc863902a5060e035831f030600bc2df83fb0a950cd6035802f0afe16fc63c432783560a8a18fc417082a0b9c4bb431d88be1272173c61100d5060e03586110d0600bc290806b0bca178419582e506420c74324414193260c9a035c183028201ac20a81f387f6259a0c1c6830283100c035841707f22592035c06b080e0502035c02f06d201ac2b38546828301ac2b38369005e151c20b8415083205041ff899880d701ac0a08419082a228420c806b082a050401788d30306235420b84011331060e20c841501de05341b4852f0bb605f40bb85d501fa060c173899c8307106420a87c70f92105c4cc84130b36258c4a1894d04c22742035c3f900d6050620b832b0282062c0f981830d0630c41f0897a830707cc20b841512ee05040c5832b18620f142b381f303050c6e017845f08ce13bc19a8a0883e707cc17283ff07f2104c017851d06d20c6c0f0854307da119c231845f140e0cd451d431b83e60ffc01785db02fa05dc2ea84150ab22f3c1fc852f08020f720f9c141032600bc29785db02fa05dc2ea84150bda0c7c1e081f307c2226420083ff118e260c173c29106b107ce2f6814103260c7c1e183c107f223f20a0c2e7065626bc17385eb03e60fdc27083af063605240a0802f0a5e176c0be81770baa10541ff83dd9306226446383dd12a11386195880487ef0fe417343dd85160d6667f84fc8307105c0c142e783e60f1420b868905ce25ec0c1c89704ce060a16ec45f0a85060e20b897b005e14bc2ee81770306175416e42e786d207cc34483ec85bb1b140778409118907ce0f98417082a25dc195843483e70cac4d782dd05ca07ca16ec02f06560d6429085ed18be138427282e708b507ce017846708be07cc19a8a0305ba282219ac3350952287c277892c83e700bc22f84631442)) (q (ReplayFast.packedGroup 6 0x1f42114c4150a6217d42c9829d0c821b5c14485aa83ff046c29885f50b260f2415a82b70572133c0ff8229133e0ca41958193084e0f0c35285e30d6216ac1408c1e84531ddc3d9876a83ff04e40d38593080a07fc1408ce083ff183c29885f507920f442d581a30dba1aac330842707e60c446fb86fa82eb18f43d3824f04521e1a086c24f0f4e0f240ba83ad0f92262c3e78787021a07fc35043ad8c7a1e9c12781750d9208a43c141758f5a1e9c31e85f50b260a742d683c902e9093e3d3863d0bea164c14e85ad07920ad415c8d7f0f5a093c0bac7d90f7a1eec3dc8139085e1eac0ba864509ae1e2a0bac6ab0d2e1984215842707e605d418783ac885f0f244f48157080a1db437e87bf085e134c625424f856a0ae46bf87ad0f4e18f42fa859308ae11142d687dd0a860a7415b8531049e1f244c587cf0d420d3c3308c0117f2191418a89f30f6210143eb424f8c7a1e9c29882b5057235fc12785f50b261b243e28139051216ac36b811b0cb2334c3b746c98f5a18f43d382850d92154429885f50b260f442d581a30dae1c0408d8d4702ae1dc426b87ae8c7b1f743d4428b8fba1ea42d6828b0c7a1c72369c431061918f614587d90f4e17d42c98135053a16b40cc89df02361db431e87ab0da6055c04486fc8da70f2415a82b705721b4c3de833b07f2267c19087ad099e1ba231ec41b14650a2e159828b0f4e14c422b84450b5a1f742a182b9003e053400780fb17aa09a414d40a9882a0ad415c80a90c7a1cfa45ec33b0f291f7620387dc8fb31e9c2d682b505721f623eec79f0b5a1e5c20787390f4e0f240ce87dd0e0921ae0ce8c9b0fbb1a943198e50821b0d3c08647d98aa2154c4ee44d189a2134c37d89e90de91f4e26884d30efe27a43b7477789a2135c3bb4749856a0ae42a8855314611ca618787288e572c641b88b028e530acc15a8b0d06e22c02392c2b5056e0ae45878b13061e2c2a391c0c1157d1c7e37c832f06661e5420287a28e0b17f464d408b8e86283c38281370116186a2d6c40b0b591c360cc819f0de116b62d687a88e1329fc50e459f8346167a376c2b7057219046a38591117917de22b844508a6113415a82b90aa2154c38f8d7f0e2516b622b84450a8a0ae4007801f081a03e4229828f056e284c14d81490dda133438485ad0e5614cc5e88243164d16b622b84450a8a17dc2d647098986100c39445f784ce37d22d6c5f70e921f4c3ee819901da164409b84c30b591bb6206801b001e183c6fb808505720adc509829b0292115c222854508a6046c0f4828f0792100c38487d90e1a1c8c39286ed00ee36da3ecc2670a6621aa384c3c90e921f4c3ec870900ee17e469d4a1d966e07c45484a138d1631c422b84450a8a003c00f840d01f2114c1478729099a130c2e1498b856a0ae42a885531439247e0db891e8bef17dc2fa87dc8f5b106420b87c48eb70a843ad4157856a0adc0ab408b811602244c54715856e0ae438a477f856a0ae43bf8d7f0f59266e15a82b914251cde15a82b90216042439b45738bfa0f2415a82b90ae6266c2a987368edf0ad415c87651afe1dba519c4d71af528c63e28d7f0f090c7e1e4831f1a1206843864a17856a0adc195832d142b19743ca4a0f85421dd608d8774917b1f3c0a4879087930f2445e879e93e71344269898b8f6227a43ba48bd917a262a1e4c98b08061c641e4879693171e641e289f313161c643cf83d70f4d262e2018797078a27cc38c83d50f4d22f61e687188f971f2c66f86fe8f67134c3d948838ab6161a435cb4f03e22aba427c0ed0e711f7e412886a8f871f0c54481fb16811f0e0f681f115351ed607f874c84b7156c12d478b82361db21abc419082e0d5a3b0c457088a0da42a5874c8ebf182c632475782361da43ab821d043e1be433d87a28ebb17e4661475b82361da23acc60b05490fde2ad83f6859b0b343324757856a1d4c15c8b7103aa090c56e87571afe1e643ac824517491d6615c8b9b08ae007c11b8b61046a09a43c7834f073e1e5a3abc017089a046c0e8461f989a0aea026c61f00991d3e2f485e10b0d1876309861d05791d3615982b906da2fc43a3cb2106e6303a39bc78d1afe1f3214fc29f05421d92397c3c51105101619e82b5056e279a0abc33f0cb9046e3978157080a046a153cd7f19020f9a113c7370e9608a439a411b83561d3462b825302b6331c153809313d20a8c13b801f0356005c6f08c810552283c39485e30bce065408d8c5f078a1d1c39c822704c61df23a3c78b0f6a1d243ec872b065a33c2394c7df0fae1f7439486530e8d1d36049815b043606ac0078d8f0e9a2f02113c77d0f4e1ea411387188e9b0c0406542a78356006c229829b03d6262c153472f82ae1bce3028df68bb30f946c183c28b530a3463b440582ae069400d845302b6331c0f58295054509f60ad8cc682af055c13e84050b521ce209fc295027d16a620784450812069c37c845708a61334200840d0de6152c11182b3057216a42ec87c302da1b92379c7df0fae1f443df828f18ae068c2c883d10fb917660d382b30572088c2d487c318ae234c372853502de2dfa2d4c22309860a3c2ec8d190f79101637c89e909be320418c873b0e861cbc197870d14061d2445e82ff0a550f3e0c58de084fb055c13e83cf0e1a069c22284531bc2133400d84531912) (q (ReplayFast.packedGroup 6 0x18a094c1290202126c3d1412983be040400b800f1a7e014a077c4d10792130c440401b80361c62045c6070936161200dc08b0036040422b801f046a2742045c2610ef9006e080860b00360a92031c55b04bd006e080860b1842018c08682b9056e0524140801b0e7a34fc38687410e9616441e484030e860914684401b85720adc0a482b502360434080860b1842018c0778d7f0f5a003c00d801f01f20a040cc80ed02ae0214094813701161cdc3bc870b0542022403b861b0c620542094c7710e02087403b8a6c811703b40cc83c9026e345c31a86310c6618b435286e70116287c20189de811704041e48129011601243ab83e3044e1bf409c861a82af34fc08040fb811218fc49540ef850203bc1308199053e04043c087850eca283420b81370f06345c08586311a7e186c04486f681df098439a406386d20434080860b02360ae415b814908ae111415a854b01de35fc2ad858501e20f2400f8369001e03ec3b08457088a152c080801b08a60acc15b81e900c61d8c69f849b010a133436983e480c70da415982b5056e0ae429b8b0916222c745868acf082210c4031872a81df098422b801f046604341b484450a96003c07d878d0e6a14dc077823715e104ae20b812a8273021c4ea410d852e25d2080c10d0e720f243d381390f3e04043c787050d4a18cc0ce85ad0f2e04dc2d4413f87921c8c3ab410d881e043209cc407021904ae077812a821b1ea43d383c908ae11142d685430272055c298813f021a1fac00f82b3001e0ae417f8268827f04340ab87a70a6217d409f8197083604e422b84450b5a150c08082b5056e0ae43c88a0f131605243e7892902ea1b5c376831517fe0bfc602410d840a04342c881010f1d04361e48457088a16b42a1813902ae1e9c298822904a204340cb824f062a17d420d82b5057216ac36b86410aa607fc6bf877c83ff0f2400b800f03fe0a143ab834700a5094651e8431145d093e1e482b3056a0ae4128843117e908a60ab87a70a6217d409f81970836040415b82b90f22283c4c581490f9e16442d586d70dda135c3ba41ff8b5a0fa20bacbf505fe2ff209fc3c90f4e04e40ab81ff02ea1a9c366824f0202115c00f82b7057208a4119828b0ef605243c28d07027e1cd2145c55304c63892114c425056a0ae46bf815708ae11142d685430792007c00783e70f6907fe12781390f4e0f240ba86a70d9a15cc133872c832f055c3d38229032e1e7c09c81010f4e0f242fe87a903fe05d435286b112521e3a0ffc1010f1e0f243d3813902ea1a9435885fd0b2208142d54197917a055c3d381ff0812065a0ffc1570272115c22285ad0a8604043d382b90f5207fc2988c06850b055c09c81010f4e16b400f800f056e0ae414285310f261f34396814908121f5407d88570e950a160ab813908ae11142d68543003e0acc00782b904d32fac60383730e56102407d422785421e2a0abc5ad0f2d04e62d687970656115c22285ad0a8604043d3822704d204e40ab828b053a0c3c142429d86e616b400f800f056a03ec586428b8f4e1ea42fa82b502ae115c22285ad0a860ae45fc8227061e28dc09c832b02020adc0cb878f0f2a1ce43cc83210aa2133c2ef415784521e9a09cc5ad0a6a1024113832b08ae11142d685430f4e0f2415a82b70572055c6078bf9061e0f9c1d2899f0271055e200840904d2089c22b84450b5a150c3d3837305160a741a781568517102419582b3056a0adc1878a19161a05b40b7830d097e0a2c3e7832f065a1c0466f87d085170c441f7834f0f5200bc15a82b90bea24a436b86410aa6262c197832d1336337c3e58d7f0f1109a613484010b5a14d422b84450b5a150c15982b917de09a415b832b056a2f9414e834f0f4e10240abc157080a04e63db877f0f6204e438d41578b5a1e5419582b5056e0ae40ab899f0dfe0a2c3e4429d865616b415a82b705721ebc2048157080a267c3e7870105170ccc445426988ae11142d685430f4e0acc15c826904522fba134c2b308ae11142d6854304d20adc19582b517ca04043d3828583fe065e15a82b705720e944cf877f0f6e1cec0cb871a84d3089c1958457088a16b42a181010f4e007c00782b5056e0ae429883750f2605243ea834f0f9a267c3db80fb0e51089e22b84450b5a150c15982b7044e14d45f34227844e1004113840908ae11142d68543056e093c11382b918020dcc588816d056a2fcc51183c918060cac159830d097e00bc19587a70b5a0ad415b82b907ce35fc4cf82690bea0a2c4c587cf050a1ec2145c7a70bea0a2c3898785034224a462a86ba85171e9c2fa802f0202154c09c871b0e2a0a16189884b125104e62a9813884d30f243ed872d0f1a17f40d08642849f16b429a42278f4e089c114c5310f51089e22b84450b5a150c00f800f056e0ae4600837301f62c420ffc799069e1e3a0bac5fd084d04361e482b717fe10c46014101821a10243d385ad05161cf422b84450fba150c13483c9003e003c15a82b902021d341538226821b18f42c9828b0f4e16b408687430e7a14c4142831e8273099469c410d8b5a1e5c200810d049e1e9c31e85f50b260a741e482b5057214c40ba8415023607fc2a785530e920f0c3b28139020a17dc0d08d0b08560a04351861b01120c9c37c41ff8236100411481ff0ee2135c26987af080a) (ReplayFast.packedGroup 6 0xc9c386c68b10211c2e06e80208e0b175c3ef4153826e16440a947018e0203c407987e28e031fc407688088dff365411881110dad021662180848dfb2ed45d546fb906e20a45cb46f98b72186a37bc4910a951bd602c86f19a7e19ec25246e98c16161a1c3c5e30bda144a100c3870486080236bc06304be11dc24e46cd84962282364c82b17150e76652839a870f0e1c1258200873734dc5ba43879a920e6c182830717a2081c557420184021b5c6a481fb073a0c1c53742019a920e74100435980f60c4a100c2f91a920e3c374838706b21b5c3648ded1a92009c3768305060e100c3668200870f0e1c6a446ed8936100c6a2435986b21ba66a4839b048a2c6236ec31507790d666a4839b0dae35246f68305070e0c1c1c782f102aa0ef41008245161a2c741ac8b108daf35241cd839d15a61b561228ae28da701ec01046cd80a6175c01c83bc8b530b9c2d446c98d920162100cb1f040229d2364c3070d9115fe26c857e8d9334b401b82f9139d1b0e47888f5079b0f3443646bb95562142358cccd00ea0adc0f88b3e8d5f205419788ec8d5b21244b0832f1305007e00f85aa8d572b7411d8b608d43183c30d42eb9332092c11d8bba8287050c121823715d1050e57a823b175d02760a1802080ab118435380270d420bac19f8329013a0152353c4dd1ccd1a8639888de8d3f23dc40a88f50e62270a045c49b011638dc2ab85550a9614aa34bc043007e0652310c6210cff05740ca4661873e355232bc0250a2119464a28265113119162ad85848853030c1e84339817e02e419c81948663117419888dc85af27443168527085106362f6848102fe0b5a022c18d0089190e0c68cba8a73063429c442b831a10aa080c18d0201046e0c6811a814306340504641831a26ba2dbc18d0b6d145e0c6851684df0634137463f831a24ba31ec18d1a6118d60c6891689e306342784525831a149228ec18d0a3918be0c689368c5b06344a14621831a375a30dc18d1ba116360c6858c8a4f063429343d1831a0f42071c18d01c50eb60c683ac8bef06345ee45f1831a1b522f3c18d19250c7e0c6831e8aef06342bb45df831a30fa2d6c18d189d14460c6851081b3063406c45ab831a17c20cac18d032916a61f98586867306340ae851080970c3c019804b067116960c6804505ad165e2258443094115fe26285128abb118c2ae457d800e319a2bcc3931ba906362f3818d055115ce01280f88abb12cc2e484cc8aa70da415d454d920a14cc481454b898a131c188454382d2016a29cc0230e22008405f84f0816f01dc05b45358ab2161a0d8cb5f047a2e6200acb77047a2d72006c751002a06c4006805303a914c6571823d15a1135e09b84d18c6624aa267c24314d9116e2318e6888b311742664045808a2ee2038c071097607a222bc09d0041114e456844d864a24ca222c033016618846ba442f9c6e143a215c47b0362117c2be85770a3a10a625c8310801f003c4b84427801e194220ec00f0a71104e007880485cf003c17341f3801e07ca208c00f0ab90f7600783dc85cb003c1724405801e243a03fc00f00fd0ff6007859687e7003c48d43ef801e24f21f3c00f1005051e007814687c3003c6e443df801e36fa047c00f011d0f460078c528793003c64243ad801e33ba1b6c00f193d0d3e0078c868663003c34f431f801e318a09dc00f02750c6e0078c26862b003c6144313801e1532010c00f00410c46007845a857337ec42f42b783da2a1a15ac21115190ace0fd81fd15890a9e2f58514853f06743ae429d88be22e2145c3df0cad0a163078af684d31074209425180d21f02127c02f13b108e601789ee846700bc5024229805e28aa113c02f13ed085e01789fa841700bc4e041ff805e28b20fac02f143507660178a26835b00bc508419f805e28a20cbc2670c5d06061488e5c82ff0254324417992ea11640da844704721d642a241758ece055e0d881b3042e08540a4c5e503160aa209fc1ed03f62a02095c00f012a04642b2825d084619fc03380c8825311ec0e98c94823715e42bf85f082031404284851c81ff11bc24640ef8aae121a054c36d0d861cbc3a3401f801e16842d2893c803704642b28e311a19005e08f812314b5003e38c812b0252006c1e4811b001e068455686a70d461a9435486af0c5a318431986b30bfe005c0bf81790302042408587d30ede087c356820b197a1cdc0fa81f70e1e103c0544017879204a409581a1155a006c0808e0301da34fc00b801f01de1bc414c870a803f04ac0948c6f0ed1003e007879e802f04a410f822302361bd2007c01702020f8c218800f003e03fc0958719032e1e5a00bc1010792005c007875700a606b417f813e825704041e48017001e0cac095875702ae06b4029412b865604a400d810107920ad415b814902ae0f841f187990eb61c6437c879702160cc40cf879507f20c8c204879b010e04ac39c41578f3e055c0944149865605240ba832b056a0adc50a417582520cb43cf4149856a0adc32e8101003e003c1f083e30f321c643ca879701fe05d407881490f35065e078801b15e905d6094801b07921e641fc879f02ae0f9438c83fd0216213c2144157942e1c7a0a8c49b03ad04a63d1811b0252005c22681d102021d4c24d800f1a7e07620a4c34f0e4904a6080860b023604a458281398636))))) (q (q (q (ReplayFast.packedGroup 6 0x99c0378d6908d218442d5856509d504463f2822310e501be0218e3307aa2ecc348864a808f024c4b282111396024c4b28211008601bc0d581950966014c104817510aa23846d08047192a110c2328d3f02220f9c08c8c8107d6349c27e83ad06cd0fce26f820902ea181c1f985aa8a3f0f1431d44699032088c480405388d2014a058c0b1016607b452244af895e142e2d0831088d3137c2344013800e004a27ec24d03c22b02273c4210ac20c42234c335083b0bfc66a43d18bae0fac55f42b58c1a147a0e1c41d1c6d04fe23f8261074501fe09f8a53024629aa02ac5630abe0c42029c20902ea010c02a807f03ae077c64081c303820eac3888a8d056a109c273860b140e310c02987c1004e16ac2aa89b9175a12ec64c83d105ce11a2273cca50957094c719447f8fda088c44d44278696351441b44058b6a16aa1e8c40501fa20e21d5c09f041e0b0e1a58d451555078e17185f70e2101fe02a8e2300a2013c1298d3f035632046fb860500fe038e0718ca480ff029c6638093041205d402180c11b9e0b0c03f81eb03c60a6a161c3eb0bae193c44781fd179902a62fd85fd12fd015602181df00aa119405483090586100c15b83ab1b4102a602a809306120bec4e7405583be08240ba804300aa159c0548c570c1606bc62181d7010a062c0e181c10432014c2598da30f82009402382710b562bb427e85891372360c5738369057633cc6a740a99a7e01560ef820902ea010c05380a9084e094c1d1826303ae32040e181c10e220adc259820f008e0f54299805507570a5c6218da287471c0c4a340a981520bfc63640e381c62524130889c81c7098c133888c815308240ba80a7126a070c0498991008e077c0278051198e12fc02182811b9e02fc496831307a207ac0718c81052a0a5c1f583a3015209344b589671186224c1d5896c856f32cc6a2834b056d0f560fd8aae825b0f54078812c888b07b45a444298b9a3682213c8470446261213bc89d04ee088c4d189a10302236213bc86310b6060440741eb841205d40f58315084d01be13b806f1b45109e13b8194880b1c0411183c991a221a4449431d8b7217142d54303876616aa13dcc4507d5051e0c7814704dd0896189808f00e507e63fd84aa834b2be45318121179902162738084827f049408f8b1e824f065418d862e81ff0a3c47d401380261012061c0690ae233f2042c5ed0bca05cc05384ad1c8a10742c240559092088c4c3404788c6109c23f84cc808702140bc81f903da07f40fd813f156a2d4c07f81270126010c10d81730792024c10d85eb00d23764681804717a600ac17e8201030e032c13d81a50a46369c2e140479666340c0518209088a38645324043810a049c07f81fd03f207b409f8b5303f62ad40218bd305fa316c0e9820106860152021c093014617c453283030186011c5eb80331ad60da411280290852010c310404788f608440498941008e10a42e1842b06390c0e2f88a650422024c051870705ee1922093c0ff03fa07e40f6813f16a607ec55a80850606340c093860109be142c4aa41279a062f6c3098bd304020bcc5328bd901661c3c41f835f024d184e5998d03041211145328031089b02cc6f544459bda18745eb4303841e01a418185710449049e1878bd681ff07f40fc813f010a08245ef84451a062ccc09380930436029c2b3844d0c8e1ad407f444d9b4a184c532888517ad111609381fd03f207b409f8b53010a07ec55a85f10c9a2f4c17e8a6517be2f6c2228bd705e61132326c5f114ca1934051833f0e0f37ac499803317ad193662d85f1841e00ec05f83d10449049e0fe81f9027e07ec55a870703fa07e409f81fb156a0c04093457180d217c40b2804307a10c0e67e822595fa090c5e14127827e02140fc81fd17be2f6c0fd8ab5024e2f4c17983250e1d049e27a81fd03f207b45a981fb156a082415e866f0c9a049c53280b30449049e0348c89024d0a8e5e2824b15e504fe1858085054604fc18186ca827f021415184df027e12cc0fd81f902f215c422e850508f60c4428e871c8ae30a8c26481f903f6021415184df0e360cac2b881c30a1205e42a581010e3b149c551457183f607e447d8c8119c623d4454886d01da15c238dc0850546137c66a45bd842211ec38d42a3864e0214151813f096602140bc82110b7a117423d84cd0e3712741f9831e8b7b16f439981df079516f60fc81fb010a16f4681870f15621806638834a8b7b04fc25981fb03f202140bc82110b7a2acc22e833108f6133424e851707e610ac30085868b7b02140fd81f9079606fc2de82ff156116f627a894711360984553447f8b7a1472151c2a312ea062c4b2413f810a04fc65a83038316338209fc1f9027e02140bc847f03f204fc0428cb306062d44387cc711a8911fe4c88cc71bd205cc0538e4508fe1074566470d876a0b52042c327010a07e4386870f03be075438d847b03fa07ec55a8db108821a2c152860b09391c6e23d8179188e12cc22e801100de079c1888ab70b4209ea387c08503f207f40fd870e8e33310c623470f9912310c62381271569021619381f903da07f45a987190e1e02140ea847b0d160a94305891c810b07e409f80231912021238cc1f90e1e077c0eb803b064e1c4409f43f78936181c63f83f70e2b179c0e847139b0a162423183f28e1f) (ReplayFast.packedGroup 6 0x1fb410e887c847f210c10e8920841308240ea41738d1217140b9422f86ba0ef20b9c1730d11073e22e826282e71be424f4129881603f200ec013003a1bc205dc1731ccd01be7008144803b004c69f80a7003a08bc0d580431bc201bc14a8013008613840fe86ce80df06ac6f080131a7e029c00e822f0252004c02184e103fa2a340f48c5d0012144200ec043025205ac0148d3f014e06ac00982df047e03f42888e47080606440c980bb012a007403781ce84d7229456185fd114d073e021816b1c8e037c2be801309c207f45c98db1039e31241de406f80de198a11fc1ab0126144206cc0b901b20c4a117cbc103a624d2094c043002619ec69f812903fa20e41218ca4825308bc00982531a7e029c49a81291c1908be0098d3f035637842708db1008607f448480131a7e010c0d58de103fa090c265420988f618ba0fec45d093a23842e285b90c69078e12880691076145a0d2ccb309d2094428b407f83fa01fc0d2415184a2390428b414580a6132c08f8908824f17b42f2858681d303a462240cb88f21f8204ec5ab0b5a142a048c4af084101be0418d1f0dee132414d85a104fd004e048806f00b201bc009867b1c4d01be13c809103c601ba045c023024d01be04e806f0c0609e404880130196022c28740cb813a1324037c279013a0244009806f019614ac045c08b1519032e224809c80df01bc1e28279013a024400980cb014e183c6218c47028a0f9c11f4145802604061178924819701bc1e2809d0122004c0eb803b028901be0378abf00de09e404880130e321f0a037c279013a0244009806f151a0cd4045cc43050d01be13c800d013a0244009860f0196335449d82e5014e136c26c8609011605440d782e70a4200ec037826a8197004c04882790e32027406584ed05f60824080855f067a378c235848a8203004c04882790e32027408080cb05f60824280860f09da35c435c866d07ce24e42a9824c8203024417d8209013a032c13c84ed008604042af846d09150406284800d02a226e42c284850c820404173845a84f334fc05389cb013905161fb81d6813b02740a2426f84c2086a04ecd3f0139098e32084cc813b02740a2c0130da205120f3c26719490276640809c82eb098c43c409d813a09e41e88279013a06ac5468ca50086079c1388295188a223c69984f5002605d20f3c013151a075c6ae811904dd06ce25c81e6828b004c694409d81220d9c04e80b9018202fc13c814503660b6439382990cae11543a2414584f202441b3804f013a010c05384070172030405f801309fa0b6455581cf0c0a0a6432b8909028a387c4124145817202fc20380c100ea0a041e285bb0b560ecc1db87310a7234940a285630bfa1b7c4514563914a03b446b44fd852e35421b3c09103c7008c02181279c1e310c0f1409d81220304027802304f2004c0218d8903ae049c16c84cb013a223a0a3c07b0629049e05c80bf0046051c6d88069024d09e6009804306ce0ae427e85630b920a5c66c82788ac7004c1b380911886311c27e82b908ca09e227ec3670ee602421b3c04306ce17146fb436780262384048804f03ae07446fb85e30616014417f8c81008605544e7825d06ce09b427e455f83da07ec54244fd881a0fb427e44f380862a34652827104c2274410d44eb8c06143a265c1fd03da2d32241c05b00d20a540f244698046383c321446588c6263c266445581da24221f3c51d1a3902760d580b907ce01ec041809d0329111e22a84470999112605383348693204c13087e48123004c04881df062d09e649c80cb0ad61c2211fc7c3019615a449c420983da07ec54141e784f2079a065c1ed03f62a2a048c209193a020c1048b570412327410484c90412004c68f8043053606ac1a48ccf00f602040c382a719aa032c13f823f012206d4010442f8c0e10ba153c5e1054d086e71a821a843f38a4111821f1059107670a8223043e1f9a0cbc1971c2a03b46f8421b906a087448841978446087c4a7417582ea086c0cb89851136280c4a34197843e21f4485819712490f3e133847e813b027414d43679bee178c3028e4304ba0a6c115808e85b31aec27984f503da2d6210dc921043e25fa104c1df0026389a0e7c3eb0e0905d6458821f1191049e224812680a707f439040138026014c1e78cb480a7014c1e5801304f9011e2f4827504b9004e02981750686011c0218209039e029c0098e011902147c55f83eb188a09c437040138022004a104c05302ea016469f8209008e038a104c17500a6010c03482e3004638046c78e090bed073e30589d10c8a315c0e78271034e16d414d417582ea2f0402380530412182c5f683ca8413029c19a83ca839f182c62b8c330c5905d6706804702ea084c19a8053079505d60ba80531c1a1b2c1e54175808e014c10883351c1a0f2a042c2d9175901be6bf83e4808f010c02385b90b8a12cc029820902ea132426582971b46004404b8085041205d42d5821b00aa01b624181ce808f011c26f841c808f011c0298da108c605cc221881f11c2010c088806f052a368c496806d002200640e7823513a2241c299826707a901be0888da108c605cc40f804305361ffc138827900de182c31685ab0ab20d9c640846886cf03b4232822311fe0d9c47344659026205c1b3c2611b3501be08880ed0332241c2fa85330ca6)) (q (ReplayFast.packedGroup 6 0x9460cd86f683df004c0f7415782ae0d3a05ac013016909260cd854a8227044c145419b8cf6003207dc19b01f508fe0f187ee84630a444f6422f95a6092c5bb41f1958e07c45364223848e092457d4085802602145bd421f80262b841038a6c835f19ec00681ae843b2b741258ba484370c341fd82e8843304d468b41fd84ba390c18d409d8c0e06d427f809c83db14941df41e38f4a1a0438b41cb878a20820e4cd27112a015c1f585f7115623f40a541c1862a0efa0d7c36d04f1069627385aa832f00ec0c3869681d703ac366418189be21fa0bac52306d905ce2f381ca828b166c15d413f915221b447d818111e9047e2fc8c68822325342c5400f8c0e253400784630b09040e2b084868203044c11740e3954207c45a340d98616033205dc013165101be009806e81630114386819480df01bc5c24085840a2e8a03fc01311a62a4c1038b7c80df004c41840558026225a029c013166e2dd40fb8a908087097402a85e30bda309200ec0bf01b1004e058807f003a01bc021801300a605cc408860b0552062c426821880ff004c021801d00a601bc03f808503fa022c05881af056d02c6021801300a601bc22e8428810b004c03f801d00de010c029845d010a074c20e80b118ae022c0c487090dae09ba058c06f0026010c0fe8052810b02146d0407f80de004c029801d008602c40fe81af00fe32cc129834b1a8a04fc222407f802601bc029804303fa07545038493016201fc53f80bb0b02091449c40bb802601bc02983310c16117400e800d017603f42be85a903a212b431640bb80de007420e81ed14aa02ec0cb8aca8177048c0928a4e816301bc009805308ba007400680430966368404285bd03a9021614b8cd880df01bc00e808500b101be042806f0026014c28282a9031632d4436818900fe13fc283845d003a003435880b114fe0d24262826700aa207404ec52707dd024608b81930c910216009805308ba010c00e800d19020c642828085098a13fc24d83eb09220c4421085b90822027414d408580de004c02985050552062c65a8c81093601fc08087c280ab015412e406f80de37840098043003a0034029818b0d9611ec0c4845d09660c4404284b309fe141422e8091194e1f0416b8528810b004c365847b036e320403f805309fe1414283801d001a122424d82530d3a021431f83eb0bae1bbc3f68847105e1664421406f80a612cc021801308ba00740068c4719b206cc00882970bbe1a84209805503a2014c00984ff0a0a0f9c03f801d02ea0f5405d806f103902ee62181d48123141422e83f30c36329a042c4ff0a0a141c22e835f013e3234048847c80ff0c2c029406f8a66238a029c05300de00741e5406f80fe182c042806f00a6007400680130086320426f8495091e01645468a4d05ae14a43e085170b562afc6528559024a21c41e6886e80ff014c00984a500de0214640801300fe0fac02986e3003a01645268a8d0086329405d8839023e21b205dcde103161b2c0d3857d0d0e0cdc622407f80de014c55f8c81107901be04280e30026014c00e80430c160aa40d2811100de36cc081807f028a15ec12880bb0b5501be029801d0086004c07180850c160aa40d28111031600440348e0700de072416f89d080ff014c00e80430026038c042860b055206940888db3020601fa0d2c18b0c16003424a848f09be32d436582d70a86001c343410385c611a2071c0850026014c11f84a4810b014c00e831680a7004c08184990926014c071801d001a010c0d28a8d010a15ec6408a07084e13a428b831f126102160d28a8d0026040c24c849300a6038c00e8c8118ae182c213818b09d2340c0e0842b0b0e15542ac8c9901090696009810300a6038c00e804301160754640821b03c60694161421b803a038c23f80430026040c00e805301161264249800d00fe36cc0b58dcf0cd2179427185a883cf0d8425a41039902040a0a8c2710462114420f41038206038c00e8ca50956014a081c01d0086022c0f383c501c6007402982531c6607540db807500860fb40a88295052e09dc1fd821b0206210c111897e843700740218281043a088c13541038bfa0074009848902060e8a0f3c0e3003a014c02180a71b9e36cc03f847e82a3029c02980e3003a004c27083ab083e0862029cc81003a038c021805302a2315c3058c430316022c5468427036601c41438329137216aa0a8c0e302a2329400e83cf057105460298043003a022a029c01d01c6004c0218053083a05445268a8d194a06cc0928abf0a2e13cc42e415181c60074029841d0026124c02181d503ce01fc0a8814483cf36cc16f801113a20742029c053003a038c15c81e70839014e00e80e30572014c021841d043e132c0a2826505be09ec10d421f803a107415c8043090636c46a880290882114414a8297032e087c2a2853304ce2bea029c01d01c6107400e804300fe36cc034805309960494412421d8fea1f8c6db87f681c708741298013093609fc071423f86020a1210ec23f0026126c053821c847f004c24d823f07d6010c13f8a8d0366004c24d80a7194a05d43078cc8847f09fc009849b014e2afc080821d8c1a1b12080c01d04c608741eb8100843b007411f4175803a38b410e817504ce244a0bac175111109fe009849b014e183c180851284f312f41884263803a) (q (ReplayFast.packedGroup 6 0x7ce21f854880c303046ad8061089e07ca02bc5e90bc2015a0e0c01906ba070213fc1bf1a0508f65d2823d16c1028e2c980a2844b02b453941f1802607c2058c0130161088e1cf8d66842712dc10941b5836a1c2a0f5c1eb03d103ee028822481ef0a8407d40f581ee03d401042138426317209ec13d04460a8a09ec2430482091457f4073827a01ca10ac933064a085206fc0df0db9096e0b3815f0bed08760058aee82af357c6598156813711f404d809f05a9055e0ab8933087e36e210accf9187a357a0abccb31266055c486821483870bd419041a7849a2e920d2c98713060cb44b0413f902a23dc19988f48133026422b410387c20b4408140ef8bc617a42f681a4802300446d140b7918e0cbc46040b1834602da035c3011915011602281950b4a02640104063801637ca029c4f119f900d606e863c801f32040098053006a01ac12d86070ab6161429180630326162c0c4818f115e19ec006813f052e118c007836d062203bc19e80b0827f181c2ad85850a46162c33d800d07ba15041f2406b806a077410e84ed00d504e62c6867b001a136426d81c2806b014c303813900a6126c10e80530c0e0aa40d38289002613fc0298495091e126c13f8b710af600d409f428980a6181c15481a70d16004c24d80ff0af6125424786070cf600341448503003e0c7c14d42898cf630d41398b6e836729b40578ad880a7075407281b300a6141c144826f04fe004c5b88b6b14b22cac1f6803106d235aa144c30b00a5079e33d800d03ce0db2029c053036713b4009806b96d62cac4a88b7280a701ac13c83eb0a06183c154818b0d961a2c14783a50026014c0d9830305110a3e3078c3704f20fac1d282a9034e19ec6c98b9300260a265b58b2b16da216415e406b8c1e0aa40d3827f0cf6144c61a806b09b20fb41f583a500262dac59582bd0cca18545d88b6d172600446c9821a84ff0f1413cc1d501fd091e3078bec83db032c188841103d901ae5b88a61166200c45e3844d17910106020806a802f2d2c123801681ff320407f427791ee130c47d425f9266097a098c131175d09ce35788f483ef30640fb824516fd005e5b8801715b9020604086d284df29243f98b6e84db186c188425f915e0b4c6e6848104bd099643688e504ca23e212cc47b0f39091e092812314a1045608a86b6847f29741038a468407226c261889e82eb155c1014131847a2f2a07fc0ff01ca08fc07fc26d0c1608742d1855b0b0e04c4136852f0ea221b447a82610342239412381750b6603fa123c45f1cce165c25082590aee11ec12388148263182c09885870ab21b0a098c26d0d8621b447a826107a6239409888ee84db08ec36185590dd221b447a83d311de004c1cf8b4a81ff23ec07f826c82eb117c2bb817513a109b62c78d0884b3117c244852f1cce165c25088f70aee11ec199858f04b6096437f859d11f50966009828f098631f435f84f6848f1d7c12d82750dfd08fe41e823a81cb039447c423b80262dc210ec86d04c22392101c5550491024e0498c5c83ef30645b441c987c20c820b1c45104fd03b637580ed0509028e144811e80470cb44ff4005800a380401c805900460ce402c8d3f0026016433d8005017e38042fb8039007a02e406080a30046349c1938c810552058c2f185e5047e07dc1f583ed03920f0c139838301d507de34f8b9482d309cc07540bb81762cba0b1c16902c606520bcc0e104b1058621f8caa81cb099c43640058026001202bc4630c8216c4266400581ca22542b9800500b20314012805702c217da072c0591a7e039400280591c1603940028059112a05e46a9834703c22a6c56e8ba30d56091c0fb8d9516f609c45a0417981ca001402c834703c20872072c149072222540a480e50cbe09dc252817881cb05241c8800500b20d1c19f80e50a3e080a072c14902623632070c0e501c206520bcc6ab02f209bc2b7887504c223a2101cadd04862dc2013c87b04e201fa002c2030df6004c013800500b234fc1938d1118f6033a002c00500b231b40388708845f224c07688c2804f08bc0138058845f01640028c6d00e234fc21a82770dd63494133870884070bd4002417995a608ec5ae4149819e08ba013c095139d00160028027068601640aa8c811a7e37dc2f18e30804f00140138c8100b2221c69388951bba06ac69f83ad1bde033e12186d480f30c8c0a48320804f221c02c8895011e009c186888700b222546ee81ab1a4e0eb469f86f315a608bc11d826d16b901b61218ad880c336346ad84e502fd001621a86d9000900d618f831d02f10016009805900da26d4013865d00f220f45ca8a9b17122e3c5968061055a0c3c01a82cb0eaa19dc04780cf000901e66d7806d84ee12941868059014609dc036883d17062a6c5d08b8f165a254415e8061104611bc3378667040609e42ae86250c2e17345d28079048a123412585330a9a18a443b414581ba1fe2036c05902aa028c13b803b08a6197402b802500da2e545c18a9b171e2b74375806101da03c40a2406d8396147c03642b38b8e119214bc55b0c8103ae075853085170d1c2eb408f811e273a143c07110f50a1669e88c684ff110c266427b85c220345b9856916ed09e60098a9b04062dea13bc67b00b109be56f823b16c5007e303801e84d70acc37e426380261b22096c2670259) (ReplayFast.packedGroup 6 0x105c20c80d106a60d440018001087610e416786750cfa0abc07983a1086d03ce02e89d305fa093a01bc41b082e106401b836b05f603cc1a9403780ba00dc180819e806f053c1b9836903f6035c3478673006d037602e820501ba089a0fdc05d02fa00a4180816d1b6a089a0bec05d0602093a0a7c2bb0cca185434682cd05ce0b1c068814f006f0b1c173805d040a05f40fd85811ba600744e68399006d07ee02e89db045227940608d6e82fb0b344d282bf040a0e6422f8581094e26a411b89a682ef090c4d4414f9362278c1618a3881e7000430f82c880bb0bb415183f900ba0a8c0fd841b082e0cec4be405d80ba0a8c0fd841b082e0cec20488ce80bb0a8c0fd82050bb6106c20b817d02ee175402e85cb067608c44c6405d83f60a8c21881fd01e6082c0a7805d13ad053e079820b029e0de450042a3882e10544bb838506060fec20a896707fe176c0be81770baa1054118898283fb07f418682a283fb1a0c0fd833b068e0d140fe42ed85da07ea186c39f040907ee0fd820a86130dcc06882fb8c320bae33582ba81e70bac20d841701e60cec1fc895881e70e1420b841512ee0fec20a830905f6274c46380f312cd0c2617c82eb84160bac1194303882e105446383f911890bae18282ea85f708141d082e885c70b9c16689e1058626aa15fc2c7059a26ca151c40101f9035e28d80d706ad082e10582a305f226f2151c20b05fe0bb44e48299137d081617d82f905f60b8c17082a306020bb44e489bd137e12a43388665057e26dc15d82e305460ddc4e282e305c227241028d1113750bee17182a304160bec18181d9061208cc1be8861049d0c26171830704150c0e1b8830285f70b8c10582fb06070c1c11942fb85c207fc171820b0576199433884a903eb0bdc0fa42e385c607ea175c20703fd0ba600989ea85cf106c20c847085c7081c17082e305f2282a171c2e105c628ec17082a306ee106420a82bb0cd61a641ec856d13f90b8e15182e1082e105402e8995144228d421883f512ed0b8618282e305ce017418582e085cf0bd417f81f483f707ec11c42e385fe08ca170c2ff04150b3620d8419132d0a8e00989f485330af433c84a8852b137409740a7814e04ba13bc013029108661418218814723e447d88f510da028c32988a8814723d414a88eb11f621b40d0883d04ee028a14ac295191108ae1ca8cd680ef01dc46441fd8696100c71e41018c1e04ba04bc60f09be1b2c4aa80970201002e005822b03f9037606e86608427348c0388212850f004c56a40bb802602ea126c5211921045623d8114847b186c2c5420d953e02bc5cb40ad815a02cc55e40238342130c01141f989a608320f3ca5916d62db45b982cd057906d6048871281971834065414789ba079a020c479008104be28a81a90a2504b60d083d30dcd024e17f84b301260c2c4e7410b8766026a054c2870619023e69f832b01520014028801d1b12042c6fb808f0bc604b400c81f90b2904b649981748217051c0aa408f86b2023a076c93303ad02a6054867b0dd6099c69f8d24815334fc2eb867b1a4a1bac02482a3015203b414c840d10a609340968c3919a103b633d80051a7e349415185510dd6042c05485d707d601440278049050a03b40cc812f0a5e004c56e823d078206d216ec8990fd21fb214bc309052d0ae611b82b884a308742bc41a9812206a41c980fd0122126c0d48409100106a664080910a0a13fc24d825107da0e44009852701d5047e2c8811e80731c4401d8174806f087438883ed182a00e401b81a90cfd073e22e88e1039e127216cc62b08be14841b642038cf6080a109c32104260c8a0e7c5830af6073a0edc1db01fd0b5e1e9886a85ab182c44140ef836e22ba048c507086a0bd40f685070a0a13fc22e867b001a0944262852505aa03bc04883ba85ab13fc28281ed04a21474293849b0026175c11e425981de0eea0f6c67b056d0046343801104b1024623c8041012207b2169c45f1ad90b2e2528ca1001d00b6016839719d10b0e0e980048573004c5b3429785fa036a06cc00501b109b6041807a8383117c2c0839103820b7210dc8af115a1b82100c29709d507062df85b30a3a09b20c6c3fd11b505d60eb800482031f0410985aa81c3077c07f40cb868230d205fc00501fd02e62c281750a1901ee00280cc803b34fc00e82b900f60014028867b0a760064047401d8572038433d853b09c23204002804f00a2008405f83ed07d60c54065801d012a02e410d401d990219ec29d800500a2013c01080bf07d60c5400e8ded138e07e200ec0050cf60ae429d8685139e117c00e82f702fe029c0a440e18cf6080423080950d0902fe08080bf157e19ec270891d0aea116423b85b6817f040433d853b000a01440278021017202fc00e867b0f8e03843798cb081c3038417541018cf614ec0028051009e008415c8c8103a6175c0f08315019604040e08ded031a340c17b8286819719ec48e82c30ff6032a161c53b09c2117448e84110b4d0ae664082b907da004c1c98def02910ae664082ff018a02f4060867b0f8e00140288013157e0784205840d196214440a442b780b203fa107c49b078d030e10780c2811b256c0468920855b1ff446542a39b3a255a076c67b01d90a861c7830c852f17942f585ce851f0d9462242098412077a144c5810949)))) (q (q (ReplayFast.packedGroup 6 0x4fc19580d8808707840d3403b860a02a417f843505ea00ec69f860b001a0aa40c5806f001a058c02186490231010e1ef853c807702a403c82ff00760acc13b403b812213140cd868b098e0c6430782a705360b9405f82a9195e00ec0c4822d008501e6089839f08160e2c17f82f5061601e469f860b024e1d3c29a85890b0e0b5415b80eb1122155460d86ed019501e603c809112dd01e621a80790cf6183c009851500da09ec26e8c2a80f323842238079012637dc0668ddd02aa31b40d5807b0116178c2fb8083028a24fa03cc435056e046403c821502ea077a08cc013008d044e07e816f1911040e29b813281f7260c1eb8267047503e6220845109620722012c21d004903de0098baa814302842be40f58cf6387a06ec3eb0475019e2c0806702c211dc23a80dc817338dc05c40c98656032201bc32b006d03ae2ab823c8033113c075400b8032002a078c013116d018601e806081d710fc08140b18162377c0bd84d10d49022e0668ddd01f5011e1a58d4500d900560458014806b17a4023803504b9037e305875913a218b413a80348197022c09840b98c0e02e2064c731011d02ee25d81ea8167053c144404188be0102036c06d01662dbc1228237173235e45af40b381921bec5bc896305be06c2056c45f10c901b60368b6e815317344ba405380a608ba053c23716c902860af81670329026628b80978c360102045c245057101062518007093900ae48c82f300560bf423086a7011605fc324804119460034089809881171a9c190408585f2003a031c06300fb001c0f6406f898a06d2031c4df1176181c031406980262b4a033c2d3000e0e9a017c32b005d018e17f8bec80a703c44194045975615ac5d3402187fa145a00dc55b02e500260ef8007800e0024010867b03aa0c6467d4009802600240d4839b0036081c267401b84862b82004c01b0352126c004805303c201143068af71c8204ba029c49b0352001c24884970036100c2eb8301070e0bdc0298117077e064c4d640538bae19ec006835b0622183c2bf400986020022022c34503c1002624d81a9000e124424b801b0cf600341c3800903c20f1c065860d022e04bc16c836d0a5a03aa004c1a90936001c2488497003622fc33d800d0806175c17b81af08a20d6c45a800904b1006e00381a9157e001c0d487df010a1aac33d808b00d209c40a881e501ee06fc04b4009831e06240c980450b49001e0038009072606a400d8301043d006e0038009072206a4125830104d5001e0d48007070e00241bf849b00a6006c03184dd019605041f5406387f60bdc6cb887a8037100c1b482a10c1e0e1c57b812f1c8201bc13182bb0cca38ac00d8e310c2a0e9432d8bb10175014e0d480f9000e03d4025c933001d002600381a90cf6057430680cb08622bdc20480a90012364c5c940098352126c003815d019610c430680a715ee101c0a180a905ee13bc0ae8431093618340538007035210cc57b812f07f2101c0a180a9081219ec0048067031e3904031805303de05a40a540098862183405380cb08662bdc05484090cf6364c03180a11c5630541d886e4800f001c19e8118800f002461780f5092e06a4183838f05f20bc461680071726012c03e80b3048609ba025c0f5035201f424d84ed02fa012c1038a948097012c1038a968097012c4144009985e03d424b849b035213b4183817702ca02b40b58381185a0fb41f480090c1a0d1406f83af025e29745cb8b8b028e012c5c840ad871e0be41f680ad01be29720b2c16515c105f606f83ec82ef126c0d4838f07da101c06f8143175505ae0d4867b02d62e741c78375108105ae24d816581be0e3c1f640ad815a08320aec49b07d902ce0d980b3044904660d480f98c1e30d2012c0251a26096c07c40f5829e19ec18c8cfb04ed037e3068345014d035e1c980c399020fb2010c49b004206a41ce8abf03a601f4092807f113a15b4111826a80fb004c11f4021804219ec67e80190042391a022c33d13590086248802102ca057434b867b001a01f407a80d6804305740b280290cf6003401080c301d2046402240c382ae030c6af402182ca057434b867b001a343401084df0c5d035e0d4867b041e2afc06b8d010fbd00860148d0d03a2373c06f8020829f0e442c0814f03e60e9a0a7c183080e050e24d85468243160414e84e10f8e070207bc25703a902de05b880681e719ec006836c8077075c0ef803b0e29000600080f681c700040c240dd8b82101206bc08502d62afa068c3a503cd03260098ce6810705d40ed405d831a18b201bc0cd01920254047402f8106393c04780cc8007004c0714001800200bc00181ac805f000c01b819f00ba08cc10b802f040a0e4406881d9075e09341b1814281a30c24127823701b90176068805c806f03cc06b803702ed035e079814f06f2048406b4037806e0174620800101e6053c1bc80d7024627e20a7c2e9060e0172079c17d00ba356410240d7883210541ed869905d500de00982388003017418082e10002017411981ff053207d2000c001040a119c02e862305fa0e340ec400180ba000401b80d705fa067a06bc05d006e0346015822b040900de01b82e880070c0402e4001806e0174000836f01e6000c06b830101b9000600080038d1e19cc01b805d060e0b1c1718a08800300dc02e82050836) (q (ReplayFast.packedGroup 6 0x44232400d806e23ea001c30b0022004c02380a905fe01b4109800d099a118c00180f10e1215ac03a8e37038501ce039814880df004c03c801100dd001e06b8583000e1bd4617800f08f60e4c28984df1ac60732005c00b05b9012e005804a80ef002c043407580163482006c00d01f10096005802480e7002c12840478016011a02dc00b04e5016600685a8803f003400f4055801a0f82017c00b0d21008e005805a803b002c424400d801a002e19380751902016400e802303561bcc6fb80cd1cca00bc0ef805500e6065c2f1808100160a6a00ac01503ed01d6011801d019a21b464088f50cf623dc03b88a900ea007407f83c50bfe022c03d8d3b11de0fec479408b80ee22a4140829318d623ea03dc5ff160e056203bc02304d90196033827880c30074689405d80ba045200dc6070022361463f8bed0035005e00b86030b960a9200bc06100263204008842f0402006401c82f9081636b41f6801706f6224a030c975000e001407f80131a220522010c043068a183c61d8009004200de02c8815115202c447a4021806e0024021801111f603942ad80210272091c10d853e80a3262407d889e806f004c021830100220e6a004c03900110006640803712fe000444d805100f500de4bf80611192226c01b8987021a254c09a800112d2098416b8219050623dc4a385d10c62094c32c8cd3124500de44d800112d2018409686a50c66232444d8037000225a414881591a7e01dc42240619136014601b800112d2103c4c3860b1842040c4a94037930a226c133800111362d6c061823a80030fec4bc8001026e1034464400188060004205803700c2007401180cd064e0a040b8805080c334fc07a4037806e00061fd8979081a232409b8061080625fc42281a30816261c2fc83690f42010c6a28077052624ac40d8153053e18c431b863909820f1434d8627085a0fc416d834d0a320c944918089000202d408280d30752019408e82b112e61a4c30c899f12f60efc087843d058a26142a781b909aa15a42394065820e226a030c40312fe21140d183fb12f2102c4c3832b06aa103435284d7119101464bf88c9053e261a01bc0230db60076640800500b200740ad80c8803b01640478095004600740d58037025633e40bc8060803b014402c808f012a007401181ab006e0c9c6fb85e502fe01940ba8cf90176055a01bc1ab190200da02cc023008500e633d8059000e00e40088c43048e0cd426c81e910f502160088af680e303cc00885128097340c023401981b6004601d8c8100e2012c195801905ea279c00884c91bc2062471880b9010a26742ec40718022012c195894c8023131c00384ff0a0a026400283050bd2001c27f84c5098e19ec006800f0596027400f89d10021012e17f8043802601b200cc019000e010a00cc00500320c14025404381da006600c800509ba0cf40804019801200644568305001d006600c810b0136340c1da82d11846097419e8c8d045a092200cc67b056e023412f8043067a0062021ccf901150066046825f012209fc03880430cf6003400c8c3d188a03a42968093062212c44d6819119b608d2049c091129a071433d84631a2a344c09e408d811624cc6af809f067a0bd44d64043817e02340458cf900860bd410a408d83da264c045c09103ad010e0488485126613741dc831d067a3614045860d04920d6c29080130085022e14a8932810f077c09f4085865602141f1808b010e023433d840b0d59023620581a4811702141f1808b081a0a12045c08507c619ec20680b6810f02141c883e3011613b4043408b87c60f14045808d01b6021a046c4bf01721bac6a2897f0332047c140875e811702e41fd8978810f34fc6a24085802614f445d84031a7e011a041c5cb050d013e2eb80dc8047020c027808503ba06dc6fb85e30de606ac18085ef1bca108c69f82f9068e24cc0e580870026008c133823b0b5e079a043c0131bee17cc37981ab009e031c0438bc1065619ec44d887d040613e2042c6f31a7e0d1c33d80a2810734fc33d84a5009e075419f89331bee178c17f8347060217bc0e58e31157d01ce0c38c590411015600e81d4809f02140608709017a0314027814d000a014428880830026033a027c0550116013c1a382ac809f022c02a828b011601540428005009e014406080bd018a0d1c0f1813b00e60bbc43d408b80aa0f14041801d0b11015669f8013010a09f400286f3067e0d1c041832b003a19ec011827b07d60154491889b12ba25fc70980e70d46022c4a34055868e020c00e833f0de6008c13d83eb1bee17cc042827d01820cac02a8921011a260c38484c30ca203bc27c4055867e021413e8915068e1bcc02a80228117318448f88ae80ab0d1c041801d04f60fb404280c106561c2402a81a1033a103443340559016209c25f856b00a9008e33d8985113a257c4c0802313110216049808501160304122839c8117020c10380f6810b024c04180c1002609ac54f82451a6d020e3798d3f02c20cfc1a3854707220e2417f80c11bee178c08b85d7157d00560a482df0029019e059800700ce0034090406780ce16046358c7880c7134c2fd84fa80bb156c35b40218a0e140c33d800d0c06001c02e802100c61bd435b808480f703f41e4806880e312cc0388c5d1359006622581c7003101e617f806c80df) (ReplayFast.packedGroup 4 0x2ac057803113e22e141558cf5057a254402685fb0cca191c0de81bb0212088436086c70caa038c45980d500bd00160068009000e099400280110739003601080091902183c01d805a800f002401c80ff000e00340078c2f0031003601c8007001a002407f80670eb2004c35b805d198a095401f80a10291003600480ff0af61d6400b860709be007c5df40078632181c0048695002e320402d800c800b00240028015060201ac003801980ce09da00ac0150602181c0888015060200640078607092a123c48c857f00b100663038009010a006c24a86b700ba156c2c3852300e10056009802b001e006423d80410029006600c832b0056003c0048013004206041328c23056a0344027402b806e002417e82c10086006401a80970056183402d4037808e0c040308009001e00dc01a82690c1a00f402b8009115a0fe414783e880c30fb402bc07d0031011e48c8296807b02142ee400b8bc2002a003c011000d00ee0088c36806f00441c34035802222fa005c5eb0069000e64080a90022000c0e7803a8007004c001806f007a018401b80110152011c2318e4500ae046c6d082ff061601b43e181f10e12048c005406f815200dc008804708c6391402b811b01c1011e03c80370b1201cc0088076806f02a401d806f006e004c03981de806f))) (q (ReplayFast.packedGroup 3 0x1c52e800d0022009403f4007801a2dd400a8ba30012005c5978007046e00b45b2400996ea002c0048045001a003c0534017802a2e8c024800903be2dd45d3800d11f2005c5c5846d048a33d45d58d4b1709005e024800903be003461188ad126632cc10880de802b012400483c501c1001e5c2800b153e00245d380071c31003e0138d9e801700440064009800a2dd4007848900920034120800916fa08dc1228b8b16ca2eac03286bd0a46117c056893304aa002c02a8576802305b4014802f004607ba007ca25001b2b841218b7480132e9c5c28009175609145ba40098066019c5ba8ba3024a0132003c46f014a) (q (ReplayFast.packedGroup 2 0x162128009001e0012004c94b1312000400e8333084a004c0068927001206dc55c889e801b1094006800f878a0142006c0010b3e0072002c01d00020ccc4c488d50d521acc3518c61002623ec006808903f20014031400d84a6249a005c001003a0a342e940058912295a000c00500010026002804a800f) (ReplayFast.packedGroup 1 0x30026001c004800509860002004c40f0816014c207812900d209dc1208082800b00146408982800b0014503800b1199))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19620 : (runProg 6 (evenMask 217) (s19620,get4 s19620 0) p19620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h36 h76 h82 h88 h90 h92 h96 h100 h102 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u26 (R u22 (R u18 Z875 18) 22) 26)
  have u2 := (R u26 (R u22 (R u18 Z881 18) 22) 26)
  have u50 := (R u26 (R u22 (R u18 Z882 18) 22) 26)
  have u86 := (R u22 Z1076 22)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s19620 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4753,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1092 22),Z6515,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u110 (R u102 Z2383 102) 110),Z7807,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u102 Z286 102),(R Z4959 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1500,Z6935,Z1500,Z1500⟩,(R u113 Z2634 113),Z3684⟩,⟨⟨(R Z510 u90 90),(R Z5307 u20 20),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z7128,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,Z2888,Z4032⟩,⟨⟨(R u15 Z736 15),(R (R Z5784 u36 36) u100 100),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z2164,(R Z7525 u88 88),Z2164,Z2164⟩,Z3111,Z4444⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1192,Z6623,Z1192,Z1192⟩,(R u127 (R u79 Z2446 79) 127),Z3357⟩,⟨⟨Z349,(R Z5043 u76 76),Z349,Z349⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6958 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2696 u100 100),Z3756⟩,⟨⟨Z580,(R (R Z5469 u36 36) u100 100),Z580,Z580⟩,⟨Z2024,Z7166,Z2024,Z2024⟩,(R u113 Z2946 113),(R Z4100 u76 76)⟩,⟨⟨(R u15 Z765 15),Z5869,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2182,(R Z7558 u88 88),Z2182,Z2182⟩,(R u127 Z3163 127),(R (R Z4579 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4861 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z6707,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,(R u113 Z2526 113),Z3463⟩,⟨⟨Z392,(R (R Z5149 u36 36) u100 100),Z392,Z392⟩,⟨(R u102 Z1755 102),Z7030,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u22 Z2762 22),Z3828⟩,⟨⟨(R u79 Z648 79),Z5507,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2064,(R Z7406 u88 88),Z2064,Z2064⟩,Z3005,Z4172⟩,⟨⟨Z949,Z6075,Z949,Z949⟩,⟨Z2240,(R Z7638 u92 92),Z2240,Z2240⟩,Z3216,Z4668⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4902,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1397 26),(R Z6824 u92 92),(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R u113 Z2570 113),Z3613⟩,⟨⟨(R u65 Z446 65),(R Z5220 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1894 u38 38),(R Z7093 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z2846 127),Z3880⟩,⟨⟨(R u110 Z704 110),(R (R Z5767 u36 36) u100 100),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z2121,(R Z7496 u88 88),Z2121,Z2121⟩,(R u127 Z3061 127),(R Z4248 u20 20)⟩,⟨⟨(R u22 Z1025 22),Z6255,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2274,Z7732,Z2274,Z2274⟩,(R u127 Z3248 127),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,Z6559,Z1129,Z1129⟩,⟨(R u110 (R u102 Z2389 102) 110),Z7824,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z308 15),(R Z4964 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1509 22),Z6941,(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2647,Z3694⟩,⟨⟨(R u15 Z518 15),(R Z5311 u20 20),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u102 Z1969 102),Z7136,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2899,Z4044⟩,⟨⟨(R u79 Z743 79),(R (R Z5788 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u110 Z2168 110),(R Z7534 u88 88),(R u110 Z2168 110),(R u110 Z2168 110)⟩,(R Z3121 u92 92),Z4460⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4809,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1236 26),Z6635,(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R Z2476 u46 46),Z3430⟩,⟨⟨Z359,(R (R (R Z5063 u20 20) u36 36) u100 100),Z359,Z359⟩,⟨(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),(R Z6975 u92 92),(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96)⟩,(R u49 Z2706 49),Z3761⟩,⟨⟨Z587,Z5484,Z587,Z587⟩,⟨Z2029,(R Z7293 u88 88),Z2029,Z2029⟩,(R u113 Z2955 113),(R Z4112 u76 76)⟩,⟨⟨(R u79 Z788 79),(R Z5983 u92 92),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2193,(R Z7565 u88 88),Z2193,Z2193⟩,(R Z3198 u46 46),(R (R Z4588 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z4867 u36 36) u100 100),Z141,Z141⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z6719 u92 92),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,(R u113 Z2530 113),Z3506⟩,⟨⟨(R Z403 u88 88),(R (R Z5154 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1787 u36 36),(R Z7070 u92 92),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u102 Z2793 102),Z3854⟩,⟨⟨(R u79 Z660 79),(R (R Z5615 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z2072 102),(R Z7427 u92 92),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R Z3015 u90 90),Z4184⟩,⟨⟨Z964,Z6095,Z964,Z964⟩,⟨Z2246,(R Z7668 u92 92),Z2246,Z2246⟩,Z3221,Z4680⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4918 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1447,Z6867,Z1447,Z1447⟩,(R Z2593 u82 82),Z3635⟩,⟨⟨(R u65 Z452 65),(R Z5245 u20 20),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1923,Z7100,Z1923,Z1923⟩,(R u127 Z2852 127),Z3885⟩,⟨⟨Z711,(R (R Z5771 u36 36) u100 100),Z711,Z711⟩,⟨Z2136,(R (R Z7501 u88 88) u92 92),Z2136,Z2136⟩,Z3085,(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R Z1072 u86 86),Z6343,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7752,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,(R u127 Z3253 127),(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4769 u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1168,Z6575,Z1168,Z1168⟩,⟨(R u110 Z2397 110),Z7846,(R u110 Z2397 110),(R u110 Z2397 110)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1519 26),(R (R Z6947 u88 88) u92 92),(R u26 Z1519 26),(R u26 Z1519 26)⟩,Z2680,Z3703⟩,⟨⟨(R u79 Z550 79),Z5440,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1980,Z7151,Z1980,Z1980⟩,(R Z2908 u88 88),(R Z4064 u76 76)⟩,⟨⟨(R u79 Z748 79),Z5843,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u110 Z2174 110),(R Z7544 u88 88),(R u110 Z2174 110),(R u110 Z2174 110)⟩,(R u63 Z3127 63),Z4500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1283 u90 90),Z6655,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u110 Z2491 110),Z3451⟩,⟨⟨Z369,(R (R Z5092 u36 36) u100 100),Z369,Z369⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6985,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2732 113),Z3771⟩,⟨⟨Z591,Z5493,Z591,Z591⟩,⟨Z2040,(R Z7338 u92 92),Z2040,Z2040⟩,Z2977,Z4130⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6011,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2219,(R Z7573 u92 92),Z2219,Z2219⟩,Z3208,Z4636⟩⟩,⟨⟨⟨Z179,Z4887,Z179,Z179⟩,⟨Z1364,(R Z6734 u88 88),Z1364,Z1364⟩,(R u113 Z2534 113),Z3572⟩,⟨⟨(R u1 Z415 1),Z5175,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1808,(R Z7082 u88 88),Z1808,Z1808⟩,(R u63 Z2814 63),Z3863⟩,⟨⟨Z692,(R (R Z5668 u36 36) u100 100),Z692,Z692⟩,⟨Z2104,Z7437,Z2104,Z2104⟩,(R u63 Z3024 63),(R (R (R Z4214 u20 20) u36 36) u100 100)⟩,⟨⟨Z969,(R Z6123 u92 92),Z969,Z969⟩,⟨Z2254,(R Z7687 u92 92),Z2254,Z2254⟩,(R u63 Z3232 63),Z4700⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4933 u20 20) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1478,Z6890,Z1478,Z1478⟩,(R u49 Z2610 49),Z3642⟩,⟨⟨(R u26 Z475 26),(R (R (R Z5271 u20 20) u36 36) u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z7106,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,Z2872,Z3980⟩,⟨⟨(R u110 Z717 110),(R (R Z5775 u36 36) u100 100),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z2144,(R (R Z7507 u88 88) u92 92),Z2144,Z2144⟩,Z3093,Z4352⟩,⟨⟨(R u22 (R u18 Z1082 18) 22),(R Z6393 u88 88),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R Z2318 u46 46),Z7762,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u127 (R Z3263 u95 95) 127),(R Z4744 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4780 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z6597,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u63 (R u15 Z2420 15) 63),Z3324⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 Z1542 96),(R Z6952 u88 88),(R u96 Z1542 96),(R u96 Z1542 96)⟩,Z2688,Z3729⟩,⟨⟨(R u79 Z557 79),Z5451,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2002,Z7157,Z2002,Z2002⟩,(R u49 Z2920 49),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨(R u15 Z759 15),Z5853,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2178,(R Z7551 u88 88),Z2178,Z2178⟩,(R u127 Z3152 127),(R (R Z4568 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4842,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z6679,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,(R u49 Z2515 49),Z3456⟩,⟨⟨Z380,Z5098,Z380,Z380⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7007,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2744 113),Z3799⟩,⟨⟨(R u15 Z634 15),Z5503,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z7400 u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z2992,(R (R Z4152 u36 36) u100 100)⟩,⟨⟨Z935,(R Z6047 u88 88),Z935,Z935⟩,⟨Z2229,Z7604,Z2229,Z2229⟩,Z3212,Z4652⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4898,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z6794 u88 88) u92 92),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,(R u113 Z2538 113),Z3589⟩,⟨⟨(R u65 Z434 65),Z5190,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1815 u100 100),(R Z7088 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z2834 127),Z3874⟩,⟨⟨(R Z696 u46 46),(R (R Z5763 u36 36) u100 100),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z2110,Z7486,Z2110,Z2110⟩,(R u127 Z3050 127),(R Z4228 u20 20)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z6143,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2263 u36 36),Z7710,(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R u63 Z3238 63),Z4716⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u38 38),(R Z4953 u76 76),(R (R Z269 u2 2) u38 38),(R (R Z269 u2 2) u38 38)⟩,⟨Z1482,Z6900,Z1482,Z1482⟩,(R u113 Z2623 113),Z3661⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5275 u20 20) u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z7116 u92 92),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,Z2883,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u15 Z731 15),(R (R Z5780 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2151,(R Z7515 u88 88),Z2151,Z2151⟩,Z3100,Z4368⟩,⟨⟨(R u22 (R u18 Z1087 18) 22),(R Z6459 u92 92),(R u22 (R u18 Z1087 18) 22),(R u22 (R u18 Z1087 18) 22)⟩,⟨(R u110 (R u102 Z2376 102) 110),Z7786,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,(R u63 Z3267 63),(R Z4748 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4755,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 (R u18 Z1093 18) 22),Z6539,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R u110 (R u102 Z2385 102) 110),Z7811,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u102 Z288 102),(R Z4961 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1506 26),Z6936,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2635 113),Z3689⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5308 u20 20),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u102 Z1966 102),Z7130,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2891,Z4034⟩,⟨⟨(R u15 Z737 15),(R (R Z5785 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2165,(R Z7526 u88 88),Z2165,Z2165⟩,Z3114,Z4448⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4801,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1198 22),Z6625,(R u22 Z1198 22),(R u22 Z1198 22)⟩,(R u127 (R u79 Z2447 79) 127),Z3359⟩,⟨⟨Z353,(R Z5048 u76 76),Z353,Z353⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96),Z6960,(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u95 95) 96)⟩,(R Z2697 u100 100),Z3758⟩,⟨⟨Z581,(R (R Z5470 u36 36) u100 100),Z581,Z581⟩,⟨Z2025,Z7170,Z2025,Z2025⟩,(R u113 Z2947 113),(R Z4104 u76 76)⟩,⟨⟨(R u15 Z767 15),Z5872,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2186,(R Z7559 u88 88),Z2186,Z2186⟩,(R u127 Z3164 127),(R (R Z4580 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4864 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z6711,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,(R u113 Z2527 113),Z3465⟩,⟨⟨Z394,(R (R Z5150 u36 36) u100 100),Z394,Z394⟩,⟨(R Z1762 u100 100),Z7034,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u22 Z2768 22),Z3829⟩,⟨⟨(R u79 Z656 79),Z5508,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2066,(R Z7408 u88 88),Z2066,Z2066⟩,Z3012,Z4176⟩,⟨⟨Z950,Z6079,Z950,Z950⟩,⟨Z2241,(R Z7641 u92 92),Z2241,Z2241⟩,(R u110 Z3217 110),Z4672⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4903,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1398 26),(R Z6827 u92 92),(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u113 Z2572 113),Z3620⟩,⟨⟨(R u65 Z447 65),(R Z5221 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1897,(R Z7094 u88 88),Z1897,Z1897⟩,(R u127 Z2847 127),Z3881⟩,⟨⟨Z705,(R (R Z5768 u36 36) u100 100),Z705,Z705⟩,⟨Z2133,(R Z7498 u88 88),Z2133,Z2133⟩,(R u127 Z3062 127),(R Z4252 u20 20)⟩,⟨⟨Z1064,Z6275,Z1064,Z1064⟩,⟨Z2280,Z7736,Z2280,Z2280⟩,(R u127 Z3249 127),(R Z4733 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1153,Z6563,Z1153,Z1153⟩,⟨(R u110 (R u102 Z2391 102) 110),Z7825,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u15 Z309 15),(R Z4965 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1510,Z6943,Z1510,Z1510⟩,(R (R (R Z2670 u20 20) u36 36) u50 50),Z3696⟩,⟨⟨(R u15 Z519 15),(R (R Z5433 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z7139,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,Z2902,Z4048⟩,⟨⟨(R u79 Z744 79),Z5818,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u110 Z2169 110),(R Z7537 u88 88),(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R Z3122 u92 92),Z4464⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1273,Z6643,Z1273,Z1273⟩,(R Z2477 u46 46),Z3432⟩,⟨⟨Z364,(R Z5070 u20 20),Z364,Z364⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6977 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2719 49),Z3762⟩,⟨⟨Z588,Z5486,Z588,Z588⟩,⟨Z2030,(R (R Z7308 u88 88) u92 92),Z2030,Z2030⟩,(R u113 Z2956 113),(R Z4116 u76 76)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5991,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2212,(R Z7566 u88 88),Z2212,Z2212⟩,(R Z3200 u46 46),Z4624⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u20 20) u36 36),Z4879,(R (R (R Z164 u2 2) u20 20) u36 36),(R (R (R Z164 u2 2) u20 20) u36 36)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z6726,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,(R u113 Z2531 113),Z3536⟩,⟨⟨(R Z404 u88 88),(R (R Z5155 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1788 u36 36),Z7077,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u102 Z2796 102),Z3858⟩,⟨⟨Z669,(R (R Z5616 u36 36) u100 100),Z669,Z669⟩,⟨(R Z2081 u100 100),(R Z7429 u92 92),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z3016 u90 90),Z4188⟩,⟨⟨Z965,Z6099,Z965,Z965⟩,⟨Z2248,(R Z7672 u92 92),Z2248,Z2248⟩,(R u110 Z3222 110),Z4684⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4919 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1469,Z6876,Z1469,Z1469⟩,Z2594,Z3637⟩,⟨⟨Z459,(R (R (R Z5248 u20 20) u36 36) u100 100),Z459,Z459⟩,⟨(R u102 Z1951 102),Z7102,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2855,(R Z3974 u76 76)⟩,⟨⟨Z714,(R (R Z5772 u36 36) u100 100),Z714,Z714⟩,⟨Z2138,(R (R Z7502 u88 88) u92 92),Z2138,Z2138⟩,Z3086,Z4340⟩,⟨⟨(R Z1074 u86 86),(R Z6363 u88 88),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7753,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,(R u127 Z3254 127),(R Z4739 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4771 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1171,Z6579,Z1171,Z1171⟩,⟨Z2401,Z7848,Z2401,Z2401⟩,Z3317⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u22 Z1520 22),(R Z6948 u88 88),(R u22 Z1520 22),(R u22 Z1520 22)⟩,Z2682,Z3706⟩,⟨⟨(R u79 Z551 79),Z5441,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1983,Z7152,Z1983,Z1983⟩,(R Z2909 u88 88),(R Z4072 u76 76)⟩,⟨⟨(R u79 Z751 79),Z5849,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 Z2175 110),(R Z7545 u88 88),(R u110 Z2175 110),(R u110 Z2175 110)⟩,(R u63 Z3128 63),Z4512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4834,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1285 u90 90),Z6663,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u110 Z2493 110),Z3452⟩,⟨⟨Z372,Z5094,Z372,Z372⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6989,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2733 113),Z3791⟩,⟨⟨Z618,Z5495,Z618,Z618⟩,⟨Z2050,Z7351,Z2050,Z2050⟩,(R u26 Z2978 26),Z4132⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6019,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2223,(R Z7577 u92 92),Z2223,Z2223⟩,(R u110 Z3209 110),Z4640⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4890,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1366,Z6746,Z1366,Z1366⟩,(R u113 Z2535 113),Z3574⟩,⟨⟨(R u1 Z421 1),Z5176,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1812 u100 100),(R (R Z7083 u88 88) u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z2815 63),Z3866⟩,⟨⟨(R Z693 u46 46),(R (R Z5669 u36 36) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z2105,Z7442,Z2105,Z2105⟩,(R u63 Z3025 63),(R (R (R Z4216 u20 20) u36 36) u100 100)⟩,⟨⟨Z1006,Z6131,Z1006,Z1006⟩,⟨Z2255,Z7695,Z2255,Z2255⟩,(R u63 Z3234 63),Z4704⟩⟩,⟨⟨⟨Z244,(R (R Z4934 u20 20) u76 76),Z244,Z244⟩,⟨Z1479,Z6894,Z1479,Z1479⟩,Z2619,Z3644⟩,⟨⟨(R u26 Z478 26),(R (R (R Z5272 u20 20) u36 36) u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u102 Z1957 102),(R Z7107 u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2875,(R Z3984 u20 20)⟩,⟨⟨(R u15 Z726 15),(R (R Z5776 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2145,(R (R Z7509 u88 88) u92 92),Z2145,Z2145⟩,Z3094,Z4354⟩,⟨⟨(R u22 (R u18 Z1083 18) 22),(R Z6395 u88 88),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R Z2319 u46 46),Z7775,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3264,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4781 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z6603,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R u63 (R u15 Z2421 15) 63),Z3327⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6954 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,Z2691,Z3733⟩,⟨⟨(R Z562 u76 76),Z5452,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z2015,Z7158,Z2015,Z2015⟩,(R u49 Z2932 49),(R Z4092 u76 76)⟩,⟨⟨(R u15 Z760 15),Z5858,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 Z2179 110),(R Z7552 u88 88),(R u110 Z2179 110),(R u110 Z2179 110)⟩,(R u127 Z3153 127),(R (R Z4572 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4845,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z6683,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,(R u49 Z2518 49),Z3458⟩,⟨⟨Z383,Z5099,Z383,Z383⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z7017,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,(R u113 Z2745 113),Z3823⟩,⟨⟨(R u79 Z645 79),Z5504,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z2058 102),(R Z7401 u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z2994,Z4160⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z6059,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2236,Z7626,Z2236,Z2236⟩,(R u110 Z3213 110),Z4656⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4899,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z6801 u88 88),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,(R u113 Z2540 113),Z3591⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5212 u20 20) u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1871,(R Z7089 u88 88),Z1871,Z1871⟩,(R u127 Z2837 127),Z3875⟩,⟨⟨(R Z697 u46 46),(R (R Z5764 u36 36) u100 100),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z2112,Z7488,Z2112,Z2112⟩,(R u127 Z3051 127),(R Z4232 u20 20)⟩,⟨⟨(R (R Z1020 u82 82) u92 92),Z6159,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R Z2264 u36 36),Z7716,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u63 Z3239 63),Z4720⟩⟩,⟨⟨⟨(R u102 Z277 102),(R Z4954 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1496 u95 95),Z6930,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2624 113),Z3663⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5276 u20 20) u36 36) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u102 Z1962 102),(R Z7117 u92 92),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2884,Z4020⟩,⟨⟨(R u15 Z732 15),(R (R Z5781 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2152,(R Z7517 u88 88),Z2152,Z2152⟩,Z3105,Z4424⟩,⟨⟨(R u22 (R u18 Z1088 18) 22),(R Z6467 u92 92),(R u22 (R u18 Z1088 18) 22),(R u22 (R u18 Z1088 18) 22)⟩,⟨(R u110 (R u102 Z2379 102) 110),Z7790,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,(R u63 Z3269 63),(R Z4749 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u17 17),Z4756,(R (R (R u1 Z18 1) u2 2) u17 17),(R (R (R u1 Z18 1) u2 2) u17 17)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z6543,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R u110 Z2387 110),Z7817,(R u110 Z2387 110),(R u110 Z2387 110)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R Z294 u86 86),(R Z4962 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1507 26),Z6937,(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2636 113),Z3690⟩,⟨⟨Z512,(R Z5309 u20 20),Z512,Z512⟩,⟨(R u110 (R u102 Z1967 102) 110),Z7131,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,Z2896,Z4036⟩,⟨⟨(R u15 Z741 15),(R (R Z5786 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2166,(R Z7529 u88 88),Z2166,Z2166⟩,(R Z3119 u92 92),Z4452⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4803 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6627,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2454,Z3380⟩,⟨⟨Z354,(R Z5051 u76 76),Z354,Z354⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96),Z6969,(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96)⟩,(R Z2698 u100 100),Z3759⟩,⟨⟨Z585,(R (R Z5471 u36 36) u100 100),Z585,Z585⟩,⟨Z2027,Z7171,Z2027,Z2027⟩,(R u113 Z2952 113),(R Z4108 u76 76)⟩,⟨⟨(R u79 Z786 79),Z5959,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2189,(R Z7560 u88 88),Z2189,Z2189⟩,(R u127 Z3165 127),(R (R Z4582 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4865 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z6716,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,(R u113 Z2528 113),Z3467⟩,⟨⟨Z397,(R (R Z5152 u36 36) u100 100),Z397,Z397⟩,⟨Z1765,Z7036,Z1765,Z1765⟩,(R u102 Z2782 102),Z3830⟩,⟨⟨(R u79 Z657 79),(R (R Z5613 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z2070 102),(R Z7409 u88 88),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R Z3013 u90 90),Z4178⟩,⟨⟨Z951,Z6083,Z951,Z951⟩,⟨Z2242,(R Z7642 u92 92),Z2242,Z2242⟩,Z3218,Z4676⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4906 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1404,Z6837,Z1404,Z1404⟩,(R u113 Z2573 113),Z3632⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5237 u20 20) u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u102 Z1899 102),Z7097,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z2849 127),Z3882⟩,⟨⟨Z708,(R (R Z5769 u36 36) u100 100),Z708,Z708⟩,⟨Z2134,(R Z7499 u88 88),Z2134,Z2134⟩,(R u127 Z3063 127),Z4320⟩,⟨⟨(R Z1070 u86 86),Z6283,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7740,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R u127 Z3250 127),(R (R Z4734 u20 20) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,Z6567,Z1154,Z1154⟩,⟨(R u110 (R u102 Z2392 102) 110),Z7832,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 (R u22 Z1517 22) 26),Z6944,(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,(R (R (R Z2671 u20 20) u36 36) u50 50),Z3697⟩,⟨⟨(R u15 Z531 15),Z5435,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1973 102),Z7144,(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z2906,(R Z4052 u76 76)⟩,⟨⟨(R u79 Z746 79),Z5831,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2170,(R Z7538 u88 88),Z2170,Z2170⟩,(R Z3123 u92 92),Z4468⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4812,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1274,Z6647,Z1274,Z1274⟩,(R Z2478 u46 46),Z3434⟩,⟨⟨Z365,Z5089,Z365,Z365⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6980 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2727 113),Z3763⟩,⟨⟨Z589,Z5487,Z589,Z589⟩,⟨Z2038,(R Z7315 u88 88),Z2038,Z2038⟩,(R u113 Z2958 113),(R Z4120 u76 76)⟩,⟨⟨(R u79 Z793 79),Z5999,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2214,(R Z7567 u92 92),Z2214,Z2214⟩,(R Z3201 u46 46),Z4628⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u20 20) u36 36),Z4881,(R (R (R Z165 u2 2) u20 20) u36 36),(R (R (R Z165 u2 2) u20 20) u36 36)⟩,⟨(R u26 Z1311 26),Z6729,(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u113 Z2532 113),Z3551⟩,⟨⟨(R Z405 u88 88),(R (R Z5156 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1789 u36 36),Z7080,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2801 u86 86),Z3860⟩,⟨⟨Z671,Z5639,Z671,Z671⟩,⟨Z2083,(R Z7432 u92 92),Z2083,Z2083⟩,(R Z3017 u90 90),(R Z4204 u20 20)⟩,⟨⟨Z966,Z6107,Z966,Z966⟩,⟨Z2249,(R Z7680 u92 92),Z2249,Z2249⟩,(R u110 Z3223 110),Z4692⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1470,(R Z6887 u88 88),Z1470,Z1470⟩,(R u49 Z2597 49),Z3639⟩,⟨⟨(R u26 Z471 26),(R (R (R Z5269 u20 20) u36 36) u100 100),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z7104,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,Z2859,(R Z3976 u76 76)⟩,⟨⟨(R u110 Z715 110),(R (R Z5773 u36 36) u100 100),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z2139,(R (R Z7503 u88 88) u92 92),Z2139,Z2139⟩,Z3087,Z4344⟩,⟨⟨(R u22 (R u18 Z1077 18) 22),(R Z6371 u88 88),(R u22 (R u18 Z1077 18) 22),(R u22 (R u18 Z1077 18) 22)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7754,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R u127 Z3257 127),(R (R (R Z4741 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4774 u20 20) u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6591,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u63 (R u15 Z2411 15) 63),Z3318⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u96 Z1529 96),(R Z6950 u88 88),(R u96 Z1529 96),(R u96 Z1529 96)⟩,Z2684,Z3718⟩,⟨⟨(R u79 Z555 79),Z5442,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1989,Z7155,Z1989,Z1989⟩,(R Z2910 u88 88),(R Z4076 u76 76)⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5850,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2176,(R Z7547 u88 88),Z2176,Z2176⟩,(R u63 Z3140 63),(R (R Z4560 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4835,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1286 u90 90),Z6667,(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2505,Z3454⟩,⟨⟨Z374,Z5095,Z374,Z374⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6990,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2738 113),Z3793⟩,⟨⟨(R u15 Z621 15),Z5497,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z7381,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u26 Z2981 26),Z4140⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6023,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2224,Z7587,Z2224,Z2224⟩,Z3210,Z4644⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4894,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1381,(R Z6781 u92 92),Z1381,Z1381⟩,(R u113 Z2536 113),Z3575⟩,⟨⟨(R u1 Z423 1),Z5179,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1813 u100 100),(R Z7084 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z2824 63),Z3868⟩,⟨⟨(R Z694 u46 46),(R (R Z5761 u36 36) u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z2107,Z7472,Z2107,Z2107⟩,(R u127 Z3045 127),(R Z4222 u20 20)⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z6135,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2258,Z7696,Z2258,Z2258⟩,(R u63 Z3235 63),Z4708⟩⟩,⟨⟨⟨Z247,(R (R Z4935 u20 20) u76 76),Z247,Z247⟩,⟨Z1480,Z6896,Z1480,Z1480⟩,(R u113 Z2621 113),Z3645⟩,⟨⟨Z492,(R (R (R Z5273 u20 20) u36 36) u100 100),Z492,Z492⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z7111 u92 92),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,Z2878,Z3992⟩,⟨⟨(R u15 Z727 15),(R (R Z5777 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2146,(R (R Z7510 u88 88) u92 92),Z2146,Z2146⟩,Z3096,Z4356⟩,⟨⟨(R u22 Z1085 22),(R Z6399 u88 88),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u110 Z2326 110),Z7781,(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R u63 Z3265 63),(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4782 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1185 22),Z6611,(R u22 Z1185 22),(R u22 Z1185 22)⟩,(R u127 (R u79 Z2437 79) 127),Z3328⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6956 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2694 u100 100),Z3735⟩,⟨⟨Z574,(R (R Z5465 u36 36) u100 100),Z574,Z574⟩,⟨Z2016,Z7162,Z2016,Z2016⟩,(R u113 Z2940 113),(R Z4096 u76 76)⟩,⟨⟨(R u15 Z762 15),Z5859,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u110 Z2180 110),(R Z7555 u88 88),(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R u127 Z3154 127),(R (R Z4574 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4847,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z6685,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,(R (R u49 (R Z2524 u17 17) 49) u50 50),Z3460⟩,⟨⟨Z386,Z5100,Z386,Z386⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),Z7020,(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50)⟩,Z2750,Z3826⟩,⟨⟨(R u79 Z646 79),Z5505,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z2059 102),(R Z7402 u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3002,Z4164⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z6063,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2237,Z7631,Z2237,Z2237⟩,Z3214,Z4660⟩⟩,⟨⟨⟨Z194,Z4900,Z194,Z194⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z6804 u88 88),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,(R u113 Z2568 113),Z3593⟩,⟨⟨(R u65 Z440 65),(R Z5218 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1892 u38 38),(R Z7090 u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z2840 127),Z3878⟩,⟨⟨Z702,(R (R Z5765 u36 36) u100 100),Z702,Z702⟩,⟨Z2113,(R (R Z7489 u88 88) u92 92),Z2113,Z2113⟩,(R u127 Z3056 127),(R Z4240 u20 20)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z6163,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2269,Z7722,Z2269,Z2269⟩,(R u63 Z3242 63),Z4724⟩⟩,⟨⟨⟨(R u102 Z282 102),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1497 u95 95),(R Z6932 u88 88),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2632 113),Z3665⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5289 u20 20),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u102 Z1963 102),Z7126,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2885,Z4024⟩,⟨⟨(R u15 Z734 15),(R (R Z5782 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2156,(R Z7520 u88 88),Z2156,Z2156⟩,Z3108,(R (R Z4432 u36 36) u100 100)⟩,⟨⟨(R u22 (R u18 Z1089 18) 22),(R Z6487 u92 92),(R u22 (R u18 Z1089 18) 22),(R u22 (R u18 Z1089 18) 22)⟩,⟨(R u110 Z2381 110),Z7796,(R u110 Z2381 110),(R u110 Z2381 110)⟩,(R u63 Z3270 63),(R Z4750 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4758 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),Z6551,(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R u110 (R u102 Z2388 102) 110),Z7822,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,(R u127 Z3295 127)⟩,⟨⟨Z300,(R Z4963 u76 76),Z300,Z300⟩,⟨(R u22 Z1508 22),Z6939,(R u22 Z1508 22),(R u22 Z1508 22)⟩,Z2645,Z3691⟩,⟨⟨(R u15 Z517 15),(R Z5310 u20 20),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z7132,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,Z2897,Z4042⟩,⟨⟨(R u79 Z742 79),(R (R Z5787 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u110 Z2167 110),(R Z7530 u88 88),(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R Z3120 u92 92),Z4456⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4808,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,Z6631,Z1235,Z1235⟩,(R Z2475 u46 46),Z3395⟩,⟨⟨Z356,(R Z5054 u76 76),Z356,Z356⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R Z6971 u92 92),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,(R Z2699 u100 100),Z3760⟩,⟨⟨Z586,(R (R Z5472 u36 36) u100 100),Z586,Z586⟩,⟨Z2028,Z7172,Z2028,Z2028⟩,(R u113 Z2953 113),(R Z4110 u76 76)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5979,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2191,(R Z7564 u88 88),Z2191,Z2191⟩,(R u127 Z3166 127),(R (R Z4584 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4866 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z6717 u88 88),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,(R u113 Z2529 113),Z3498⟩,⟨⟨(R Z400 u88 88),(R (R Z5153 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1786 u36 36),(R Z7068 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u102 Z2791 102),Z3831⟩,⟨⟨(R u79 Z658 79),(R (R Z5614 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z2071 102),(R Z7410 u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R Z3014 u90 90),Z4180⟩,⟨⟨Z952,Z6091,Z952,Z952⟩,⟨Z2245,(R Z7647 u92 92),Z2245,Z2245⟩,(R u110 Z3220 110),Z4678⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1410 26),Z6864,(R u26 Z1410 26),(R u26 Z1410 26)⟩,(R u113 Z2575 113),Z3633⟩,⟨⟨(R u65 Z450 65),(R Z5244 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1911,Z7098,Z1911,Z1911⟩,(R u127 Z2850 127),Z3883⟩,⟨⟨Z709,(R (R Z5770 u36 36) u100 100),Z709,Z709⟩,⟨Z2135,(R Z7500 u88 88),Z2135,Z2135⟩,Z3071,(R (R Z4330 u36 36) u100 100)⟩,⟨⟨(R Z1071 u86 86),Z6319,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2291 u76 76),Z7747,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u127 Z3251 127),(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4766,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,Z6571,Z1167,Z1167⟩,⟨(R u110 (R u102 Z2394 102) 110),Z7836,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u79 Z328 79),(R Z4988 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 (R u22 Z1518 22) 26),Z6945,(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,Z2678,Z3699⟩,⟨⟨Z536,Z5439,Z536,Z536⟩,⟨Z1978,Z7146,Z1978,Z1978⟩,(R Z2907 u88 88),(R Z4062 u76 76)⟩,⟨⟨(R u79 Z747 79),Z5839,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u110 Z2173 110),(R Z7541 u88 88),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3124,(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z4828 u36 36) u100 100),Z88,Z88⟩,⟨Z1280,Z6649,Z1280,Z1280⟩,Z2479,Z3437⟩,⟨⟨Z366,Z5090,Z366,Z366⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6981 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2731 113),Z3764⟩,⟨⟨Z590,Z5490,Z590,Z590⟩,⟨Z2039,(R Z7318 u88 88),Z2039,Z2039⟩,Z2965,(R Z4124 u20 20)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z6007,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2217,(R Z7571 u92 92),Z2217,Z2217⟩,(R Z3203 u46 46),Z4632⟩⟩,⟨⟨⟨Z173,Z4885,Z173,Z173⟩,⟨Z1341,Z6733,Z1341,Z1341⟩,(R u113 Z2533 113),Z3564⟩,⟨⟨Z406,Z5167,Z406,Z406⟩,⟨Z1791,Z7081,Z1791,Z1791⟩,Z2806,Z3861⟩,⟨⟨Z688,Z5650,Z688,Z688⟩,⟨Z2084,(R Z7433 u92 92),Z2084,Z2084⟩,Z3018,(R Z4208 u20 20)⟩,⟨⟨Z967,(R Z6115 u88 88),Z967,Z967⟩,⟨Z2252,(R Z7681 u92 92),Z2252,Z2252⟩,Z3225,Z4696⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4931 u20 20) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1471,(R Z6889 u92 92),Z1471,Z1471⟩,(R u49 Z2598 49),Z3641⟩,⟨⟨Z472,(R (R (R Z5270 u20 20) u36 36) u100 100),Z472,Z472⟩,⟨(R u102 Z1953 102),Z7105,(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z2871,Z3978⟩,⟨⟨(R u110 Z716 110),(R (R Z5774 u36 36) u100 100),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z2140,(R (R Z7505 u88 88) u92 92),Z2140,Z2140⟩,Z3091,Z4348⟩,⟨⟨(R u22 (R u18 Z1081 18) 22),(R Z6375 u88 88),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2312,Z7758,Z2312,Z2312⟩,(R u127 Z3260 127),(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4778 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z6595,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u63 (R u15 Z2417 15) 63),Z3320⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 Z1530 96),(R Z6951 u88 88),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2686,Z3722⟩,⟨⟨(R u79 Z556 79),Z5450,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2001,Z7156,Z2001,Z2001⟩,(R Z2911 u88 88),(R (R (R Z4082 u36 36) u76 76) u100 100)⟩,⟨⟨Z758,Z5851,Z758,Z758⟩,⟨Z2177,(R Z7550 u88 88),Z2177,Z2177⟩,(R u127 Z3151 127),(R (R Z4564 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4836,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z6669,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,(R u49 Z2514 49),Z3455⟩,⟨⟨Z377,Z5097,Z377,Z377⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6991,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2739 113),Z3794⟩,⟨⟨(R u15 Z622 15),Z5499,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z7399 u88 88) u92 92),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u26 Z2984 26),Z4144⟩,⟨⟨Z917,Z6031,Z917,Z917⟩,⟨Z2225,Z7596,Z2225,Z2225⟩,(R u110 Z3211 110),Z4648⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4896,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1382,Z6791,Z1382,Z1382⟩,(R u113 Z2537 113),Z3578⟩,⟨⟨(R u1 Z426 1),Z5187,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1814 u100 100),(R Z7085 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z2826 63),Z3873⟩,⟨⟨(R Z695 u46 46),(R (R Z5762 u36 36) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z2109,Z7481,Z2109,Z2109⟩,(R u127 Z3049 127),(R Z4224 u20 20)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z6139,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2261,Z7703,Z2261,Z2261⟩,(R u63 Z3237 63),Z4712⟩⟩,⟨⟨⟨(R u22 Z261 22),(R (R Z4936 u20 20) u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1481,Z6899,Z1481,Z1481⟩,(R u113 Z2622 113),Z3651⟩,⟨⟨Z503,(R (R (R Z5274 u20 20) u36 36) u100 100),Z503,Z503⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z7113 u92 92),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,Z2882,Z4000⟩,⟨⟨(R u15 Z730 15),(R (R Z5779 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2150,(R (R Z7511 u88 88) u92 92),Z2150,Z2150⟩,Z3099,Z4360⟩,⟨⟨(R u22 Z1086 22),Z6423,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2347,Z7782,Z2347,Z2347⟩,(R u63 Z3266 63),(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4783 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1186 22),Z6619,(R u22 Z1186 22),(R u22 Z1186 22)⟩,(R u127 (R u79 Z2443 79) 127),Z3352⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6957 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2695,Z3739⟩,⟨⟨Z579,(R (R Z5466 u36 36) u100 100),Z579,Z579⟩,⟨Z2022,Z7165,Z2022,Z2022⟩,(R u113 Z2943 113),(R Z4098 u76 76)⟩,⟨⟨(R u15 Z763 15),Z5864,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u110 Z2181 110),(R Z7556 u88 88),(R u110 Z2181 110),(R u110 Z2181 110)⟩,(R u127 Z3162 127),(R (R Z4576 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4860 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1298 26),Z6703,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u113 Z2525 113),Z3462⟩,⟨⟨Z390,Z5101,Z390,Z390⟩,⟨(R (R (R Z1737 u2 2) u38 38) u50 50),Z7029,(R (R (R Z1737 u2 2) u38 38) u50 50),(R (R (R Z1737 u2 2) u38 38) u50 50)⟩,Z2753,Z3827⟩,⟨⟨(R u79 Z647 79),Z5506,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z2060 102),(R Z7404 u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3003,Z4168⟩,⟨⟨Z948,Z6071,Z948,Z948⟩,⟨Z2238,Z7632,Z2238,Z2238⟩,(R u110 Z3215 110),Z4664⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4901,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z6822 u92 92),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R u113 Z2569 113),Z3595⟩,⟨⟨(R u65 Z441 65),(R Z5219 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1893 u38 38),(R Z7092 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z2841 127),Z3879⟩,⟨⟨Z703,(R (R Z5766 u36 36) u100 100),Z703,Z703⟩,⟨Z2115,(R Z7494 u88 88),Z2115,Z2115⟩,(R u127 Z3057 127),(R Z4244 u20 20)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z6167,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2271,Z7730,Z2271,Z2271⟩,(R u63 Z3247 63),Z4728⟩⟩,⟨⟨⟨Z284,(R Z4958 u76 76),Z284,Z284⟩,⟨(R Z1499 u95 95),(R Z6934 u92 92),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2633 113),Z3680⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5300 u20 20),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z7127,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,Z2886,Z4028⟩,⟨⟨(R u15 Z735 15),(R (R Z5783 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u110 Z2163 110),(R Z7521 u88 88),(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3109,Z4440⟩,⟨⟨(R u22 Z1090 22),(R Z6491 u92 92),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u110 (R u102 Z2382 102) 110),Z7802,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,(R u63 Z3272 63),(R Z4751 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19620 ok19620)
