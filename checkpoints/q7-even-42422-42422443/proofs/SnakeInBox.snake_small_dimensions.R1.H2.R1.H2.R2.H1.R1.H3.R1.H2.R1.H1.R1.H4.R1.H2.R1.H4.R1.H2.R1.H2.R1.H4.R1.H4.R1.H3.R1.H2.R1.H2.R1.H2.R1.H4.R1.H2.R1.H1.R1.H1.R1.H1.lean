import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s29491 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211625) (lf 90117) (lf 90117)) (node (lf 57728185999399) (lf 6715398554930970476572) (lf 57728185999399) (lf 57728185999399)) (node (lf 1761367) (lf 1117024657037197408) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 972867685371379732) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624500363) (lf 878304192388087836) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 100061195714600) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103053766813) (lf 14966620196) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732084845) (lf 7748515306650433257508) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1243008891726479364) (lf 1135014320695902262) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 140750441922720) (lf 8855364991469339918380) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638257863) (lf 111057050353724) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 118760409858116) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 837748699420753936) (lf 188431) (lf 188431)) (node (lf 15906463885) (lf 8855301948771138011194) (lf 15906463885) (lf 15906463885)) (node (lf 16980484269) (lf 8707610875103090622472) (lf 16980484269) (lf 16980484269)) (node (lf 3440961) (lf 8117477227315245695044) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 9150422815860589019164) (lf 129204361732267) (lf 129204361732267)) (node (lf 9076798002144061472918) (lf 122604941901836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 15838576660) (lf 16577880247) (lf 16577880247))) (node (node (lf 95118293082253) (lf 105557411561507) (lf 95118293082253) (lf 95118293082253)) (node (lf 855784546461073558) (lf 1080969471201902632) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942181) (lf 882796792805621798) (lf 942181) (lf 942181)) (node (lf 1153060609606975724) (lf 127554489745446) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12282159239) (lf 981891934036115520) (lf 12282159239) (lf 12282159239)) (node (lf 5839118407) (lf 819750795330633774) (lf 5839118407) (lf 5839118407)) (node (lf 7584161833) (lf 990899676335603775) (lf 7584161833) (lf 7584161833)) (node (lf 3490065) (lf 120960372670546) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627507527822) (lf 783705506442493968) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893198023) (lf 9150512907644345892928) (lf 13893198023) (lf 13893198023)) (node (lf 16040943791) (lf 972852292208754696) (lf 16040943791) (lf 16040943791)) (node (lf 3408201) (lf 9003056050843736145988) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 33538124849165) (lf 1134992876326518812) (lf 33538124849165) (lf 33538124849165)) (node (lf 51133398278219) (lf 1062972117002059788) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955257345633878072) (lf 945864778902454292) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9731956875) (lf 878301994438541356) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124557991190806554) (lf 1117012562409111592) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990819) (lf 13288333382) (lf 1990819) (lf 1990819)) (node (lf 2105591) (lf 8117450191423830261802) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 119859854393428) (lf 10537361547) (lf 10537361547)) (node (lf 5973270537) (lf 981880382318870574) (lf 5973270537) (lf 5973270537)) (node (lf 16846266603) (lf 972888576562495562) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 127550328635448) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 79171280338960) (lf 352291) (lf 352291)) (node (lf 102158438020456222141603906) (lf 9298140903429819285568) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175177961) (lf 9003001974662858768392) (lf 16175177961) (lf 16175177961)) (node (lf 3277139) (lf 8707854110164899299410) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2751602697) (lf 864770297587589136) (lf 2751602697) (lf 2751602697)) (node (lf 11142328850567594819598) (lf 963864884028997672) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810525) (lf 122608700391444) (lf 1810525) (lf 1810525)) (node (lf 8255332443) (lf 93469494558756) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731940489) (lf 963877534318641198) (lf 9731940489) (lf 9731940489)) (node (lf 68723839311901) (lf 8855256905078282829868) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 16375513183) (lf 16443580645) (lf 16443580645)) (node (lf 8658067553) (lf 14764703800) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280084) (lf 131954482479200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328513094792527882) (lf 9298023804341949300790) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314358828) (lf 1099008066416705644) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3506479) (lf 1062970465587003448) (lf 3506479) (lf 3506479))) (node (node (lf 30239724216359) (lf 85768349745180) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132995624981) (lf 1117010363385823316) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 108861046964236) (lf 16309182643) (lf 16309182643)) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 783712102706954268) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215151126) (lf 74773166194696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147507) (lf 945847186716147732) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944059559941) (lf 963877533110681628) (lf 15944059559941) (lf 15944059559941)) (node (lf 1999026) (lf 1135007169977434152) (lf 1999026) (lf 1999026)) (node (lf 778331) (lf 891802892548751396) (lf 778331) (lf 778331)) (node (lf 68727329235005) (lf 9002956954059747770404) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182981046450943836164) (lf 963877535123947578) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 614467) (lf 1116987273641623596) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 118753631862844) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 134153572876356) (lf 3285391) (lf 3285391))) (node (node (lf 1319067) (lf 1080943082922639376) (lf 1319067) (lf 1319067)) (node (lf 1941725) (lf 1080966172667183162) (lf 1941725) (lf 1941725)) (node (lf 7584211047) (lf 9127264264) (lf 7584211047) (lf 7584211047)) (node (lf 3547567) (lf 8117513256112264724548) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 7896071240443822080028) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973401685) (lf 9396019212) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 118753161838612) (lf 2039929) (lf 2039929))) (node (node (lf 10537246853) (lf 5637472291) (lf 10537246853) (lf 10537246853)) (node (lf 9076653868811560468630) (lf 113256140750888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 1062940778773078054) (lf 1892581) (lf 1892581)) (node (lf 1153060609204256988) (lf 7748515307749944885286) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14563942537) (lf 1116998268757737507) (lf 14563942537) (lf 14563942537)) (node (lf 98531217821735768159698950) (lf 9297996778346138517550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 1044942872669577284) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293461) (lf 120960775323736) (lf 3293461) (lf 3293461))) (node (node (lf 6509830173) (lf 9150404794865009737744) (lf 6509830173) (lf 6509830173)) (node (lf 1974479) (lf 105559559405632) (lf 1974479) (lf 1974479)) (node (lf 8855513644349823500462) (lf 7305793433487435923464) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162443) (lf 8117540278809540624454) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856059404) (lf 1080949679992864796) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 104576584825608357357961242) (lf 91265840758804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 990907372917112852) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892706443) (lf 981891932693938220) (lf 13892706443) (lf 13892706443)) (node (lf 855786745484361882) (lf 1117024657037197352) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315726437) (lf 14496292952) (lf 7315726437) (lf 7315726437)) (node (lf 2056439) (lf 11945836594) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 131954482479188) (lf 14698111123) (lf 14698111123)) (node (lf 7046995977) (lf 1135002771931168814) (lf 7046995977) (lf 7046995977)) (node (lf 16846250187) (lf 1062960569982378058) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 990899676335603768) (lf 3326247) (lf 3326247))) (node (node (lf 1400995) (lf 981863890047156240) (lf 1400995) (lf 1400995)) (node (lf 120410953375891) (lf 9150666030031676768320) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 6272631652368769122316) (lf 7852679251) (lf 7852679251)) (node (lf 3359063) (lf 8560280160873489334360) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138699) (lf 107212048072720) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 1116987273641295912) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718605909) (lf 122609103093780) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255135803) (lf 11006345252) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 107214061436974) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 8855274919476792344620) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 12818284600) (lf 15906676933) (lf 15906676933)) (node (lf 8658034753) (lf 13153894460) (lf 8658034753) (lf 8658034753))) (node (node (lf 990879889489084556) (lf 1135039060579942512) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15772278987) (lf 1116992771199762486) (lf 15772278987) (lf 15772278987)) (node (lf 16980484331) (lf 8117197971152999383048) (lf 16980484331) (lf 16980484331)) (node (lf 3277107) (lf 909834881834975292) (lf 3277107) (lf 3277107))) (node (node (lf 100617059360903) (lf 6420241642551826022428) (lf 100617059360903) (lf 100617059360903)) (node (lf 51133264076869) (lf 1135026961187029076) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867109) (lf 127552744914956) (lf 68727597867109) (lf 68727597867109)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378424328) (lf 9297942725255005323292) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 119311441748119) (lf 74773166489608) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896951) (lf 458772) (lf 7986896951) (lf 7986896951))) (node (node (lf 9887652997285959254020) (lf 1116999920441557020) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339772796967) (lf 1080966172666970152) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 972867685841567780) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658288700) (lf 97867675353126) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838659603) (lf 1116999922454822970) (lf 5838659603) (lf 5838659603)) (node (lf 1663171) (lf 981879283209945132) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 134153237332028) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 120959567364166) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 7084324422609508073488) (lf 1826977) (lf 1826977)) (node (lf 15906414733) (lf 1135009369001033786) (lf 15906414733) (lf 15906414733)) (node (lf 7449927759) (lf 111059801817096) (lf 7449927759) (lf 7449927759)) (node (lf 3260741) (lf 8117540277710028996676) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 9150449837458353291292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8120901719) (lf 882810539720867852) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077785) (lf 891820483057057812) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1171471) (lf 13087014952) (lf 1171471) (lf 1171471)) (node (lf 66524816023593) (lf 131948912214056) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876131) (lf 1062942977796333610) (lf 1876131) (lf 1876131)) (node (lf 1056863) (lf 11408965674) (lf 1056863) (lf 1056863))) (node (node (lf 118757994446984) (lf 113262784577614) (lf 118757994446984) (lf 118757994446984)) (node (lf 1035945575865442498) (lf 864786792409727022) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355549880550) (lf 1099000917779185732) (lf 136355549880550) (lf 136355549880550)) (node (lf 3522845) (lf 127558113624156) (lf 3522845) (lf 3522845))) (node (node (lf 1319069) (lf 864770298930003984) (lf 1319069) (lf 1319069)) (node (lf 16107815056) (lf 8043744292016778559552) (lf 16107815056) (lf 16107815056)) (node (lf 13577380161132323242088) (lf 7748524298456525225992) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293515) (lf 9003002008747719229510) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208417415) (lf 117660831105059) (lf 11208417415) (lf 11208417415)) (node (lf 95119165653132) (lf 9298239962830412316700) (lf 95119165653132) (lf 95119165653132)) (node (lf 138003407855819) (lf 1826836) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284712) (lf 990910671452045332) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7600842263877932630150) (lf 1116987276527599660) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35738222026797) (lf 7084333445201925619756) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 14967079004) (lf 7852630117) (lf 7852630117)) (node (lf 2023663) (lf 127555295051826) (lf 2023663) (lf 2023663))) (node (node (lf 8043618171440365453450) (lf 117660831187030) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1477237857080344584) (lf 9150666020136072118318) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1941613) (lf 1062964968028889170) (lf 1941613) (lf 1941613)) (node (lf 3244331) (lf 972886377069330488) (lf 3244331) (lf 3244331))) (node (node (lf 10773348923201055662114) (lf 9298275985030361579536) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1089990970752647314) (lf 113256140800078) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577896691) (lf 747674507715854348) (lf 16577896691) (lf 16577896691)) (node (lf 3490135) (lf 9003074085033454960744) (lf 3490135) (lf 3490135)))) (node (node (node (lf 5033517067) (lf 1116999919636250640) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 864786790262095912) (lf 1466419) (lf 1466419)) (node (lf 53332555767837) (lf 127556167467028) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 115459727441956) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570256915) (lf 878304194132918326) (lf 5570256915) (lf 5570256915)) (node (lf 1564855) (lf 864785692092792876) (lf 1564855) (lf 1564855)) (node (lf 15369543845) (lf 111057050353720) (lf 15369543845) (lf 15369543845)) (node (lf 17249050873) (lf 14496235580) (lf 17249050873) (lf 17249050873))) (node (node (lf 120957017759884) (lf 6420169578360718196752) (lf 120957017759884) (lf 120957017759884)) (node (lf 129207314800843) (lf 1116992771199860790) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177957) (lf 882780298318872584) (lf 16175177957) (lf 16175177957)) (node (lf 3211577) (lf 1098993765584617532) (lf 3211577) (lf 3211577))) (node (node (lf 1035927981531652258) (lf 7600833263271384809500) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933972254741) (lf 1117024657037197396) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724918087124272316500) (lf 1044912086343712780) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 7084387479601361141788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804116066455) (lf 990866691188293640) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 14093533204) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293049483) (lf 94562496643112) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424633258023) (lf 105558753935400) (lf 65424633258023) (lf 65424633258023)) (node (lf 106390194929471084095537184) (lf 1044925280483532836) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224719085) (lf 111061815083046) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1499287) (lf 107215269298240) (lf 1499287) (lf 1499287)) (node (lf 5704818693) (lf 1135001672419639340) (lf 5704818693) (lf 5704818693)) (node (lf 8121032805) (lf 945863680263340100) (lf 8121032805) (lf 8121032805)) (node (lf 3326221) (lf 118760812511306) (lf 3326221) (lf 3326221))) (node (node (lf 1826971) (lf 9150359758868735950864) (lf 1826971) (lf 1826971)) (node (lf 61028197556239) (lf 7896134310629814681664) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194343) (lf 127552476479496) (lf 16175194343) (lf 16175194343)) (node (lf 3211591) (lf 8560280149878373056580) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 981870486714220572) (lf 59926403964965) (lf 59926403964965)) (node (lf 8120967257) (lf 990868890211549196) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950943320) (lf 990899676335603732) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5301739535) (lf 136350381572136) (lf 5301739535) (lf 5301739535)) (node (lf 1531963) (lf 1080981565829988392) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 13154902084) (lf 1892515) (lf 1892515)) (node (lf 974959) (lf 111062083518506) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 1080977173353726030) (lf 3959660571) (lf 3959660571)) (node (lf 5973270597) (lf 927837186387722286) (lf 5973270597) (lf 5973270597)) (node (lf 7449960523) (lf 1044943972181205062) (lf 7449960523) (lf 7449960523)) (node (lf 3178789) (lf 134155988795496) (lf 3178789) (lf 3178789))) (node (node (lf 1581217) (lf 8855301925681393827856) (lf 1581217) (lf 1581217)) (node (lf 47834460741651) (lf 9298122889031309770816) (lf 47834460741651) (lf 47834460741651)) (node (lf 1657395039200706664) (lf 9002902895471056437256) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3457359) (lf 8560262143176444936274) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 878287698908119056) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 837764092583575592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191345281055680184474) (lf 12818284564) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410180968664) (lf 1062970465587003412) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1224996691971784716) (lf 878304193596047406) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 68723570860077) (lf 6863008545114027376684) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 15839256684) (lf 7852564517) (lf 7852564517)) (node (lf 1958079) (lf 13288128568) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 119859854442586) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829979639883) (lf 9297996782744185028662) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 1062968266563772504) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457325) (lf 990907372917112888) (lf 3457325) (lf 3457325))) (node (node (lf 11611185285) (lf 837755296490520604) (lf 11611185285) (lf 11611185285)) (node (lf 64327403610195) (lf 1135020364117311566) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 8117333081340843999244) (lf 16577880275) (lf 16577880275)) (lf 3473755))) (node (node (node (lf 13624254603) (lf 774708756574732316) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 1116988373152940072) (lf 12282388627) (lf 12282388627)) (node (lf 12839366271999406669852) (lf 134155384815636) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846250171) (lf 129753378816036) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 981891933365026870) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705601568) (lf 8855301941074556616748) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986798631) (lf 127550328922168) (lf 7986798631) (lf 7986798631)) (node (lf 17249018049) (lf 16375513148) (lf 17249018049) (lf 17249018049))) (node (node (lf 778273) (lf 702640713149677584) (lf 778273) (lf 778273)) (node (lf 1941707) (lf 864793388674187322) (lf 1941707) (lf 1941707)) (node (lf 16175177901) (lf 91268592222216) (lf 16175177901) (lf 16175177901)) (node (lf 3522875) (lf 8117459212916736180292) (lf 3522875) (lf 3522875))) (node (node (lf 31338833174565) (lf 774704904257503260) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327672045589) (lf 1080981565830070358) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114419) (lf 8707854071681992327180) (lf 16712114419) (lf 16712114419)) (lf 3260771))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 6862972507520915324956) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426781003847) (lf 1135039055815114848) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549861) (lf 1098968476816801812) (lf 16980549861) (lf 16980549861))) (node (node (lf 7453250302387237781643) (lf 878307490923020316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 963870381587218472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980353181) (lf 882810541331480612) (lf 16980353181) (lf 16980353181)) (node (lf 68727732019261) (lf 7969876235535350530084) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10182981046450943836164) (lf 878307492936286266) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1597507) (lf 963864884029325356) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 122609103093820) (lf 15638257831) (lf 15638257831)) (node (lf 3219847) (lf 120959433146436) (lf 3219847) (lf 3219847))) (node (node (lf 778263) (lf 864770297587630096) (lf 778263) (lf 778263)) (node (lf 1810629) (lf 9150449853951027707962) (lf 1810629) (lf 1810629)) (node (lf 9298240007368016167084) (lf 93467615510536) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3473729) (lf 8707773037675025088580) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431499) (lf 9297996768450533867548) (lf 102815948431499) (lf 102815948431499)) (node (lf 9076798001593970114710) (lf 860277698176778252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 16375513108) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537279629) (lf 105557613084712) (lf 10537279629) (lf 10537279629)) (node (lf 1107989974220161190) (lf 1116998268757737512) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 827459) (lf 972868785353195558) (lf 827459) (lf 827459)) (node (lf 1153060609606975708) (lf 129753513033766) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642887) (lf 107215269396544) (lf 14429642887) (lf 14429642887)) (node (lf 6912860231) (lf 7084387489496965791790) (lf 6912860231) (lf 6912860231)) (node (lf 8121032745) (lf 990899682979577924) (lf 8121032745) (lf 8121032745)) (node (lf 3522833) (lf 127557442535506) (lf 3522833) (lf 3522833))) (node (node (lf 1318945) (lf 9150368766067990708240) (lf 1318945) (lf 1318945)) (node (lf 16040714439) (lf 9298086860234290741312) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 1044909887320424456) (lf 16040911055) (lf 16040911055)) (node (lf 3424585) (lf 9003074065242245660740) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723173) (lf 963856088607408156) (lf 59927477723173) (lf 59927477723173)) (node (lf 67626072694859) (lf 1099000914021089292) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554793) (lf 1098987168514752532) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745239183) (lf 878304193461829676) (lf 11745239183) (lf 11745239183)) (node (lf 102816351084699) (lf 131948912312360) (lf 102816351084699) (lf 102816351084699)) (node (lf 1597603) (lf 13557555274) (lf 1597603) (lf 1597603)) (node (lf 2105583) (lf 8117459198623085019178) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 6443139107) (lf 12550643867) (lf 12550643867)) (node (lf 7047012361) (lf 95663954755630) (lf 7047012361) (lf 7047012361)) (node (lf 15906726059) (lf 990902981514461258) (lf 15906726059) (lf 15906726059)) (node (lf 3326245) (lf 891820483057057848) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 1080943082922999824) (lf 417827) (lf 417827)) (node (lf 102157552558725185994768402) (lf 1080969471202164800) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952557) (lf 8707908112678497615880) (lf 17248952557) (lf 17248952557)) (node (lf 3293523) (lf 9003002015344788996178) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9731907719) (lf 864770297789153296) (lf 9731907719) (lf 9731907719)) (node (lf 96218744414351) (lf 981879282806915112) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555817045) (lf 108858027065364) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255332411) (lf 8117333094534983532580) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805715085) (lf 981891932828155950) (lf 10805715085) (lf 10805715085)) (node (lf 68723570745373) (lf 9150404810258172526636) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241477) (lf 16376389748) (lf 15638241477) (lf 15638241477)) (node (lf 8658067521) (lf 15570108472) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280076) (lf 136352529055840) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328519691862294538) (lf 9150512902146787754038) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091627) (lf 6124949611188743929864) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522863) (lf 1098999263142838328) (lf 3522863) (lf 3522863))) (node (node (lf 56628540137479) (lf 1080949679992406044) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327135158341) (lf 119853210615892) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 111060070252556) (lf 2007157) (lf 2007157)) (lf 3342685)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 783712103512260636) (lf 57728185999369) (lf 57728185999369)) (node (lf 103367511432038939215052822) (lf 738665112055087112) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147495) (lf 1098969576328445972) (lf 8121147495) (lf 8121147495))) (node (node (lf 24740957921293) (lf 981891931620196380) (lf 24740957921293) (lf 24740957921293)) (node (lf 16376021156) (lf 864793387331960872) (lf 16376021156) (lf 16376021156)) (node (lf 778327) (lf 909832139095752740) (lf 778327) (lf 778327)) (node (lf 68726792364093) (lf 8560262117887677497380) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1243039678521843716) (lf 981891933633462330) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 680003) (lf 1135001672419541036) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 120952655151164) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 111063962566726) (lf 3293443) (lf 3293443))) (node (node (lf 1319063) (lf 1116971880478474256) (lf 1319063) (lf 1319063)) (node (lf 1810573) (lf 1116994970223018042) (lf 1810573) (lf 1810573)) (node (lf 7584211023) (lf 9127297032) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 8560235113882099269700) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695816810658) (lf 8043645193033766928412) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 66526426882133) (lf 14966423564) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440393785) (lf 127550328602644) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11610988677) (lf 5637693480) (lf 11610988677) (lf 11610988677)) (node (lf 35737953558569) (lf 1117005965339246632) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925349) (lf 12819185706) (lf 1925349) (lf 1925349)) (node (lf 1056891) (lf 9002893904764476096550) (lf 1056891) (lf 1056891))) (node (node (lf 10738647176) (lf 1116998268757762112) (lf 10738647176) (lf 10738647176)) (node (lf 127008023109831) (lf 864786791604420654) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465828) (lf 1062957277017636932) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326229) (lf 127557845188696) (lf 3326229) (lf 3326229))) (node (node (lf 4362346513) (lf 7084387473004291375120) (lf 4362346513) (lf 4362346513)) (node (lf 1695889) (lf 1080969471202066496) (lf 1695889) (lf 1695889)) (node (lf 1974385) (lf 7969876220142187741192) (lf 1974385) (lf 1974385)) (node (lf 3195211) (lf 8560262136579375169606) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355786375) (lf 107215269134371) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 1116978477548699676) (lf 95119232770189) (lf 95119232770189)) (node (lf 104576584825608357357895706) (lf 122606686879764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283609) (lf 1044950569250865172) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11745222791) (lf 94568939520044) (lf 11745222791) (lf 11745222791)) (node (lf 1126004372998078634) (lf 1135039055815114792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852597349) (lf 14967046232) (lf 7852597349) (lf 7852597349)) (node (lf 2056431) (lf 107764085456946) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 136352529055828) (lf 12550627467) (lf 12550627467)) (node (lf 7047159817) (lf 1080959575597514798) (lf 7047159817) (lf 7047159817)) (node (lf 16846250155) (lf 1062972121162809418) (lf 16846250155) (lf 16846250155)) (node (lf 3424553) (lf 1044942872669356088) (lf 3424553) (lf 3424553))) (node (node (lf 1466531) (lf 1080943082923098128) (lf 1466531) (lf 1466531)) (node (lf 1089990970954113218) (lf 9298239982621621616704) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679219) (lf 90169349013516) (lf 7852679219) (lf 7852679219)) (node (lf 3408215) (lf 9003002018643323879512) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1006739467) (lf 963877532305375248) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 1135001672419213352) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398294557) (lf 122609640030228) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599027) (lf 107763145932836) (lf 16980599027) (lf 16980599027))) (node (node (lf 1543675923) (lf 1080971124630487086) (lf 1543675923) (lf 1543675923)) (node (lf 516143) (lf 9150422824656682041388) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 107764957872184) (lf 15906676901) (lf 15906676901)) (node (lf 8657969249) (lf 13288128572) (lf 8657969249) (lf 8657969249))) (node (node (lf 120957017759898) (lf 1135043458626453624) (lf 120957017759898) (lf 120957017759898)) (node (lf 13893197963) (lf 1135007169977679926) (lf 13893197963) (lf 13893197963)) (node (lf 139104127639725) (lf 8559919828922833928200) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309875) (lf 990899676335603772) (lf 3309875) (lf 3309875))) (node (node (lf 127005875364007) (lf 6715389547731715719196) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327672078421) (lf 131948912312404) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867093) (lf 129751768203276) (lf 68727597867093) (lf 68727597867093)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 7084369465202851627036) (lf 1400875) (lf 1400875)) (node (lf 135804250415303) (lf 882780300131205128) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 491540) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887652997286160605188) (lf 1135014318951071772) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 31339772698647) (lf 1116994970222805032) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827023) (lf 990896932388569124) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672121417788) (lf 11140530214) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 1135014320964337722) (lf 5838921751) (lf 5838921751)) (node (lf 1728707) (lf 8855419034664868462636) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 891820484734795844) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178765) (lf 127556637229126) (lf 3178765) (lf 3178765))) (node (node (lf 1269911) (lf 774698306382430224) (lf 1269911) (lf 1269911)) (node (lf 1062970471896088716) (lf 9298239979323086733370) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449927727) (lf 115457848393736) (lf 7449927727) (lf 7449927727)) (node (lf 3293509) (lf 8560262135479863541828) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 9298023790048298139676) (lf 1417261) (lf 1417261)) (node (lf 6510288981) (lf 882782499154460684) (lf 6510288981) (lf 6510288981)) (node (lf 66528306077753) (lf 909834881834975252) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973579) (lf 131948911853603) (lf 1140973579) (lf 1140973579)) (node (lf 1405158271937331240) (lf 136347495596072) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1925351) (lf 12819251250) (lf 1925351) (lf 1925351)) (node (lf 1007735) (lf 11408998442) (lf 1007735) (lf 1007735))) (node (node (lf 14496825480) (lf 963883583041880142) (lf 14496825480) (lf 14496825480)) (node (lf 963883583311200390) (lf 8855301942174068244526) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549880548) (lf 909835982755938374) (lf 136355549880548) (lf 136355549880548)) (node (lf 3359007) (lf 129757136912476) (lf 3359007) (lf 3359007))) (node (node (lf 10805813393) (lf 7896071233846752313360) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 963875879816708160) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 7969885227341442498568) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342667) (lf 8707908146763358076998) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355901063) (lf 119859854393379) (lf 13355901063) (lf 13355901063)) (node (lf 129753983303844) (lf 9298275991627431346204) (lf 129753983303844) (lf 129753983303844)) (node (lf 120410684874907) (lf 122607492284436) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284696) (lf 1062968266563715092) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1187857) (lf 1116999921515298860) (lf 1187857) (lf 1187857)) (node (lf 35738222026781) (lf 783720898799976492) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 15570108479) (lf 7315693637) (lf 7315693637)) (node (lf 2023647) (lf 129754318340146) (lf 2023647) (lf 2023647))) (node (node (lf 1286173) (lf 1080981571400237142) (lf 1286173) (lf 1286173)) (node (lf 1477237858288320520) (lf 9298239972726016966702) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 68727060930667) (lf 1098993770618060882) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309867) (lf 1044943972181000248) (lf 3309867) (lf 3309867))) (node (node (lf 88255274378863047984037892) (lf 774704900767809564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8929206034056095482002) (lf 1135020364117213262) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 8560036924712169029644) (lf 16846332147) (lf 16846332147)) (lf 3359067))) (node (node (node (lf 9597722763) (lf 1135014318145765392) (lf 9597722763) (lf 9597722763)) (node (lf 11289668611578869858322) (lf 95663149137960) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 68725987057693) (lf 127550328922132) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 118758262374436) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 878307492667850806) (lf 12013723795) (lf 12013723795)) (node (lf 1564847) (lf 7896071249239915102252) (lf 1564847) (lf 1564847)) (node (lf 9003074085041038983332) (lf 115455096930360) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050865) (lf 14764703804) (lf 17249050865) (lf 17249050865))) (node (node (lf 270363) (lf 6862891436130552741904) (lf 270363) (lf 270363)) (node (lf 8634058124478159274122) (lf 9150666024534118629430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057823917) (lf 90169080578056) (lf 132507057823917) (lf 132507057823917)) (node (lf 3277113) (lf 1044956066809086012) (lf 3277113) (lf 3277113))) (node (node (lf 1035923583015338118) (lf 774704903452196892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327403610133) (lf 1135039055815114836) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936101522781798484) (lf 7748515293456293724172) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3539297)))) (node (node (node (node (lf 1597579) (lf 3178869) (lf 1597579) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 837755298235498524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9076798002144061571270) (lf 1044909887320743944) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 14496235540) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537246859) (lf 107213926793256) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407757334) (lf 963875879145439272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 1062954526426628132) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719069) (lf 115459861659686) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1761431) (lf 963877535526600768) (lf 1761431) (lf 1761431)) (node (lf 11953940565910645915652) (lf 9150666019036560490540) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258153) (lf 1004418178778546244) (lf 7047258153) (lf 7047258153)) (node (lf 3375377) (lf 120959835799626) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 6715398548333900709904) (lf 1237135) (lf 1237135)) (node (lf 12322848423038629232654) (lf 8043708263219759530048) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194319) (lf 129751499767816) (lf 16175194319) (lf 16175194319)) (node (lf 3227975) (lf 8707854102468317904964) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898317) (lf 85768350105628) (lf 33538124898317) (lf 33538124898317)) (node (lf 16711885015) (lf 1044940126306500620) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950812216) (lf 1044942872669356052) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301723147) (lf 136347495456808) (lf 5301723147) (lf 5301723147)) (node (lf 33539064487979) (lf 1117010363385823272) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 13154115652) (lf 1990891) (lf 1990891)) (node (lf 909407) (lf 120957688315946) (lf 909407) (lf 909407))) (node (node (lf 6107144219) (lf 1117005970372755534) (lf 6107144219) (lf 6107144219)) (node (lf 7047012421) (lf 9150512897748741242926) (lf 7047012421) (lf 7047012421)) (node (lf 8255266891) (lf 1062958370959122502) (lf 8255266891) (lf 8255266891)) (node (lf 3195173) (lf 134156257230956) (lf 3195173) (lf 3195173))) (node (node (lf 12953329809) (lf 9150449830861283524624) (lf 12953329809) (lf 12953329809)) (node (lf 63228026200147) (lf 981890278326222912) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507192107241) (lf 8117513223126915891208) (lf 132507192107241) (lf 132507192107241)) (node (lf 3490127) (lf 8707836095766389784658) (lf 3490127) (lf 3490127)))) (node (node (node (lf 22541129293831) (lf 878297594512916496) (lf 22541129293831) (lf 22541129293831)) (node (lf 129753983254668) (lf 864785690750451752) (lf 129753983254668) (lf 129753983254668)) (node (lf 9224371956933029675162) (lf 6375833620) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 1098999263142838292) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971784712) (lf 878307492130979886) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 68723570860061) (lf 7084369473998944649260) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 15838576735) (lf 6778560549) (lf 6778560549)) (node (lf 9445859000902036996286) (lf 13556596792) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569877) (lf 1080983770423492698) (lf 51131384569877) (lf 51131384569877)) (node (lf 50033081278475) (lf 864791189650931766) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429734148749317144620) (lf 1044956072647655516) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359023) (lf 1044950569250865208) (lf 3359023) (lf 3359023))) (node (node (lf 15369347237) (lf 864776894657396764) (lf 15369347237) (lf 15369347237)) (node (lf 48933972369429) (lf 9298276019115222040654) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880243) (lf 9395699724) (lf 16577880243) (lf 16577880243)) (lf 3490139))) (node (node (node (lf 11476787339) (lf 774704902311346204) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 1135002771930857512) (lf 16308953267) (lf 16308953267)) (node (lf 12839492374438441861148) (lf 860280998322323492) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846119099) (lf 134151425392676) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 107214598307894) (lf 14161436819) (lf 14161436819)) (node (lf 11806492703664705568800) (lf 9150449846254446313516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 129749620613176) (lf 6912794663) (lf 6912794663)) (node (lf 17248952513) (lf 108864805060676) (lf 17248952513) (lf 17248952513))) (node (node (lf 221207) (lf 9297861653864642740240) (lf 221207) (lf 221207)) (node (lf 1663117) (lf 7896071256936496496698) (lf 1663117) (lf 1663117)) (node (lf 16980484325) (lf 747672308692598792) (lf 16980484325) (lf 16980484325)) (node (lf 3350935) (lf 8560181070686570725444) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 8855211860285916020764) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135043605) (lf 1117010363385905238) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 11006148628) (lf 16980549875) (lf 16980549875)) (lf 3309923))))) (node (node (node (node (node (lf 155659) (lf 3244397) (lf 155659) (lf 155659)) (node (lf 31338833158153) (lf 7084333436405832597532) (lf 31338833158153) (lf 31338833158153)) (node (lf 103367511432038939215151174) (lf 1135043453861691488) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135043461982863588) (lf 11140382740) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1155085) (lf 927848736091652124) (lf 1155085) (lf 1155085)) (node (lf 16443138213) (lf 100062001020968) (lf 16443138213) (lf 16443138213)) (node (lf 138553297944732) (lf 882795693293994020) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727329366109) (lf 9002893903664964468772) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1243039678521843730) (lf 927848738104918074) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 565315) (lf 94564443127852) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 115461539381308) (lf 16040911047) (lf 16040911047)) (node (lf 3227907) (lf 127556503011396) (lf 3227907) (lf 3227907))) (node (node (lf 778255) (lf 79170474672144) (lf 778255) (lf 778255)) (node (lf 1941701) (lf 9298023806540972556346) (lf 1941701) (lf 1941701)) (node (lf 1957999) (lf 8117333079141820743688) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 9002920942854914785348) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 7600923335263932383260) (lf 129205167038635) (lf 129205167038635)) (node (lf 1777753) (lf 765688908842614796) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 107756703383572) (lf 16577781943) (lf 16577781943))) (node (node (lf 11611021453) (lf 107215269134376) (lf 11611021453) (lf 11611021453)) (node (lf 1107989974220161174) (lf 1135012667535654952) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942187) (lf 990883183862710310) (lf 942187) (lf 942187)) (node (lf 1153060609606910172) (lf 134151559610406) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429905047) (lf 1080969471201902627) (lf 14429905047) (lf 14429905047)) (node (lf 5302181895) (lf 837765193840148526) (lf 5302181895) (lf 5302181895)) (node (lf 108807751488355205487820840) (lf 990899676537126980) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178773) (lf 129756465823826) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 9297942718657935556624) (lf 2214830097) (lf 2214830097)) (node (lf 13893165199) (lf 963875879145603136) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 990866690986704904) (lf 16040911023) (lf 16040911023)) (node (lf 3457353) (lf 7969939304621831503942) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 981870487116922908) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608357357961290) (lf 105014366601236) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775554777) (lf 1098989367538040852) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892722831) (lf 878307491996762156) (lf 13892722831) (lf 13892722831)) (node (lf 138001260109995) (lf 136347495694376) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 13556768842) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105567) (lf 8707854088174666743850) (lf 2105567) (lf 2105567))) (node (node (lf 14698127515) (lf 6443139139) (lf 14698127515) (lf 14698127515)) (node (lf 7047159877) (lf 1080959575597416494) (lf 7047159877) (lf 7047159877)) (node (lf 16040943819) (lf 990902975072010314) (lf 16040943819) (lf 16040943819)) (node (lf 3162407) (lf 945863679390810168) (lf 3162407) (lf 3162407))) (node (node (lf 1351843) (lf 1116971880478834704) (lf 1351843) (lf 1351843)) (node (lf 102158438002440724053245970) (lf 1116998268757999680) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952553) (lf 9395404812) (lf 17248952553) (lf 17248952553)) (node (lf 3391829) (lf 8707908153360427843666) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9731907717) (lf 878307490117713936) (lf 9731907717) (lf 9731907717)) (node (lf 131403384971431) (lf 94564442800168) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057755) (lf 122608834625556) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255266907) (lf 97867541135396) (lf 8255266907) (lf 8255266907))) (node (node (lf 10805715081) (lf 95663954444323) (lf 10805715081) (lf 10805715081)) (node (lf 532543) (lf 7084387488397454164012) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 882803389875388466) (lf 15638241445) (lf 15638241445)) (node (lf 8658034801) (lf 15838576696) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572230797) (lf 138551552344160) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233317385788735498) (lf 100062001266742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 76974940848136) (lf 16175177963) (lf 16175177963)) (node (lf 3162419) (lf 1062977062656868408) (lf 3162419) (lf 3162419))) (node (node (lf 88859811120682653817520134) (lf 1116978477548240924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734814781461) (lf 1080983764853276756) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867123) (lf 115458116829196) (lf 68727597867123) (lf 68727597867123)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 10920940888539839889416) (lf 8855220867485170778140) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 119311441748167) (lf 12818907144) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 11408850964) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652990688889487364) (lf 107212853477404) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1999012) (lf 102260219002920) (lf 1999012) (lf 1999012)) (node (lf 778319) (lf 909817291058266148) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419804) (lf 8560280132286187012132) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237015) (lf 107214866743354) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 8855401020266358947884) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 127556167467068) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 115462009143366) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 1134986279256391696) (lf 1319055) (lf 1319055)) (node (lf 1941645) (lf 1135009369000935482) (lf 1941645) (lf 1941645)) (node (lf 7584210991) (lf 107761266884616) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 8707809066472044118084) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 864776896805077020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510288983) (lf 76972189777932) (lf 6510288983) (lf 6510288983)) (node (lf 66528440295481) (lf 134148203675668) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11611119757) (lf 13086916648) (lf 11611119757) (lf 11611119757)) (node (lf 66524816023607) (lf 117653516222504) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 11409285162) (lf 1990885) (lf 1990885)) (node (lf 1056887) (lf 9002956955159259398182) (lf 1056887) (lf 1056887))) (node (node (lf 14496825494) (lf 1116999922857476160) (lf 14496825494) (lf 14496825494)) (node (lf 118211393151111) (lf 7896071250339426730030) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957033582820) (lf 1062957271447494724) (lf 131957033582820) (lf 131957033582820)) (node (lf 3391773) (lf 129756868477016) (lf 3391773) (lf 3391773))) (node (node (lf 6509830161) (lf 9297996761853464100880) (lf 6509830161) (lf 6509830161)) (node (lf 16174932113) (lf 1116998268757901376) (lf 16174932113) (lf 16174932113)) (node (lf 62129856946281) (lf 8117450172732132589576) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244363) (lf 9002983994349209714758) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208351879) (lf 113262784528419) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 1134992876326617116) (lf 130303739125925) (lf 130303739125925)) (node (lf 138003542139091) (lf 1564692) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238745) (lf 1062964968028782612) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 13892706439) (lf 107213927219244) (lf 13892706439) (lf 13892706439)) (node (lf 1126004372998078618) (lf 1135043453861691432) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258181) (lf 14765514844) (lf 7047258181) (lf 7047258181)) (node (lf 2056415) (lf 118759201898546) (lf 2056415) (lf 2056415))) (node (node (lf 14698111115) (lf 138551552344148) (lf 14698111115) (lf 14698111115)) (node (lf 1477237858288320580) (lf 1116988373153349678) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 15772246187) (lf 990907373118521426) (lf 15772246187) (lf 15772246187)) (node (lf 3522857) (lf 1098986069003108408) (lf 3522857) (lf 3522857))) (node (node (lf 1351717) (lf 1134986279256850448) (lf 1351717) (lf 1351717)) (node (lf 981902380672499858) (lf 9298276011418640646208) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896947) (lf 738667308729532428) (lf 7986896947) (lf 7986896947)) (node (lf 3424599) (lf 9003056061838852423768) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2885787659) (lf 981891930814890000) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664227982) (lf 819750793317302312) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605853) (lf 118753631862804) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 108862657576996) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 1116999921649516590) (lf 3422724115) (lf 3422724115)) (node (lf 1581247) (lf 9297996777246626889772) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 107758515421240) (lf 16443547845) (lf 16443547845)) (node (lf 8657969217) (lf 13556596796) (lf 8657969217) (lf 8657969217))) (node (node (lf 990879889489084556) (lf 702640709391581200) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15772377291) (lf 9150548930943806783542) (lf 15772377291) (lf 15772377291)) (node (lf 15906726061) (lf 738665108095533064) (lf 15906726061) (lf 15906726061)) (node (lf 3359031) (lf 1098986069003108412) (lf 3359031) (lf 3359031))) (node (node (lf 127005875298439) (lf 6862963500321660567580) (lf 127005875298439) (lf 127005875298439)) (node (lf 51133264076821) (lf 136347495694420) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306045013) (lf 1044912086343680012) (lf 66528306045013) (lf 66528306045013)) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 819740899725983772) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311441649815) (lf 909801897895477256) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 13153894420) (lf 7986667575) (lf 7986667575))) (node (node (lf 95117487743115) (lf 94560953106467) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424767508519) (lf 1135009369000722472) (lf 65424767508519) (lf 65424767508519)) (node (lf 12987084341976450695256) (lf 990882084351082532) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139105067245805) (lf 11140562982) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237139) (lf 927848738507571264) (lf 1237139) (lf 1237139)) (node (lf 1613893) (lf 1080958476085887020) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 909834883244310596) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244301) (lf 129755660517446) (lf 3244301) (lf 3244301))) (node (node (lf 1269903) (lf 774698307187736592) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 9298276008120105762874) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 118756383326216) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 8707836088069808390212) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 33538124898341) (lf 927827291588378652) (lf 33538124898341) (lf 33538124898341)) (node (lf 66526963769429) (lf 909804096918732812) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528305946681) (lf 945863679390810132) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1140973575) (lf 131948912074792) (lf 1140973575) (lf 1140973575)) (node (lf 1405189058262908968) (lf 138546787287080) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1990887) (lf 1564728) (lf 1990887) (lf 1990887)) (node (lf 1007727) (lf 107763548586026) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 981897981551394894) (lf 1269787) (lf 1269787)) (node (lf 1035941177349128326) (lf 9150449847353957941294) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742795) (lf 1004418178912763974) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 134155183489116) (lf 3490079) (lf 3490079))) (node (node (lf 12953329821) (lf 8043645186436697161744) (lf 12953329821) (lf 12953329821)) (node (lf 50033618231379) (lf 8855401031261475225664) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200723052) (lf 8117459179931387346952) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3359055) (lf 8560280153176907939914) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 136352529055779) (lf 13356032135) (lf 13356032135)) (node (lf 1062944631225090188) (lf 783720896249823272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 138003407790235) (lf 6375800852) (lf 138003407790235) (lf 138003407790235)) (node (lf 1121531563521933528) (lf 1098997064119549972) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10035172900632860393480) (lf 1135014320024813612) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723839311931) (lf 783720899605282860) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 15570821224) (lf 7315693605) (lf 7315693605)) (node (lf 2023615) (lf 491576) (lf 2023615) (lf 2023615))) (node (node (lf 15944730714125) (lf 1117010368419266646) (lf 15944730714125) (lf 15944730714125)) (node (lf 1477237858288304136) (lf 9298276001523035996206) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 68727060930661) (lf 990910671653404760) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326251) (lf 1062960569982206008) (lf 3326251) (lf 3326251))) (node (node (lf 10773348921001831055364) (lf 783712100156768284) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51133264076883) (lf 963883576398102606) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662547) (lf 93467883945996) (lf 16443662547) (lf 16443662547)) (lf 3391835))) (node (node (node (lf 10403029131) (lf 107212853018652) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158002606098) (lf 981880382318559272) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718556701) (lf 129749620613140) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846315707) (lf 120957285662756) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 927848737836482614) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 8043645201829859950636) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 118753631862840) (lf 7047274567) (lf 7047274567)) (node (lf 17249050817) (lf 15570108476) (lf 17249050817) (lf 17249050817))) (node (node (lf 270359) (lf 7084252365015470014480) (lf 270359) (lf 270359)) (node (lf 1663173) (lf 9298276005921082507318) (lf 1663173) (lf 1663173)) (node (lf 16980517101) (lf 7231862342004387381256) (lf 16980517101) (lf 16980517101)) (node (lf 3359035) (lf 7748524331441874059332) (lf 3359035) (lf 3359035))) (node (node (lf 1035927981061849222) (lf 7895981168451274506268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327672045637) (lf 1135043453861691476) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250566740) (lf 8117540246923703418892) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3162467)))) (node (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 837755299040804892) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191327264458147414166) (lf 1062924286098661384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 14764703764) (lf 16712130743) (lf 16712130743))) (node (node (lf 11610988683) (lf 100066497314856) (lf 11610988683) (lf 11610988683)) (node (lf 100617327796375) (lf 981890277923356712) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450662432) (lf 1062939679261450276) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139104664527069) (lf 118758396592166) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282159251) (lf 981890277923356707) (lf 12282159251) (lf 12282159251)) (node (lf 125357547602052) (lf 9298239971626505338924) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121098345) (lf 972885284470063172) (lf 8121098345) (lf 8121098345)) (node (lf 3408145) (lf 127556905664586) (lf 3408145) (lf 3408145))) (node (node (lf 1564823) (lf 7084333429808762830864) (lf 1564823) (lf 1564823)) (node (lf 12322920488879339945998) (lf 927847082797678656) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194287) (lf 134149546344456) (lf 16175194287) (lf 16175194287)) (node (lf 3260743) (lf 9003002007648207601732) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723179) (lf 1080949679992766492) (lf 59927477723179) (lf 59927477723179)) (node (lf 16644776150) (lf 1044912086343999500) (lf 16644776150) (lf 16644776150)) (node (lf 113643491687329514818043960) (lf 1062957271447273492) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5301723143) (lf 136352529055784) (lf 5301723143) (lf 5301723143)) (node (lf 94905178124558541550665754) (lf 119853210615848) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 14966882372) (lf 1925315) (lf 1925315)) (node (lf 115457138689183988937637950) (lf 127554758180906) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107389979) (lf 1135020368882270286) (lf 6107389979) (lf 6107389979)) (node (lf 4765294601) (lf 9298086850338686091310) (lf 4765294601) (lf 4765294601)) (node (lf 7181262891) (lf 1099000917913403462) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 9003001997752602951730) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 9298023783451228373008) (lf 303139) (lf 303139)) (node (lf 50033483997203) (lf 8855419045659984740416) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194349) (lf 8560262102494514708488) (lf 16175194349) (lf 16175194349)) (node (lf 3162451) (lf 9002984000946279481426) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1140924423) (lf 878301992559493136) (lf 1140924423) (lf 1140924423)) (node (lf 1433647) (lf 927836086473162792) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029609626) (lf 107764957872148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 1099005860212703252) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224996691971768328) (lf 927848737299611694) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35738221912093) (lf 819749695819005996) (lf 35738221912093) (lf 35738221912093)) (node (lf 107598678076773038304034852) (lf 15839518828) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 8658067577) (lf 14093533240) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569869) (lf 1117012567442522202) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328519692063694914) (lf 864791190456238134) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314407980) (lf 1062970465587028060) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3408175) (lf 1098993765584617528) (lf 3408175) (lf 3408175))) (node (node (lf 1026915284114751620) (lf 85767544438812) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132995625029) (lf 117654187327572) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 9395732492) (lf 16846315731) (lf 16846315731)) (lf 3178845))) (node (node (node (lf 11476885643) (lf 878297595318222876) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 837769590141796392) (lf 12550824083) (lf 12550824083)) (node (lf 16980353243) (lf 12819136548) (lf 16980353243) (lf 16980353243)) (node (lf 9298289549712696230074) (lf 972867685371543588) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 945853788618670227) (lf 1080971125167358006) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953567392) (lf 9298023798844391161900) (lf 12953567392) (lf 12953567392)) (node (lf 16040927463) (lf 107764957872188) (lf 16040927463) (lf 16040927463)) (node (lf 1157563659344281792) (lf 111063828348996) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 221199) (lf 774698303698042896) (lf 221199) (lf 221199)) (node (lf 13624713357) (lf 8043645209526441345082) (lf 13624713357) (lf 13624713357)) (node (lf 139104127590573) (lf 747672308961034248) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375425) (lf 8707755023276515573828) (lf 3375425) (lf 3375425))) (node (node (lf 57727112241189) (lf 9150359765465805717532) (lf 57727112241189) (lf 57727112241189)) (node (lf 102762974726248130400632852) (lf 1080983764853325914) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028069) (lf 882795691481792532) (lf 139104933028069) (lf 139104933028069)) (lf 3342691))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 7600842270470639566876) (lf 57728185999397) (lf 57728185999397)) (node (lf 103366625961301253300994070) (lf 9298276037806919712880) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 882796790993436692) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559947) (lf 107212853379100) (lf 15944059559947) (lf 15944059559947)) (node (lf 1458340) (lf 1080963973643681832) (lf 1458340) (lf 1458340)) (node (lf 794719) (lf 891817740586237988) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 7969939285930133831716) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1243039678052057092) (lf 107214866645050) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 581699) (lf 1080958476085788716) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 115455096930364) (lf 16040911015) (lf 16040911015)) (node (lf 3260675) (lf 129755526299716) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614215221262) (lf 79171279978512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613965) (lf 102261024522298) (lf 1613965) (lf 1613965)) (node (lf 7584211051) (lf 97865662087176) (lf 7584211051) (lf 7584211051)) (node (lf 3522881) (lf 7969939303522319876164) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 129205167055019) (lf 864776895999770652) (lf 129205167055019) (lf 129205167055019)) (node (lf 53332287348821) (lf 12818939916) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 115454224302100) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293049477) (lf 113262784528424) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107989974220062870) (lf 113255335444520) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 106994141370981130044981282) (lf 1044926379995160614) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703836) (lf 1044926379994873894) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14563860617) (lf 1080971125838446656) (lf 14563860617) (lf 14563860617)) (node (lf 6912925767) (lf 8855274920576303972398) (lf 6912925767) (lf 6912925767)) (node (lf 136905372803303) (lf 1044942878508122180) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277077) (lf 134154512400466) (lf 3277077) (lf 3277077))) (node (node (lf 4362346525) (lf 7084369458605781860368) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092016033906830) (lf 981890277923520576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 1044909887320457224) (lf 16040714415) (lf 16040714415)) (node (lf 3539273) (lf 9002956972751445442630) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 9298140883638609985564) (lf 59927477723149) (lf 59927477723149)) (node (lf 104575551798932480008470554) (lf 90166329114644) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775456473) (lf 972892974139195412) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11745222795) (lf 107213927120940) (lf 11745222795) (lf 11745222795)) (node (lf 138001260109979) (lf 138546787385384) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 14094426194) (lf 1876069) (lf 1876069)) (node (lf 2105535) (lf 9003001993354556440618) (lf 2105535) (lf 2105535))) (node (node (lf 12550627475) (lf 13087014996) (lf 12550627475) (lf 12550627475)) (node (lf 5973254153) (lf 1116988373153251374) (lf 5973254153) (lf 5973254153)) (node (lf 16040943787) (lf 1044946171204460618) (lf 16040943787) (lf 16040943787)) (node (lf 3227943) (lf 972885277557686328) (lf 3227943) (lf 3227943))) (node (node (lf 1368227) (lf 1134986279256752144) (lf 1368227) (lf 1368227)) (node (lf 102158438020455122562727954) (lf 1135012667535917120) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837160) (lf 882782497342128140) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3424597) (lf 9003056058540317540434) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79174032212100) (lf 927848735286345744) (lf 79174032212100) (lf 79174032212100)) (node (lf 855780147877691534) (lf 1080958476085461032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555816989) (lf 111057050353684) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255266875) (lf 11006312484) (lf 8255266875) (lf 8255266875))) (node (node (lf 720655664502898824) (lf 95663954616366) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516155) (lf 837764094328520748) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 1044932977064927282) (lf 16443613413) (lf 16443613413)) (node (lf 8658034785) (lf 16375513144) (lf 8658034785) (lf 8658034785))) (node (node (lf 87971467575436) (lf 1117024662070427760) (lf 87971467575436) (lf 87971467575436)) (node (lf 14698537163) (lf 1080963973643927606) (lf 14698537163) (lf 14698537163)) (node (lf 132507057873069) (lf 630578718380752904) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227955) (lf 891820483057057852) (lf 3227955) (lf 3227955))) (node (node (lf 88859811120685952352403462) (lf 1134992876326158364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 64327135158293) (lf 1117012562409111636) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 120955675049996) (lf 68727329415253) (lf 68727329415253)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378440712) (lf 9150368772665060474908) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 135804250415315) (lf 9127583752) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 11945787412) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887652997286160605194) (lf 1080971123422527516) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1499191) (lf 102261024309288) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 945860936114782244) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419772) (lf 8707854084876131860516) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691175955) (lf 1080971125435793466) (lf 3691175955) (lf 3691175955)) (node (lf 1630403) (lf 9150548925446248644652) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 129749620613180) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326211) (lf 118760544075846) (lf 3326211) (lf 3326211))) (node (node (lf 1564833) (lf 6715389541134645952528) (lf 1564833) (lf 1564833)) (node (lf 14832672909) (lf 963872581281824826) (lf 14832672909) (lf 14832672909)) (node (lf 7449960527) (lf 108860778528776) (lf 7449960527) (lf 7449960527)) (node (lf 3227973) (lf 9002956971651933814852) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 8855301932278463594524) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 66526963769431) (lf 122604942229516) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621122617) (lf 134148203708436) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 6346382602072256233604) (lf 117660831105064) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 66524279136297) (lf 6443139112) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876163) (lf 882810541734133802) (lf 1876163) (lf 1876163)) (node (lf 1056879) (lf 8707908129171172032550) (lf 1056879) (lf 1056879))) (node (node (lf 14496743560) (lf 1135014321366990912) (lf 14496743560) (lf 14496743560)) (node (lf 127007486173319) (lf 8043645202929371578414) (lf 127007486173319) (lf 127007486173319)) (node (lf 136355080093924) (lf 1098986074036666436) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490077) (lf 134154915053656) (lf 3490077) (lf 3490077))) (node (node (lf 6510092321) (lf 7600923328666862616592) (lf 6510092321) (lf 6510092321)) (node (lf 1974417) (lf 1135012667535818816) (lf 1974417) (lf 1974417)) (node (lf 13577380161132323242088) (lf 8560172030501967134728) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260747) (lf 8560280150977884684358) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355835527) (lf 13086916643) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 9150666010240467468316) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510733439131) (lf 778260) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956185305) (lf 1098993765584617492) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 13892968591) (lf 1080971124496269356) (lf 13892968591) (lf 13892968591)) (node (lf 1126004372998013082) (lf 6862972516317008347180) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258149) (lf 14764728412) (lf 7047258149) (lf 7047258149)) (node (lf 2056383) (lf 120958225186866) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 981902379597906006) (lf 14698373275) (lf 14698373275)) (node (lf 1477229060987322376) (lf 1135002771931267118) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 9224444023324234301610) (lf 1044950569250971730) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 945864778902454328) (lf 3162411) (lf 3162411))) (node (node (lf 10773096719422698307588) (lf 9150666003643397701648) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1089988771729391762) (lf 981897974504915022) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 8117306059743079727116) (lf 7718199347) (lf 7718199347)) (node (lf 3473751) (lf 9003056064037875679324) (lf 3473751) (lf 3473751)))) (node (node (node (lf 5033271307) (lf 107212048171024) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 837765192095219752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057749) (lf 120952655151124) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 111061680865316) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 1135014320159031342) (lf 5570207763) (lf 5570207763)) (node (lf 1564859) (lf 7600923344060025405484) (lf 1564859) (lf 1564859)) (node (lf 16443547813) (lf 108858027065400) (lf 16443547813) (lf 16443547813)) (node (lf 8657838145) (lf 14093533244) (lf 8657838145) (lf 8657838145))) (node (node (lf 120956816408716) (lf 6346382602065745772560) (lf 120956816408716) (lf 120956816408716)) (node (lf 14698504331) (lf 9150566945342316298294) (lf 14698504331) (lf 14698504331)) (node (lf 139104396091621) (lf 9126969352) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 990900775847247932) (lf 3424567) (lf 3424567))) (node (node (lf 819750800901554310) (lf 7084324429206577840156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327403610181) (lf 138546787385428) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936103172250681428) (lf 1062926485121597452) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 9150404801462079504412) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804116164807) (lf 972852292678778888) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 13288128532) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940491) (lf 94568939094056) (lf 9731940491) (lf 9731940491)) (node (lf 65424767508503) (lf 927847081589604392) (lf 65424767508503) (lf 65424767508503)) (node (lf 12986944728738600517664) (lf 1044940127917113380) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139105067245789) (lf 107763280150566) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1237127) (lf 105558753935395) (lf 1237127) (lf 1237127)) (node (lf 6778691653) (lf 1116987273641721900) (lf 6778691653) (lf 6778691653)) (node (lf 62129454227497) (lf 945863686705791044) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293453) (lf 134153707094086) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 8855211853688846254096) (lf 1564827) (lf 1564827)) (node (lf 61028197556295) (lf 927847081992372288) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 120955406614536) (lf 16175194347) (lf 16175194347)) (node (lf 3162439) (lf 9002983993249698086980) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 963856087936303132) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901717) (lf 1004413776973873164) (lf 8120901717) (lf 8120901717)) (node (lf 66527500640313) (lf 972885277557686292) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154255887) (lf 136347495235619) (lf 3154255887) (lf 3154255887)) (node (lf 1405189058732695592) (lf 117654187327528) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1892547) (lf 1564732) (lf 1892547) (lf 1892547)) (node (lf 1007711) (lf 108863060230186) (lf 1007711) (lf 1007711))) (node (node (lf 1946378259) (lf 113262784675918) (lf 1946378259) (lf 1946378259)) (node (lf 1035945575395639430) (lf 9298023799943902789678) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 990900776048754758) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 129757942218856) (lf 3522847) (lf 3522847))) (node (node (lf 1319057) (lf 864770299735310352) (lf 1319057) (lf 1319057)) (node (lf 63227757764691) (lf 9150548936441364922432) (lf 63227757764691) (lf 63227757764691)) (node (lf 1657395039200723048) (lf 8560181037701221892104) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3440975) (lf 8117540285406610391122) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7305658333200028598407) (lf 138551552344099) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129753983303820) (lf 819749693805658152) (lf 129753983303820) (lf 129753983303820)) (node (lf 9224371956933029675210) (lf 14965735444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315186392) (lf 1044956066809085972) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1224988445433233416) (lf 878301994572759086) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33539064438813) (lf 9297942734051098345516) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 15571083368) (lf 7852564549) (lf 7852564549)) (node (lf 1958111) (lf 13153894456) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 1135024766928781398) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663051) (lf 7084387493895012302902) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1044953867785855064) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375405) (lf 972892974139195448) (lf 3375405) (lf 3375405))) (node (node (lf 10773348923200854310916) (lf 819740897712603164) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933972369477) (lf 981897974907617358) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 765688906493804556) (lf 16443662515) (lf 16443662515)) (lf 3440987))) (node (node (node (lf 11476770955) (lf 774704900767768604) (lf 11476770955) (lf 11476770955)) (node (lf 12550856883) (lf 95663954444328) (lf 12550856883) (lf 12550856883)) (node (lf 12839492374438441861204) (lf 129757338238996) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846250203) (lf 127554355527716) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 107214598209590) (lf 12013756563) (lf 12013756563)) (node (lf 96718788228421268288241696) (lf 864785692898099244) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 120952655151160) (lf 7047274535) (lf 7047274535)) (node (lf 17249018097) (lf 15838576700) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 702640712344371216) (lf 270351) (lf 270351)) (node (lf 1810635) (lf 7600923351756606799930) (lf 1810635) (lf 1810635)) (node (lf 139104396091565) (lf 7969732104954111623176) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391803) (lf 7969885260326791331908) (lf 3391803) (lf 3391803))) (node (node (lf 8486322024707295297670) (lf 8043555121041219354652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995510293) (lf 981902372954128470) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028083) (lf 8560280119092047478796) (lf 139104933028083) (lf 139104933028083)) (lf 3228003)))) (node (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 8855274910680699322396) (lf 96218878664843) (lf 96218878664843)) (node (lf 9076798002144061571222) (lf 76972189450252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 15570108436) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940485) (lf 107214866432040) (lf 9731940485) (lf 9731940485)) (node (lf 135801968418983) (lf 105559559241768) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 12819152934) (lf 876645) (lf 876645)) (node (lf 9445872513900345131228) (lf 120957419880486) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642899) (lf 981890277923381312) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 9298276000423524368428) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 972885278027612228) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457297) (lf 118761349382226) (lf 3457297) (lf 3457297))) (node (node (lf 1826967) (lf 783705505637187600) (lf 1826967) (lf 1826967)) (node (lf 12322920488879339913230) (lf 8855365002464456196160) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943823) (lf 74770817679368) (lf 16040943823) (lf 16040943823)) (node (lf 3375433) (lf 8707908145663846449220) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 1116978477548601372) (lf 59926403964941) (lf 59926403964941)) (node (lf 1794139) (lf 1062926485121916940) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445145505848) (lf 1098986069003108372) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5301985295) (lf 138551552344104) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550600218) (lf 1080983764853276712) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 13289119814) (lf 1990851) (lf 1990851)) (node (lf 2105595) (lf 129753781469226) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 117660831105108) (lf 10537361555) (lf 10537361555)) (node (lf 7047159879) (lf 963865983540953134) (lf 7047159879) (lf 7047159879)) (node (lf 16040960235) (lf 945866978798223434) (lf 16040960235) (lf 16040960235)) (node (lf 3260709) (lf 107756703416376) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 927820694518611984) (lf 319523) (lf 319523)) (node (lf 50033618214931) (lf 9150566950839874437184) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194345) (lf 8560280116893024223240) (lf 16175194345) (lf 16175194345)) (node (lf 3227987) (lf 8560280157574954451026) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1140924421) (lf 878304191582781456) (lf 1140924421) (lf 1140924421)) (node (lf 11142328850567594852366) (lf 94563637493800) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956382669815962) (lf 107758515421204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 91270471270436) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956873) (lf 107214061338670) (lf 9731956873) (lf 9731956873)) (node (lf 68723839311917) (lf 819749696624312364) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906709733) (lf 16376127604) (lf 15906709733) (lf 15906709733)) (node (lf 8658067569) (lf 14496235576) (lf 8658067569) (lf 8658067569))) (node (node (lf 85835946946058649289785356) (lf 1135026965952036954) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12175256455500754599946) (lf 8855301946572114755638) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788191944845590572) (lf 1062977062656868447) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440943) (lf 1044953867785797688) (lf 3440943) (lf 3440943))) (node (node (lf 1368103) (lf 981870486713860124) (lf 1368103) (lf 1368103)) (node (lf 64327672045651) (lf 1080981565829988436) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 107761535320076) (lf 16846315699) (lf 16846315699)) (lf 3244381))) (node (node (node (lf 13624369291) (lf 878301993364799516) (lf 13624369291) (lf 13624369291)) (node (lf 16308986035) (lf 864791188308672552) (lf 16308986035) (lf 16308986035)) (node (lf 14832853149) (lf 11006631972) (lf 14832853149) (lf 14832853149)) (node (lf 2072701) (lf 1062939679261130788) (lf 2072701) (lf 2072701))) (node (node (lf 46731190509587) (lf 1116999922186387510) (lf 46731190509587) (lf 46731190509587)) (node (lf 140750441922720) (lf 927836087681400876) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577798375) (lf 107758515421244) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 115461874925636) (lf 3162371) (lf 3162371))) (node (node (lf 778267) (lf 819734300642836496) (lf 778267) (lf 778267)) (node (lf 14832722061) (lf 864793389479493690) (lf 14832722061) (lf 14832722061)) (node (lf 15906676909) (lf 8560036922513145774088) (lf 15906676909) (lf 15906676909)) (node (lf 3408193) (lf 9002902928456405270596) (lf 3408193) (lf 3408193))) (node (node (lf 31338833174537) (lf 9297933718055750565916) (lf 31338833174537) (lf 31338833174537)) (node (lf 102762974726248130400518164) (lf 1135026961187078234) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980582645) (lf 945846087204503572) (lf 16980582645) (lf 16980582645)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p29491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40b2135c1ef03ea141c13547298fca1ca4083474b904e1d2a3e8c7f10fa11dbe413876ea1ef16742e350f58286059a879c793103d382e7038e0aa1e306d418050efa0f6207a876c50b0a061942875c5630ade1312335c1cb0ce219ac14150e98196031c00f50e7801e12bc0ee50e5896e005c0f950e385e2187408c82a49f0f121c37784989d53387477981571bcd38de71b83d907e60fbc71a4e4785a6437a71bce4707ce0f8c71b4e479c8e0fec7c34e098cde120435143cf86260f3a703ce071c120fec7544e0787ce0f8c70350e185ba437e238909aa1bb0bcc0619016a1b7071401b90a50952077286cc1c50a06419c00481f4a1af04e40b050d587ce3e22869c3fb07ce3e2a868c14d01820682867c6e7091643241da87d30faa210c41b87e70f961d1c0ba8408a19b137c29750cb83521fcc0b087318f121cc284dc1af2135432609e8669076a1122863c1b70255431633882ca844f089c165449d890e127218ec0390639430e248843ca183140c29750bf8b32165c26250bd85e2046415050bb890e1b9c3a3863921731fac412c82710493f0e24381a908e212625dacbab176a0ed45de4dc189e237027cece5b1f3a0f947e14f718d821b2434f43cf8bc20f3a575caeb1462288416889fc9edb050404c81669d5b1bcc2bb86a09d5712443a890a50c461082705ce0b1d5a0f947554e2f9c5e3dc41f28f6ca16f3c2471183e51e4d0f3e07d83cea137121c3778499209e3f9a223c13b076a111a575d09b15f60b4c57550b58076093c0ee50b3896e005c0fa42cd85de0b32858c189032604aa3aac53700da129c10c87fd0ef61d52857c191033e04aa856d09d215706c40c9816aa153428485250a782960b3a852c04903e9428e24784910795428628585070db5427e10e82ca84eb070c13a509d836204aa84dc2d705ba2e0a5c5ca3f17160b4c5d65099848e372a84bc671059905c63798170a0130c4c1e74131836e04c23adc119054d1c461878501066917360e3850303e10bfe17681b905fd13e6804875a853302dc13041e589f2173414c84a703ca1c443fe50958366120c0b642cf85de0b3a849c2ef0ce20b3a0b6c14302d942462a68081045d09b6179826ca11f0bb40da82fca11b37546ee823d1bd5422e13490898b4a16842624fab838201b410d4f939f563e4c1a18f768e9f08fc3a74fab86920cf47d550878d921afc32b50858dbe1a42841c11b083d4016184853d200a41fa840c02d20f941fe0e08071043541f6269831a8e9f134c29b8305038201b4016821b0e9e0c6a3c9c7e50f2541ee3f28728a08b0c140ac9029208a41e63ca872b8ef61caa6e0c03f03b936ee6dd8dc107c636b27f5c4b3096a19f23a8c50d1fd51d1e21a84988e3f06b437584870b1a0bac05b82b90fce1fb442188150e661d6c420871f102641dc13080d901b616d42db821309ee010403680210a6e132410d87530ea21f94410870b0fee1d1c00384a703ca043c30881870d7a04d432d82cea0ef163417580b704bd41d641a8837101d41ce37a830085f31b8417281af05be0be2838c58d0aae16d2837c6e305ed41b624386eb093520062688800a0d7135429b81c100da40bc10c90070e7141a682c86f10db51d960388218826720bc3b2412f825e062c09943d381f60f4a833c4e503b9412e172904aa0cb007c7f882810549418e272824b20c300ec0ee505f8efa4176421875aa0b71fa4396c8370e594166336866b098907760e281dc83e7071c0f94feb838e3faa82bc17d01b1415609d844aa0a716342db5051890e06bc825849b209f1e143f7c7f10fdd413617482ab209706bc17d5049823206e4098504785de19e40b8c5970db505be0b7818902e140e625390390abd41161fd80ed0211410e26781d4a08301f425c84b7096608c40a3801ea07f038403346598ce21b6a32ac6590d82195281ec6f30d3d40ee402873ca073200c41787f4a05f06f4015902ea06f14d42ad5035836204b2819c33b1e8d40c63c7880590422012815c6870be51d3e815874ea05f09140eb502d8c4e049415247a98f5240ae417878aa053135c01883fb0635409e1f380ef0211409626c81d6a047189c092841ea04306a40c384990e66210c3f3471d81b620d441b871ca03f1cfc393c80b0e4d40763d4882f0e25406e32186490db540660c6818b04da1b4415350178b3a09b280ac66f08b5158603b80ae8abb191c32786da893f158424f855ca02714d42af50118cf20b2a807c765105e206a806c2f304d51aa624985a7074d1a9e35386bf0d511d2608c812a8e231c443a44ffd9ffa1d3a805c6bd0b6e2104804c84310191e5e41787a88e031c043cb5007905e1d3a400c6870abd1f0608d81a08e131c243e047038e0620023b4c7090ed11e663818798a00b0d84801c70d0ea540062af8fff8f523ff641788028f631b7c2db426785e6099a386c70d0f611d1641787449ff70c3418e4ff990421d427fbc0dd1feb1fb47f9c8150e3d048e08f8123003d3fc6090811d003d3fbe08b8115003d0c0617683009fdb02dc06d4feb80aa07d27f4c1b506013f9e17282f89fcb37541228ebe9fc7372c73c8fe1847e39827efc1b1023204c27eec3f507ba3d726d9c33b06920d146d941d3837a074a7edc04d00a206827ecc3d707d239227ebc247047a37527eac23d048639827e9c1af05ed) (ReplayFast.packedGroup 6 0x467e8b786cb059d467632f82bea337150c115519989da3fea3e0c4910f81465e3718fe70d26202c3bf47a58f4a1fb28cac7cd0815464e0a29150a32344ac2da51078dd6441c85a518f9fea12728c6d05d0e35462e0cd812aa31308842a751879fe20a9a8c2c0bf073d46062399180a30719ec22f51818352022c85a913f0fda05f47f980d8a2ff15cc262517d885a45ee19091798c2a044c20545938cbe04e417384730dc206a424387e70fd21dd4396880b057e0af40b081630d261a44822806d0a6e172c076855b1006401c09987f5043209d430985930ff145de08c82a4a26f162c89b5175816e45ce7f3914701b145c6061916f843a40328b6c14f08b945ae34991698e6220fa8b3c13d0cd20afa8b2c13d0895458e02481f2a2c3441c24d5057a0ae058a8afc50303e5457639887a6a2b7451c7f35159828a11728abc06101b5455609d846d22a71974225515186ce11728a7c4d5048a40bc81d855ea27f06a489f5141836205a2893d14107393fb632f8fed0b1a0854406905d0eea449c12f514d86ce16e60a7867b08b916ce2dc86af0b65452e0d391498dda3f9a8a3c7210f094516061900ca2871bbc7f3514186ae0e4a89fd0b520b6058a89ec7ef0ec144ee0619116a2731bbc7f3904f093544de05c839ca26b13842975133902616da898c66f08b944be2c58321073d44b63c38818a257446c24e512986420d4a893c17d057d44968678066a24704ec32e9121876a112288fc58b0b6d447624d911b8fde205a88cc7b50e35445e2ce900ca22b169c80651138b2a0982888c0db213e16da887c4e5218144363848790a21719742245075a0ea1a4a884c499220f1a4c882c80b0fd1440e85a91019fea036a87fc2031ced43f63c987348e9f3b947588ed70e9e376a87dc7f90fcd434638787e6a19f011402381a0a1931c2c39a4ff79fee42d285dc1870ff942a606c85b5213f1c8c40c50998cba209a845c0b901b541f673584d71cf541c63708473093141be1f18e14a0d7204c2da50658b3a09a282ac7790fe5414610982bea09b366c2698d8ca08b1a4426886928e3f0bbc38f475583821d52821c2f120c94086243902084d7071c135503f8c1a433a812c43521751d6e178875a83cb06fc0f2501985e6422a802c1c721513aae0e38eaa888f122422347478dce1d1a7f6c6df20e13f4e17290509093123c868484789124322113c2f3044d05c63368170908b01c480248438486426214cc2eb05312106179909e906f0b948374835860a41f2418c24520d520be01890448ecb14f43b2482789124152410c18f203120760179024902b06f482147f18dde41323f2c035207d09ce0e18272839f06f40e742fb85ca0bea12fc2eb04bd086e0e0821a8433070410c436586120d923edc1ab1fd9126e243849a85370ba414d41e7837e079a130c2eb04c10d86184836083ab06f40ea41d1837a07420ebc1bd03ad1e261728fd285ef0b9417b431b860a0c6a1e2c30b07890ca6183832887830c2c1e043c386160f0a225c48908950e76246839c888b122422247338f121cca3c3c7890f0d1de63c487788ec71e243b1474d8f121d32391c7890e45061e3f881868e5f1fc439747bb8fe21eea3bdc7f10fb51c863f88720800f1dec00347438ef61d0a38cc77b0e311c2e3f2870a8e2f1f9438b47c38fca1f0a409c81510251ee640a87b88f4b20543d24759902a1d6226ec82709b91f1e41387c68f9b209c3e647a3904e1e8a405c83710691f5641b87d48f8b20dc3e24777906e1dda3fcc8430ff11c3e421870e8fa7210c3e947c990861f223dac8430f691dd642187748edb210c3b647ff901620723f0c80b0fc11dce40587728fbf20843ef47ad90421eb238ac8210e291dc641887708feb20bc3fa46ff905e1bfa3dec82f0f791af642486bc8ffb211c35e47fb908a1af23fcc8410d7913763ff84dc894f1fe425347f78fee129a3fac7f5094d1cde3fe84a68e6b1fec25341878e6a061a399c737030d1c3e3998186800f1c3c003470b8e16001a383c707000d1c1638280068dff1bfc00342c185ce0b0215ec2e705790afe17382be88931224224440589161012204c48b0811101e24584068817122c205439b891a0e6a1cfc48d073d0d7e184835e86c70c241b1435d86120d721e3c30b078d12662438498892b121c24a4497890e125a7ecc3f11fb13e1e0d78f86a18b0bbc862431d861a0c7280ac48f202942960e390a4a1071244841509785de425a84ac0a3212942d60d6906ca0971bbc825507f8a7a41fa1e9c5e107a540a61829028a05f1354817501785e6405a808c2ef202109a6179826884df0bcc13743a789260e9a114c1c9045108b60e4822c845707241154457891e115a1b9c31106e50a8e17882a2854f0bc415342a985e20aa21e5c31307950b2e17782ca85930bbc16441f5838e07d20f8c1c703e107de0e381f6845f072411743cd86260f320f7c1c703dd0cde18783368847124421144218922108220fc491083d0a8617882a0854b0bc41524fe985de3fa2141c1cb050508c60e48230866b0c3c19a4331861e0cc2199c30f06650f4618983d08837124420d441d8922107217ec2ed05f9117e247845e88b7123c22d4459891e116222ec48f08b942ce27590b4a1470c4c851509183924242261c4c3216543e60da9072a0471244811502d85e2)) (q (ReplayFast.packedGroup 6 0x321e94b81d6990714dc2af4c7b8f0e20b262ec6e905f52bb61708aec8e4f042439387910635041e26b8031020e1e5418d410781da041a622c4ab09761812618c1ab239d131e280929e8703131c1c08c7c98471e54083c72b020d201e96288070abd0e066188c2307024a4465c8c4d198e32dc81592c5103d30c61428cde984733648598c268947041c393879120510e061c084d719710e06263929105de0bc46188cdf0bae0a0c14280e9191e31141f28031099a134c25084a3193e06fc17782f10bae0a0c0098285192e308c64d92a918f6041c39287bd078a10041c08c8b00e21bfc021927f190d30c664182851a5d131e9488c9f039a4b042638d2709b6136426a8c311a2e34bc69585d7255233ac67e8c5d195e07e40178d53046a073c3a0907b020e0f841ed8d231a3a1a74963455b863640c42ad52c78c9a1812960cc4d196a32e494892c107ca331a960cc9f00664b026a9c0e91aa52d5e16d8b56a58b1e4c81452c3a52e074a815c3e70b9240aa960c1f9252e075295fc6330be14af61f2831aa52f4a5c3a052a985de0bcc2a192a8a57709140e952b980de11041b14cbf867632fa95ac06f06c1327e95a8cd5193e49dc9528cbf0686303295bc5d520114ad61788c9f05e61732959c4bb0461354e07782ef05e24a4414185d71aa54ac612d82510a8608c2957c00903b94a8617782f105e608ac9508228a55b09343b54d279a4e133c2668c829a4f349c26d8c96a5570aac5b452a980ee08c2953c54d010208c2952c2f105e64a8e286805503ed4a86259801103ed40ee26a81d72076404a94ac06f25294a7e206929d80960cda94dc0710a7a0d8a94cc06f01214a5e3c9831aa52b1d0438b8090a5271754302529185de0bc4947c0fb0bc20a0a943d28701194a360ce818f025513c617782f3250500fe01f84f11ff51dae17782f323351ca62e580ed251a09d4394876aa51b0abc945c10721de17c25acc2bb16b22a541558b84a513475404852878e2a1cf2942c4e31ff54a0e03b8228a50300bc083901f03a949fe2808336a4fb13b418e527b89c60c7293ccff524b549de17882f324eb01240f752738b1a16d2938c2e70cbe1fe2906c18d032a4832937c6ed22e706ac8b9526d8392071c134526b8df60bfa8e3c5df238d1a4e32f8692a3e7007c87491f2839f00bc0e752698c1a10c431c51cb8e4a041a3e7c0bf23951ee636086d10b8d1abe05c87cf0f921ee43f3839f0d5e496a17ec1b905f9499e0a7867b08b544163709104827f050409f926580ca018c00f5147a28e0bea931c13924c3197c15e525f8dc2119424d525d8dde496a8d2c1ad2349496e0d6849ca4b31854089829aa4af11cc0b152559e260cf4782525388e62ad2928c2051ced49369268ee4a49f1be4180516b85b645aa926ce79040e3cda925cd891dc6082473352499fe2007c13c82a4a48f3fbc095524588da11ac5f752439bb6091473352418a3a2b0a7d4cfa91f220cec7e441bb83760bf288fc51d159940ce28f911e9ea33d7c8198f50a47f0494211523d8cba458291dc60d0c7548e609f816681eb03e407a81a0a46f14841a9523583760c028e1c1bb238548ce6cd833d1e2948c61778143034148be0a182cea45b08dc63e522b9cd2377411b8eb2a4530afc3ac8fe6a44f0afc3acc7770efd1d5e2a1822c84931634168821504921d5c3ac905d0f06097c0bb9148a28706bc8a152258cd24592299c1ab20ee1bb482e877d05f514c629884a90a65474e36f81ad08de474a82bc1a50e421cbc82b5223834a1bac23891d2a44302e40d2921fa34e48767fa80d8a437032c0f4826ca43300d405751ff8b4e47fa90bd1151741485632e8692a427468c38f5211823a0a82907c7b90fd948360568166a4170494210520982361082903c46f20d5441624c91050d2148161099114a2c31b848b05203a1d209b2900c313062211628ffc0cf04d947f60a1816aa3f70dbc8cac14d08b91ede8ca87b6a3f305240d051f7a232036a8fad16902c545ae09c865f22d6058a835c5570dc242d488387ed0d6a41aa8f9c21f201947c617387750e1e0af40868271054947be2868055066d445606791148f1b1c643ca475384360104385c70b0ea51c0e381878ca3db19e411282cea3930bbc8e451eba20a12628f4c2dd23bd479e2848336a2a319bc8a851e5823204b28f1c1af227145b611682290a9a45b28f0c7d50fd1477e7f381630e5e1e128d2c0b901b1467e8d2821d060206240c6919ea3bb1b2c8b747698236108a383c7690e0d467609c919c89f313e42da51db827e050400f519d85b64672839c1bb20e50f6622483d90d1944462908061222147660a19092a37f163405b87e70fda41747f9881320ee46fc06c51d78d821b2435251d58e3220228e9d1a32169474633886a4a39f1b8c16a9172a39b187c36d51cb8b2a0e728e4c675059a471e2ed86daa38b06d48e1c6fb060147062ca825e82db06d40b651bf847e16d28dec7850fde12728d0c14323411c363868734a37700b404851b98a9608c28dbc679059d46d6109855104ad46ce05b858d215146c617086e31fcd46be3f587a306a546b60d291a70b270b6c2c951ab816e03628d4c5a722dd469e23986e109351bd637a82fea34b087435f86c3059e06548b751a38fda204c7f987e720ba02dc2c690530532080c06d51a1843a) (ReplayFast.packedGroup 6 0x4f462a3822c95772b142168abaa79f07149e6c1cb050d425e13b909703260a929e5c00b04594b8e24392e326294e3e239938f24ad29d62328a74a79300ec2b0535184fe4d429e2c321278a12729e3c4fd0a594f169079184a77f4efc09753c38a224ea241bc1a705c220dc63d93b28b5312d425d85a8a7830c842034121854a0a8c09081f2a2d311d48b453bf823610f29dec53f0b054eee0e381cb05454ee62a392f4a17342e431e53b7a4e2197c16d88330d214c4e2d19312a76b27ec1708b1ca7671b742f5863a9c9b39341eb8e3ca76312141c953af8a3a4ea29d6c313061e106a468c1cb0626178426248cd91a2234c26248cb9196233426253ab84f60a929d4c2ad011d4d7613d9176961f2c3c218842916112c3e5818437161d1ab628e935c8c83048c210463d8c821ab431e53a7828a0f429d2c6c30da2180432853a3823610ec21053a1828a05a29cfc2d50cbe17ac348539d835225d29cdc47d08b9047e210811f08354e6622f819308451ede05f81130f6d45a6348916902c147ae8f586928f6f0c8430a87b6a72f0b844fc51598a460d52240c48122b14b369668090a72b1b9c24e539384ee40b29c8c1130811432e865849aa71f416c24c538d8dce2b229c5c6e108de12623dbc7b7073d4e261da8408823f047c1e8538784ee425a9c2c6eb09394e0e37584949f2706041cf4dab9f2636aa9c0c2c303414dfe07b81a0a6fb12c42579246a6f713ec1945379829e051c1e85377824a0a9a9bac03303a94dce0d68439093a1db67fa80d485371db414d51278fde1eec24a849d08c205dc893537181ea0f428fac13b23ea48529b7c3fb190d4db622f8484a6d72a841568a8680a301440fa4047808e108a9b4c6e701254d9e23e869e9b6701540f942f785ee31ec31f4dab9b7a36cc6d5536580a6105419b53639c764c5c72e40bd801202f29b0d03110694d5e3c687649aeb06bc9ab47a58f4a1272011c0231ae94d7e190840aa6bb148c533535b8336039a9accf87209e1e229abc6ef237a1e22971c66921f5024e21c92e30939023e307863e8003024c000808ea1fb43f4814535580961c429a9d0b909394d460a182cca69f2094408534d8186099a9a5c7ed102616ba99ed33d14cd4d2652d8a6b05aa29629a3caa505b22a2a9a2c04b06694d0e56582df15414d061d1931aa67f2a9417189daa67b1474534533b81da09d299cca6b13a60b8452d4d238d961b0c691529fa5964a7a8f9d26d23e51d5611f8754a08712fc82152bf89964afa981c46326054af601892bca5831b749604d2f89a234ba91ec4652479495e0d492569fdb0b647f65175835645d281fc42f207d401693b9004a62b06a498a5311835a4c4297ec46725f94aee01592baa52f00bc0ea465985de19620dec1bd252d477e01491dea66f00b418d533589a6404a922c46724894cce0d591aaa3030b8c8c05139835a44e2891c46b2245111e23584468e8f121c3a3532f847e4cba931c2dd229546c616d9262a34f069c8d851938352469a8a8c47d22a1420623f9192844f19e41134765860a42020e0c1c10ec920760de881c8f131bbc3c45331806e419a997c06d0a6e0862905c62724154cb6270864d21814cae27e84ff0db5322e0fc8c8aa20f11cc88352c1886a4b02994c21d25894c9e24d920f073d4c9625b84af0a554c8e0298332a643064c0c58168a63f15141b9531d88fe0f4298dc50506694c6602781a0a4a3082c928531787ea0fec72b531588ce126291dc42f24754c4e2cf84c4a62302dc90e90b4a3d306a437791e89fa71bbc7e9530f8aae1b7c2da530d8172162c1cf530b8bae1812984c077045d47e60db884924ca123c8fc53078df20bfa982c58b25a14bf609d92fca607109c42391e1092d4c060d48160a5ff06b492f52fd8352058a05dc0b901761c4c046523b8dce48ea13ac5cb04e94b1e0779280a5734b1c51d527f888249fc95c52fb843a424a97cc1d702031d0483d8100a5ef0f9c2f852f580ee08b2629cc6b07a6314a7fbc1ad1fed4bce2e49038a5e30c6c3c68090a5df06bc37782fb209e3e1a5f3cbe717da119c51f52df8922123c96f52ed817206b48c7d18f01b54bae2a18582a5d3446c2da52e789da0c7485752e5899e00ac0eb47fb8c7220943fd47058e0a1eb47d552e3a17218fa970c7a910691efe29a87bf0e121eb43c88363000220d296fc3cd214600342568ffaa5bb123c5208be908ce2fba185c0810a9a0dca081c02901de0c2c1f281032101128e01884a2817b004405740bb817602f437f52db8922123c1e952c380664b0a96cd0ef0be54b5e05f91c0a5ab06a4967849aa5a70e242e350798aea171a081d07902054b4637590b5259f446c2db52cd8e2a1c12899d1330f054b2e2ea90a287a70c4c1e952c980960cca963ca411473119451c52c58cf6053c167455b8a6a134c2ad52c1890e11bc2f58747217218ea954c6f70cad19663798658a53f03d48045297848a207293fc4a5078d48fe3a1902ea3bf055c81351cf8cde115a815c06f011940060a2845e9f5701bc6a9c53506c134be8158157103e41ec8134d2b8a6e08fc7d54d278d921b04691c6030d413476313923e9a2f01bc29a900106c133f6111814b059133ae3a08793195f00cc26d831a9937069c8ef4c9789b600cc0eb4c8789b600cc6434c8f87020a1a645c2910569))) (q (q (ReplayFast.packedGroup 6 0x11c42318a2a9a4728b45e3846d1775277e55e8ac708da278236bc47113bd114e29085b281c7114c36b80e300c64d04a31831d28aa3c4a36bc0e30d861b2c69186a10bf61a94a2a941500c606dc36c86d70da2037c9a0843d289e0ddc9cc93709a5f00a4697503f88c640fa853c223214d4f9e37393f2a7571b949f353778c424eaa8c2c59523094aee26a92baa6bb18849ae53518cea4d42240c66f090136ce3139376817714346d9406b80d602eaa2ac6cb0d8613f498f94570d41504677194911dad011e02580469a471604229c4532822348c2df85309a47515407186cb0d865254229949301c5114e22985bf1a45515e30194569a47515427e8d230a593f96a19938488a7515407186cb0d865254071806528aa114c69181dc88a7038c0938fe500c606dca0a94550db21b5c06f84530341511675081f91ced114e9a086d10756513c22980f9288a0e4aa4ad27d07061a7aa2ad455263e038c1c2949380c64d047895455a63e50540718fe30db21b5c36880df01ca049c03181a1050e03dc0e59341289e0c4c2f091f907a14c7e2dd945488a71b4403f931f08a6513aa48c33b1db107f60fe8e928c6f506c31a86371e713f9607080e29fc700dca444f3f9fc63cfc7f282371bd5523e27e84e30a593f86a2e83ef07e2388a6ebc20f0e961e026e6c95312b60ed44a44dc99b9a091c11e82431b9137367f08dcd0472375a7f0c2451fc15236025931aa9170124a33545f863611dc3efc7df0f1d42de03f845302a13f1e50a81e114113a265928b2b05a6282272ecfc707ca3972701d0b71d12380a85bc3e307f637fa837d45f20de42daa44c4eb03b9521ea438e2307ea3852a43c3f907ee3c22a42cf311e220cec7815483855a2a02a3fd47f16e30aac1588b70a9032ecc2188bc4a5d31bac974938281cf030c07345078a0e07c288ec21d059d3d06375911d0b693abe6c48ee304063a4a6b5c4fd09ca14b2071c0e326b5358e6b582011ac5370e52d8a69055a295a6c0ceaf1b8608046c04eaf841607fc7574f3f9fc608e47f24d9f9e82367c1a48f3ea25b44b48a4547f978a0abc5ae547d953e2a141568ac4a8f306bca3c547b953e069c4f054798352276aa3bcee31dae0d246c454758a4614845f8512da25a5082a39cb9115f12b9e57889f305a62b9aa38cdcb1bf6056473a49df88c6277aa37c3f5190d51b602190c8a8d73fbc8634e2d9c4a38b41f18e269b470ac41578ada9aff08146bc4d7b9af6081c0fc8d7e9af735ec6d154699c8e2962a33c50703e5519679d83fb1c4135ee0fe8d7aa0fb41f426c84db1e11518e2be8d229ebb518c1fd83e51eb9518e7a683e71e893a261f28e88a8c33cbc1fd8e1aa8bb3c2478083f31c2943fe87f8d9928ba35ca87fd25121fe397a928c20903f63a82925d24b24a236641038d72a8bf42dc1f383fb1dfd517610481fd1af13a167408dfd07ce3a12a2dcd9b28b335cc11c8d82a8af17fc29740e3871a1b2c36180e307161a7c2ff9430a8ab13f4a29c4df0a5951467828c871ced495692a8d991b1e0cec6c65255a4aa0d0c1a48efaa89f1da421e544b8c06512aa26c6cb0d861a84691944b8bf642fa9b5d36b1591512654f89e105a62a3a55dcabb086210e455b54479b2a3c0419e8f0e9d7314d475c54118d861b44a0853fb83964fea9add35b218d511623e9443850e17841e853f78bc24fda6b8c02f1ae1510626a81d4a86b06dca1854259dae3b6419e8d88a46748cc7834f13a84a50d478983391e0950d619f83451df53afe75f9434a87f180c279543d9b320d1c782543b9cee3af411c8f36a8733ad411c8e6a9fab39b411c8eb69d7f3f5475f82351cf150de759823f1ded3f5e11d8fd71d7d50d67598ef7047239a2a19c6eb259d44ce376913322954e6636c87c1089e4e62a18d3bf025531ee3748c7b05f550be07a83cc97232e444fd82d1143d50b610a92d6a8574e1428e92cea85314742db4e499c920f8c71c54278276119c98054259e563c3c19d8f00a8471bb417d54218dda16d2837d06f1c31507e88d85b2a83b46f4825541b9dbe3cac3198f2ea3231bac8c85419835e505e377849d209e450a2d8c6ed0b61505636186d1282717fc32854118bfe194aa07d12d22912e4616e82d315d1025610f809504a928765c882d505c228725c8cb9105a62932a06c65d027611b422453efa7de0a0a82ac21d04a52e568c99055233928865ca82d505c228825caca5305a62e52a05c9731379502636c86d70a8e08c49f6807b0341501e2f5843508de4412a02c423123531ee63d863c92e725cc4ba82db13554fce37493f292e70b541708972a80711945155401835e12729ffc57d09894ff6405868ca7f74fbc00f53f987161a923b6c76d09354f6e36593db0aee348c85f53f781f60f4217bc60f055a0bda9bdc04326f54fd60d69368a7331b2c3689398a7e71b745e351eb88e647aa9f8c27719f94fbe36c86d701e64dfa9f6c07d27c51e963d28352a7d728b45bf82db178d4fa641293a8a7cf1b9c3748bc2a7cb119c5df42f78dd20bda9f1c547046106ce0d980a101cd4f862828330a6b7062c9ad53df979628bc16d8b80a7bb28cc2338bc0a7b717ec7564641a75a19029ecc1c9038a09529ebc257059a08c27d7cfaf067a3e629eac07500e606829e9c03d015d013e02783349f2718341908f930815) (ReplayFast.packedGroup 6 0xb744bd501595462a4c16a8acc9d0f4224262854320190a7614e938097271bc432b44f38c0213ca528d3df143f294450f82e1172529461698a509d0711f480a4e019d063a1c1f28e00aac317541e8555f8da21b0c32b45fd8bee17f426255058392012c18780352a09557630d841ea6174c2c143555b8af23f8aaacc983055a25faaabca9f055a2a12aaac25b00ee094aaa9c0c304d9554608d861b0876107a37fc13b0dfd553e05c842d225e483ca66554d8352119c24d51afa35e4e1291bd3850fd61e8c91b5395835a4e52aa5c11900a13f5e7eb908c9087210c73c82411bd55526142902caa8f13bc0ee55458a52535aaa1c1f50b9a013480655418c3a1d6aa9fc4711fa5456e0d582dd0116456a8a5c27721c541fe169914a9ffb08f42af8ffd20fd4a2e09c82db02c51bfe0d4846720da478422441e387ea4cda099c133037e172c07687f50dfe078c13a51cd8922473292bc4b5095a14ba309d1c7050518463ba84730cbe04e48ce82db24e21a4c82292570c22184c3aa41778b9203bc94540dd9d623b2415d8ed481af035c0bb80dca98f1b943c08783104a204ca63863e8f8b17a42aa868c859b064c16643ff89320ffc3e287e8aa7b02e493751f7817247dc986444b89364784225522785a6452c09c9226a83f507c85a553b89061a9aa9cc2b120954dfe0fc81fb1b1135fe6bf8e92a59f17fc32a4fd18b1a3eee37592cf29993e9637591bf29993d7622683ca9c5b3d747164f95a7ee34720e8c4cf03a13d5e368948b054d3d1e26984cd09ae3f42714cf471eae0f947144f779f4a3dda08ec2f1023a4dfc7c6c61d0549394e8ed81669c9b42fc2e3482387424d523dbc02902ae024214dc64d226905d60ba8e531f2a0f947dd41759c9a0fc41ed8f8c812716543db408f88721b9c29182af03c2023c049882302ea0a6aa8ac5ff2a2954de155953583c23a4aa0ad4151b8a056c6ee5533849a5222a36c1bf28d93eb6326944e9f4b3eb41f18fa4878f17241e346fb8df6171aa98c47303524412a97d4cd209e508aa96c469108d1f5630d841a8f971f543e5552b8a020cc20a4c14d029154a62c0825a907f20fc3474cff9a1633fc1fb8c5aaa4f0a1416655258dee1bcc3024837855a20daa90c14f23060f3ca90552386ce460aa90c67b059920fe41f951f8f0e3f9aa8ec47f02d5546e6a883e51a595466280929caa2f138430241498292007aa8ac6f10ca5544e0cd8422a307053c8c1551188fa115a339c6730cee1312a87c4ff0c3e1312a86c03b015d542e3d48364aa1305643d795078fc211e201ec03d1ff514f62068d3286cb123424480710a7a0d923eed5010fba540a1afc48d09120d7aa81c489090e540a1e0c489091617241e0550580ee007a886c48909160f8c2e4910d1069540e3428476a21b44341e05501891a122429a835ca9ff081c94b435f80de0d7aa7ec15908f10f0e244848b01de0f0aa7dc35f0fbb1e5c3ee54978906525a098c06302610d8e29a8362a9f3162c23892d4a98b10eca6254f788e60b8489c54f5806e012403354f38bee17f498954f185e2187436d517f8ace45faa77c6ed298553ae02a94eaa9db14a429384c49fb73f6c0fb54eb8a1a0cd2210c623084153a625984ab0a5d363e19c8d8e818f004406381f5202d17662ee85d90db53e6e30f86db0bba108a71ece3d1f360f847c654e78a0607d2a72c5d30ba21b6aa71c1a505c6022c0b154e18cba11a434654df8356537616f8fe6a2af06ac8ab54db83560b447f340fd859a03f433d86750795444e05f9112a84f0b84a1354d98dda50760d7941ca9af186430b84c4a9ab1bb43ed909f20a54ffe2b593fe9c131bc42ff8e08a9a71be487854d18dee43ac30b85f70ca1451e0d59146a05740ac80e8faaa28f451c06d54cf8df248d2a66c6eb24b5532e378869ea9931b9492d87eb0fda20944098639298f1ae42db54c58c361082a61c58d016e4442942c03d25095306a1e8d951e560d247804f2f9e5e3cd41f48f08a87b50f41a583451b19511608d812c83fb07f4a2282070402397a711c3df1c4552fe28486daa97b4cac29554bb867a3c22a5ccee11dca1a1477341d588620752a5bd1ef04da169c9f054b5a64204b2a59d26d003e43a4024826ca9634244137512d835644b2a57c311061a0e4aa30c1ab1fcd50a6372942883ab162c372851d0b6e204440b87cd28c10406017810103a93e2e7cc83e11f1551863dd8f92a8bb12d42954e5d9cba3e827f0cfe128c251729afc60d08624d7a8add15b01b952b625a804ea957521c7818f3507f63872a4fd499293e3864a54c3f71dfd529e14385d70505529625484b30b0507f677181fd1ccd528e0258066a9433c0c1a48d96a93f0f741f08e14a93b2acc28e8ab0997f32e465f8cd4a9373c8c78283e51c3d52667818f2107ca3872a4bc5810d4d47d60d282e3011647d2a4ac6cb0d7e171aa15c6e52855524e24192c7815a05ba914c5210b6d46f62ff86a68eef1ba40d7904b087246f23aec5290a4e4162085c2d1042a1bb42c6810b04be05dc0be922882171d7482e87770efa0afc0b99148820b136c1f292c68007042c0018104a923140429652d58dd64b52a31c2d513b150560ac815d1c252dde5128b7705b62e8a9f5c9db154a0b6c5454a5185aa294250eca1d27d54fce132948aa7331bac3708bcaa6e3)) (q (ReplayFast.packedGroup 6 0x432c0fb8fbf1105432e03588db0b1a2194836c1ad1e8107de0fb89229c0f0c44189865f22f907de30881f7125a1b746d2806b11b60bac1888313090e06a423995a709321f9c3f787fd24e245f2308c06b11b616342ca892707522452261c06b11b602dc05f886507730eac48a41f7924611cc0d486e100d6005c18684b706220c4c48c83b92306240c09c82db0cbe565c48d8427093244143f387e90eea1cb48d8930104e20f9c1fd90e31e8a07dc47982911c0d0ee648c892306262484ad580a188e606a437084272246478424c406ba4520ee405081bb125e45c4481865f110604e426195cd124e1b7c7e589150b161234425825d060648541198923035211cc83690cb0fce1fa43ba92710e5a202c8d8860725161844076802911e601ac8f85215a4520ee405081bb125e45c4481865f098657344938883118a155c8b08922a2e348a41dc80a1037624bcae689270dbe0c4c18891831242220c23684c322e223142ab9215107a1fbc8c98922a2e30ee405092290376130c497888306260c448c18921043a029449182570352154491e44c38772028491481bb125e220c06182db05c6240c4629171043a099c36582cb04ee130a914c3b920e6246449180a1110611c40d48fcb122a0ee41d789270b161bac83687ed1026249c91488a4ab8f038c8b840a187720284ae480a10b02571a050c3b903763f2c48a892f2b9a249c2c5959b124202842a8892308ca569c97440a1877206ecae380a1295e1184acd8921125e573449386df1f9624542c580c32342240c32f82e7091a0c341898923123210cc24a91270fce1ff43e98da5108e56b2ae3c3b9075e0ee40dd88c52b9624bc49385571f9624542c584af097a160cae384611232248c21992e8ab9b0ebc1dc55cb8772006c25e9095045e038c8a255c9861a0c4405184830725571e05194aeab8b02e42c59110ab87121c2468936ab831b4413455bf861e0c4c4ab82ff0d82108aadec8fb1a3a2542addc6070ff11a4e2ab869290bb217468e886aab731b9c21c8494ab6756cc4b186eb12cd56ce37286e712c10ee617e83b8ab6321fc68e8888ab5f019c92a55a5861a0c3c92a51cf86220c4c8e755a38b26464a8fad1f508ea11cc4a351f5910e11bc44650d1843a095a7e0c11b0839396630d93ac9b4b0c3c189860f0c1a23cc68e891a8edb53c430d88f31236109c08990d1092d0ee61dc88651f96245405c830d0622248c0d695af23ea0e4c0428da5118a02b44418e59125e1b8423995b10ed93966ad38311062638f423395a29c7b06b4ad284969b4b0ee44918311061a56bc4328fcb122a47d4ad38393010a006c0078313046602bc7b789211232118c6d28e3d1cb20f947e04da5835a02e424b87ed1fe60354ad980591b4947d62a885790aea231449791f511060e340b751f588e647d2adbcf6f124147d60d686e109361fa4396831106260b8ca7191f522c204d4490865b08bd56d623f8921123217aca7055b3848e4692ad7c8652b5e56c603088a4ab5f248c43281ad1f962454ad487ed1fe6422aad6c92d2b57554448d55a988c2125cad3c433123156963f68ff32349568e8e78920ab4324b4a15c43928550ee67e583b0822304441dc8408ab3f0b6c349559d9242544618883130cde5442acdc47f1edd3f2e2d38fcaa2fb240c32e918312411abe190917d085a1aba7e5c30f0622033c1d34d219a4242b400b800f00ce3efe051816e9f230c341898f909f6f3efc1f28e569f233edc7c883e31f9556661418288ab2f0c4caa85595862610cc21b842912c6564eaa889509f5b1bcc35286cb0d4e475c2e3830f06263eb27dac0ad07253e06377925d209e536a690d58b06220c4c4468d2108de118c44991cf11153486ac5888d08660c4c6908f811f6e0f947284f81ab16348444683af10b206b421984970fda3fcc3f3830f1e220ea444280b9111a06b4186830f06220c4c19d833d0642035444480851a3a0e4c43f85c105d23efcac98fb49a432234ac583af10b206b421984970fce0c34187831106263e447c48f791f023484ac983a91109564e4468487061e0c441898321072e222468e843b10fe2244a2786e70c1e1b243fc84570886222aac8c6c9289d3dbe0a292009ed70d0c7bc4da5861a0c3c7b58f6f067a3692ac5c88722e705bcac78143120e06544a395931232564437780852b1602b446382d122e5564e8e29592a31b46948c692d6ab27563c0ca80a310d2562c4a381451282252437581ad010a0c4c1c680d91fe61fb4983925f093a252c4a68425085e475c841893eab170c3c18880b70172562aac8c0a310d11aa606786a8ab1f06c40b5558d91ee347449f558b92621aa446f5589895212d42938e4ca1db187415190ed0241561e2ee83caab0b06d40b55583836248c2ac0c3a107254e860d893a0aaff55fc5628437155d55fe21c8433156555f616a940682d34c740b4557b91422a2c552859313b5277e08d843b02591b5e36b89dea63747fc98d826c88a31b6c2289574aaf309dc7c655778c021952abac5d907a155ce15395718a12189c94e408f8c1e023aab7c6eb0a3a10e43d2556d85aa1a4aab5c4390a461e928b0c47303524582ab4c3ab2591559e284861b2539559637080bf0b2a4c9aab1c43b253952365389185152d15062cd948c8a7f14fc2a086daa7bf15fc2b684c4a703) (ReplayFast.packedGroup 6 0xea449d842f097e12bc302896b090a19741d7887111fe4bfc4aa87eb0fce0ed43e687d3089205ec9e048ff861e0c4c68e88ff0cba258c4a5846310e24bfc3f387d31c62112409a81b11c8b0e2c0b34e3192c64bfc3f382e90cba1b841d4893b12c6121c4a5842f061a0c3c1888313077238c41f383e51f0a3dfc1cb87f91c67181ca274e31929610bc1dc83a91276258c243830d061e0c441898e31289e181c3fc83971c660f8c7224e31861a0c3c72183e31c6136d67d383fb1ee936b66d68db5067636fa9fec0e32aa54f1629182af27e90356187831106261b2436580d4a75b10bc31d863d0c1e43b29bac5510b0215d446793158a3a16ca980c7e70f6a1fac3e6935f064206041cd4fb9861e0c447dc52c38dce4c5291dc33b1c290d6e18783130c1a0d6a7d2c1ad1f4948a618883130ff249c432e8da4a20306b4880504f8dc2537c827925aa43b39d47908f03020a387290ac277050d47c6370842f05f21e143f79400a3c301ac00388ef24d6414c4b451d38b2a4f128e7c2ad0eed46fe3f38494a2fb148482947fba2b6381c2178c8b0a3a1fea8b8d1c5000d456e18783130c1a183cade50d785b6435a897c3af121d23d6187831311ea3474499485d861e0c4c42e51058dce10bc18783130c7648ec1adc60f06b543b628e88fc9f9b0c3c18988d71a3a23827e0c30f0626183430795b09f7f10bc2614fbd828656124a7c94f1a3a23e27c4d3fd0fd1396619d86389cab43e4003491587b63e221eac3d51c69236e37786e312c910be72a8425122a10bc46d8e58885f109c217894a9cb324fc21a8954922b39542128e59085a24527dcc0c5074d3956aca89469c6f178c32a4e0785ca0bac03588e89be724dc19091849b4b25648c1890c99371bb42db4c8b8b16163449b8fcb11d124be241888c925b22344868927836243d2491c1b102ce24860c9812c92370bf400349199f96237a48ad595127d240e2c6893891e71974371869091b70c3c1898fc08eb31d648d848c58116326a441c88d22b621ba432c1990db5212e26d9374904f1874151480f80d6237a404d26b000d130e186830f1e26130c00b84af096e003c03383af0a591db6186830f06263ddc19d8fb907c63f32159c2e905ca0aca39bc62919151c3e26d92c28c230c341878f128a334c1c00344f98dc24e3a26ec8af0642229a166c27705460a8436482cc89870c341879446888716342c5893b1f9623b21ecc6c90d7e194a1dcc30d062638dc7cb8e5507ca3ef21cfc6c90d410e7628885c686b7240468e8956864b08fc2c9432385d20bac46b41f78dea001a087c58b2855001e0fb892f2b3a01ac46d8323122a02fc2ca8923021e220c0d495a7090e001c175830f062604ec23384970fce1ed48c2870f0642043448d83af0846249c30d95a086470eac003410f800e0ee40fb892f000e043c84a8902821f01ac46d80bf0b2a07dc4978923000e0ebcae489270aa2160437588c5042a13e412f4007800e248a06ad513074d001e0fb892f021e473c49080d5010a01ac003892711b6219405b801b097a06b498880d908ce1c6c441905d015a41dc11688c5042a0c8a087c0d5010a001c493886500d6236c2309311124503564918007124e219403588db021e118498881f7125e035423e892081ab21940358007124e06b446d858d08c23d0406a86eb216a46fc0fb92d10992345c3f3905d053213dc83b85370fa624bc4258303090640e44418661104d0c8e8ec8902821f21940d6806b11b6001c493858d295e1544ad3919081ab21940d68007124e1bac03588db0b1a02dc23090b525a24c9c3f68ff30686036a003c06b11b6219405b81f7125e0bac4258303061e0c4c2d586f30c2215d448c83d908c2120c23e88831242248c0d2813b0912130c1d489152b521fac3f387ed0fde1ed43878ff3073e0e740868323064a0c841ad83591236124468e842311e6181c36486d10eda043c49686e70ffa198422180d501160224462800710121cdc12d849f0a3217b418b81cd09b90356186831301aa0cf46f944c387160f6648c81f7125e15d4308806b11b6219405b82eb061e0c4c8e794af1242248c1d48489035a118c48a83d92b4e220c24b813b0fce1ed438791d7073e0434190940487b3021443281f7125e01ac46d801b097a02b411688c523b2463410a890283ef0f6449181f71106118423295b687b3248c37083d910ca06b424d87e71232203c26148a58462095a407c92310ca06b403588db0dc2121c70382eb062618443fc83a90c0e369448a880f125a4f14ad544c392460f64432806b11b6246449391d311490f661ec855112461b842438e0700d6236c175830d06263efc1d789270b1a130c1d589152b4e125489387e70ffa1ed46d2912f2b59432e0d6921d09353efe0fb80a311050f660fb8fbf07b234844934fbf8c220f6449389230dc2121c0fb88831c0e01ac46d82eb0626118423f892112323efcada868d125a178c86587e70fa61fe4ad586f700d61854a9688f3120609dc87650cb88c2248c37083d9124e126c0d683af10c93efe48c84610c22248c37084871c0e01ac46d82eb107a20cc3f787f9092a181c407c425084e4eb448d43d992463efc230806b11b6163437081f71106381c23f8921123216d47a092e9102e203c0b9877b10160f627dfc92303ee220c7b7892108ca)))) (q (q (q (ReplayFast.packedGroup 6 0x3ac4498133064a0d6c4a682e70dce118c0c187e70fe61fe40b1878700d60ee6156878882c7058c47741838dce23fa099c3110626196c334900112bd03ae25f84af021a1814192842f06220c4c075894d0266259437381a909321f9c3f987870306196c334895f08be064c3168007077256fc200843c8c5b0c9408680eb12ca06a421786e7129a04cc24c87e70fe61e1c0c1865b06220c4c334895f08be064c0c4830f05a61e241568901025a347421e41838dce121c1ad82e70ff2058c477806b05a61e2415888be82c716542c6893d075225a2099c47112c903ae0a991f50c5a03ac0d4894681d703acae1862d1262110c19286dd02c6237c03581830c5a0c9436e842f0fe604ca0c1c2db2a3d058e32f82e7085e16543fe87ef026712644a340eb8c5a110c16d83250dba197c09c82e706063f2c1d583a911be21a44a481a5016e163433181830d7a4edc39887630ef217a40b190d720ee09848d8806d005203ac10b81332395198e2179021128d18b625f84af021a1814192830d05b617ac1898e2e821b544408645158a3a402a289c30d062216047da44f58b1a402a221c325061e0c4c42e410d864a10bc08686f30886256437384f5098623242bb83af10da06b424e87eb104a202419289590dce10bc1878313289e10f43688d1d0b8e4f0c47c44f58dce0ea449a84f5075e21b227ac42f24b61f9c3f9905d0f0e536c035942d11c5110e08682b9003a005c00d83a9075e110c035800701a20bb487c8fbf02a210f40dc87c0888713d41d7886f0aea1bcc192842f061a0c3c18883130356110c1c9892f05a6130c21e944f1a3a1b4447d839d05ed110e2ba838b0de610bc26184430d4913d627a8851110e119c0fb82d323c513d62ba84f509063eb47df44f588c60c9481f86e7075215d433484890de60b9c217830f062621c47e088851112347443f84f500d621f42ca873289eb1b9c7c387eb0fce20943fc93a90b0a0e72086c325085e0c3c18995b3021a25244b0895b207e118c4a98d1d11fa12543f5882503ee183c21782ad26b218ec16882d30bc6233ca4b888e821b56cc33f82e7064a10bc181810d1282214c4ac84f5090e18b449a8fcb0756238c436858d035a53347d28fd10fce464428985150ff2198c33390388c5b121c27a82e70b1618b43fc86630cce2154445887183ee10bc72348558b16214c33f8e55085e50043f987870fda204c0d783031fce46442db82d10a26145481c462d885e1f9c7e194011caa222a086d5b305ce0c942448669021a456c64587f9101a18b2332c3b5272118b66459428821b56cc192842f021a18b41d586650b16163449888dd207e118c03588f5055a4bba332d5b3064a0c3c189866510aa2176306860f2b192156173842f25c6221c428c48322e51996ad9866909120b9c2178463092a19943f347338ff246fa316c66909120b9c1928869207e118c42e860f0b6a1fe43f395b88b6b162c2c688671f96216a086c13d0cd212241738325085e06b4a6687e7021a183498185b4821b10bca6687e709120c941878313021a24fc68e88f70c1e16d63fc858b0b1a2464498410d885e53343f387d3035a122433f8463089611241dd810d10a216d430787f90b1616344998fcb11c116d621794cd0fda204c3f381ad060622443fc85b525a2182c29a85150c5a40e4a978fa500d63f32086c42f299a1fcc3f381ad061e0c4c42a88910ff2181c211810d0e6602dc05c88709123162c2c6887191ea3f2c7e64855885e53343f58825275e07da3e7c58b0b2a23aa27ac30f06261834307894e88870c3c1899590864b258c24389550fce0c94ad98967088638c427a86658ff2181c330c42f061e0c4c45e44f592aa1fb44098ff30fce1ed44b1894b11a62574231832512ce110c42a83030cba199433087cf1f9601ac49d889110e250848d29139261a4b4412384f5099240e2448c7cf00d6234c4ae8669122219744b589550fe61e1c1928967097e12bc25e84b7212a224493195c711991f3e469895d0cd22444332865d12aa1fb440987e70f6a41744b1894b08c60c944b384432b66215421788ed1eea001c0d7909b193646442648e3d10e20eac49d87cf1ffa4b5a7bac8ed11a6257433489110cba25ac4aa832512ce56cc4b188551c7a41cc4384e3d885e0c0c0d68fa5242538c617282eb00d623b24aac9631296234c4ae8463064a56cc47fc42f0929234e469959b1121234e4a589632a2225ac18983112306244432f82e7064a259c22195b3090e10bc1878fc30fce1fe430388bda89e130a192c96312962154217830306220c4c2d588bd23065444488896b0dc2234c23f889103523f0c16d81390fce47ac9c78775064a4672469c963117a54444b5894b08de12fc257860506260c44217830f08ae56447c848bd875224ec469806b11da1654175895d11fe25ac32e89630dc222f44a58463085e12fc25786051f22121c1878313092a513cadd87e691a723fc4b58963085e2554469904f075e21c24aac96312962574231842f1f0e1fa439688ff12d622f418683110af20e4c04280ad11220b8497e48ff917a258c4a5895d08c60ea449d842f061a0c442ba8393075e021471e8870917b257447f8483112207dc4b1894b08c60ea449d81a912aa1fb47f983af10e202e48ab88bc92ab258c217849691ff258c4a5895d08c6) (ReplayFast.packedGroup 6 0xea423080f103ee01ac35084610bc60e7417bc1a7064a1ba421784bf095e12f425b863910561fbc17388fb11960b7417b40f180d60c94217926b000e3ab42f180f110561fbc39082e7126e21bc05c9157116103c619280070dd210bc1ce863881ab0c3c189811b08461b24360806b01aa15d435240d5861e0c4c08d84230da21b0418883b11f9603541d3819501e20c0600e8325085e2434487885f07362362078c3b11f9601ac00d84bd21261a942c0822c80d70c8c4b2832301e20074188831300d611a46d2406b860203c419285eb0dba0c8c1ac848d003a10bc1888313121a381c8ad918312b2197434888391066209491493b30b2a23a403582b111610c067df8323003a12fc25784bd096e0c0400382e105be223446580ad12590c06189830f03720c04360944e86470c3c18985ed06450e661008e0a86b709dc8bb4323885e0c9407883c508de0b9c3f58825003a0c8c1ad88f0864710bc19280f1078a11bc17387eb104a0c8c1adc60f07324eca191c3130622460c217832501e20f1423782e70fd2202c1ad86e711f21974a7086910aa20c8c03582e105be21fc46080ad21a10c8e19286e7078a03c4217846f05ce19747df87ef06b2123418783130646235c2ca8e330ff90f161ad8325085e03c41898311003a244c8c1895f08c60b9c3f58825220a0c3c1cc89011a3a0f121ccc2ad12350d6e217832501e217ac1898311003a244c8c1895f08c60b9c3f68813097e12bc302830d061e0e641d78873078a3474480835b0c6638b21e2c35901e212fc2578605085e0c34187831312ae10f41908f7686b70d6c9fa86e7055a47821ccc42f064a03c41898311003a244c8c1895f08c60b9c3f387b50fd620943e686e706b20e5418789690762162c7c989570cc23474360923512024ebc003435981e20c941ac85eb127a0f144b24359803a0c94188831306b20e644868e0722b625941d491830dba25844ac8c8b0a3a122432e900a87330d6407884bf095e1814192842f061a1b9c1e2846f05ce1fac41283a907324c943b68f96878b3f2c192842f11de0eac1d4887312d20e6e28e8fd087330c94217830f06220c4ca27843d0c0e1b043688d1d0c724ecc1d390ed055a0634180800686b303c400e8325085e0c44189893d120a24dc36e9183090e11bc17389350fd61f9c3f487ef0cba1f3441287d3101653841ac88f50c1a0ed41cbc40902f6442a1acc6dd085e0ba430786390ffa4ecc2d682ad101224e2078c01d064a0c441898443120e25348c186dd1282122432e863b01e224c47e583a911be25242c6851481e3253418884bf095e18141868359110e45cc1cb80f11f0a3da41c486871f0503c61cb842f064a25341898311003a241c8c18941128e119417387e70f6a1f4c8a9817d0736197422280f109121b74221863b0ff216442c787eb104a213c18183990bd2179439a87c326020f121ccc325129a1b74221842f1cb10e5e4a38359110e10bc192894d06260c4400e89072306250423282e709121b743f3865d088618ec3fc859511be01ac8b9858b129216442c787e91016213c25f84af0c0a0c0c18783970732199c3318e43064a1b7442783030bd217943fa878b06364cdc0139373075e21a2333c30d061e3dfc7b383890d0e3df2331c65d0dba00c433188f30d1a0b7c2ad46638bd2179487e435986260c4400e8907230625042448325129a1b74217894708ca0b9c3f3865d088618ec3fc87e90e5a1f4c25f84af0c0a054c84c848506b118ee17282eb101d0d661898311003a241c8c1894106b21194427832506060c341878591072e16547bc8fb111be17a42f2806b0fea509c316c78b20510ee67e5866305d6237a173c6e70929060e3388eac827b183c156863a8267050cac7410d845a4762075c30f0626242468e88f0803b007407583250266223444387791235007609981831ede00744a3895908d204f200ec18301d6562c19281330dba197c25f84af021a181415c842f003a006c25e85eb08de1de4316806b050608c479e8ec70576199a0c1c461064a04cc36e865f05ce10bc31681830886251c47b84870771060e230847f03060c94099830f062604f439986070ed11cce2308789090e1b7432f82e7085e1cca3c4c779000e01ac1878311062616143c487fb074e066c21186c121e11fee3e7890311b91e263bc91708ccf1a44333883c8ef3197c0d7957c827b04cc19285eb0cbe12fc257810d0c0a0c34187915b12b2122409e87790892454c3c48961075224dc3fd83971efe0f9472147fb8dba197c17387f910664e7c8b847898bd61b743fd4779a2b61b7432f82e70fa61dec41987fd273e322c003926b12c11cc633287cb2a590ee633189310cce1e143fe859511be01ac16a83b88ccf1fbc24a4663885e3f2c1d583a911be21a44a494cd0b1a43ea316c30f062617b668e8183885e058e21e84c2826703ac0868325061e0c4c4a68893026634744ab8965207e566c4af4133821a2594316810d120203ac4498133064a0d6c4a682e7090e1b9c331895f027a118c0c187e70fa61fe48b284490bda24f47e581628bdb0eec29c846303061fac412885706060c3418785950b1616441cb88ef12d201ac16882ad11aa44142bc85ed07c640e47be462d821a03ac449959b0c59198e08680eb2b36224a316c10d12ca04344af84891202)) (q (ReplayFast.packedGroup 6 0x58c28894010fda204c00d8fb9018a06cc2c285b71292373444791831c8e243a00dc42f123606bc1ac941702c60b9c00e83132aa20c4400d8dcd23065444acd8a1e803710bc192830d061e0d6448d86ef28021fb44098ff3035e49542888163064e0c0c7e58487003612f418883130b6e16cc35c86b50b0a16342da855107720e9c1da80b111c603648c1808511490d6618183ab001e005c033432786063f2c48d86ef05ce00741899551085e254c47094010b1a1fb440983268607246c37782e7085e0074189955128021fb4409830312a624cc2c583278b6e1484457430385ce0d6449c842f12361bbca0087ed10260c0c2a88453114d0c0e1ac832512620b9c1d880a5073a0c9c4268303061a0c4418983ff1bc637946ef8deb076a0edc18b85350e1a0d721ffc30d05ce10bc192823307620294188839308c2034c498891b0dde50043f68813035e505c2018efd1e0e3eac29a902b0f2e00a4401880107fd100e192823312620b9c1d880d3073a24e425784b706220cec18c85b3205614b478e439d861a0c3c1898efb1e1a0f9470b4359885e246c0d782e70dde0c94119830d061e0c44189832123a63c2c77d8f0d0762034c0528de100de00b404687130e321c5c80387970f2a1d040e08c971d6e39b41268f150eca0ed41b142e7803a1bdc217832509860c4caa8891b061a0c3c1d7857907520d644a88947126e21bc19080b903563bec786840307c60b9c78b864d21ed0d6600e86f70626554421784c31236005c00781af0dde50043f68ff3073a110c20180b70172213449988dd21ee14443268067114e01841ac444392361bbc0d7801d0dee0c4caa8842f09860c34187886b10ce474c190885b1df63c3487b83e30c9a3c5a201c01d0626554421784c3061a0c3c06d805900c249540b1864d09ba3c5c1f18efa873b246c49888690172455c456439b8b8249521acc30d061e48cc0b1842f123606bca0b86ef064a08cc18183110f4a36448268d9d064e14d434392f2864b0e741ac839b064a246c00e8017003612f400788b111b60aac47d90e32a82046413b90e5045e44ec033886f213a0184441439d86b20c9448d801d002e006c25e830d001e0c3c18995511162254415588fb0bfe1874aa0909721ca251c1178fcb227624dc033886f064201846d48db907c636c21cdc4bf095e12f425b88ca86b3439c00e83590bfe0a321acc91b035e00742178359073622fc155941712020b4408c957912250e6e8f8891a86b3246c00e842f1136231c46a82ab08de230484d81192af20b5446143259236007425f84af097a12dc29683591136232c15583251182187408c95790266230c16a88d486b312bc25e83590736160c1ce896487370e6c25784b70a5a246c21784030dde0c9416e82d1073a1544a0087ed1026110c84a890f08a6227a221c87508a6223a1cec39b064a12bc25b852d21ce0e72201c91b003a22c415588fb078b1874099439dab4a03844214359895e246c25e867f05be160c1928358873712bc25b852d002e0c34007830f2b5d0d6648d86e3095e12dc29682e5003a0c3c18988b112c255442908c8b0aae25447e285b11abe3ecc406840324510c9648d8323885e5062180c14303620bde722958e85cf246c217871b1fe61ed43f6925d12a237cc47441f7874e0ec20b1c30d061e0c4c6c98f0d067a3bfa099c6f1282504369bf8d7e81e31dc439d40eb9fea1f6a06ac61d054d01ae3708498803b0354078801d064a0ebcad989610a3a322c0358325085e0c3c18990730986001c21e8c9b1a3a20449f488fa803b00741d5806b064a10bc373810d110a24c47e187ed102604cc1d7893901d6147483995c7000e1fec64d413380d60c942a88575262a24e2086c06b026615d49928611061e0c4ca27806b0266007437a830f062610f468e86c10c0e01ac2ba83250dce19c4217800728021fac412810d0bc60e24351410d885e0432099c3250dce01ac00e8671085e0c341878313075e03ac83995c7014a130c00387cf087a513c8938d1d0c0e1b0441586a10bc604369d6810d0c7103ae1d783250dce01ac00e8671085e0c3c1898fbf087a513c68e86070d8203ac23082e70fd6209437a80070d42058c2f193ad05ee043615690ec81d74744035401d875601aca88801d064a10bc48688811216241496187eb0fce1f3441287b503ee44bc00e890d064a1b9c217858b275e3e4c07540f181aa01ac00e8325085e0c4424083ab212a57241d78907121a242c48789050aa256cc23193830a3a162c9a540d581aa03c4035801d0906144c09988c281e308cc0a9806b09063484035801b097a0ec47e5810d0601035606a885901e20e244468325085e4e543f58825061e0c4c45e81638da21b04035801d110219c4192888d0dce3f0421786a10bc618e4288851d0b8e223a078c88d10b20c9421793950fda204c035830f062603c4261937523ae513a078c88d10b20c9421793950fda204c035801b061a003c1888233015e0e4c2a88575262a223a06ac42f02c601ac192842f061e0c441898d1d0236108c30386c10da21b2406a846101e256cc1c483b1074e02c40c686a10bc61bd4095800700b2069c19190ed055a4bbc8a3886e864756cc192842f0c7231ec41582ad0fde23ec9c188fc81e3035418783130236108c36486d10d82181c68e806b0aea) (ReplayFast.packedGroup 6 0xfec632419f99c623d418290af033e1244369848f09260fec1f18c57184231ac48092db21460f340e182a5097603a400c839d06e6312c6348043052201bc13a490b8092457a484d1e5050523d647a8cbc920f4a1c9724905896a12b42964903885a2f82480c491091e314a47fc58b25a923f62e582912676403c95f48fb8562288247cc19907163342081c157020523de0cc838919a123d60cc838319a123ce26692bc91e31e2c99b48ed803208ba474c0e905050f1e3cb87bd24fd00161b18005078d238e28e852113c91a8e266803106350666351819911d212442ff843c8d9b33ac42541998d9a23b40cc88e3199506663668199091e2f9a477c2b1255523b635185ff11d11b3636683e118a11b3635192cb11da1b3468d48eda5ce1a8a366c3f718d51a8e36286cd08c223a4351869e91d3066447488ed25b923a6247816311d2118c2348a4c91d3123c0b18a4708de2912351c6a311de0fe447448ef98f20fdc1c28d308d47066423086cd0d8a23b435192dc91db066424788ed147228ea476c48f08e611b45f148eb8172162c2ab90a891d331e41ef83f518d64b7c63048e3892210e4470c43117b906460c8819f0259237e32690c2833311840cc958e91bb1fb47f988ae91b7004403348d98172470246bc6d10d86168c2cf88d59192194a469c6152721233e16a9358919b16048de48cb8ad215ec42f48c98c0217e426248c796762e84555953716c522963c188130dbe163445285b69187022c90f48c180b204ba45fc66f26cd13760e581c709b922f67288fd91c7122c60d894b4915f06b406c48ad8dd616da453c0b7111922960d680b70f0a1fbc39094cd0696036a44fc72d29c515360299318810302042a6822c913b06c485881669137033400f489385ba478a448c1ad280d21f643e82251a4e1312091c0a70132048a447c13b0352112a446c1ad2205222e29481e10ce60542444ca05142628940498a28910f171c442c6d10d861942441c503038e1384324901b29ca152c26248818a0614b2282c505297d120624080c4800f001c74345fd800e17f243fc00727bd21f600393fe90eb001cac44873800e480a438c0072a8919ce003867290df001ca87486d800e39320a4c007029121ae0038e5290d3001ca594867800e476a3aec0070eb9219600394d090bf001ca6b485d800e461a42dc00729e5216600394ec90af001c8bf4855800e51aa429c00727f52146003944a909f001ca26484d800e4f6a40cc007248d203e0039312901b001c8fc4809800e499209fc007027d1fee00391f28ff3001c92447db800e42223e7c00721d51f2e00390be8f87001c80c4789800e41a23b8c00720b11db60038ff08ed3001c7f74123800e048a00fc007003d131600384c48e0f147493442758e0e09d23afc51f298d1cee0cb88648c7706a431d44f9835213e2257c6e3095d0ee616c83b88e6b1b8cab647338b1a326a398c60f27891ca60d7952e8e1b06aca7746938172455a347d2511af516d62168092898313042da468d8dde50022eec5dd1eb9199e337939a83c7135c0f14131899e53fa08bc117026119960d594228cc71bbc9cc4661800e4f3c874463b8dc247aa308c42d23a517b62ea929e8b6b188482145b18dd24ea2086c10d1cbe399c0ff8d728b2b11948a9455989a615622c8cdd5046a372a007c6eb001d163e0e281c703f914668a1905f04c1079615e81e5057d14560e581c7104d144e7fa9332896312c410bc4b90a59079610b81e489bb42f444e44c38236531225fc6e329bd12f605c9146896f11cc8f144af85aa5182240c7cb108d110e30a8730885f11fc9d044038b024f621ffc6df0aae1a3a1dcc6df0d250ede0e581c921890eb621994d881d703ac92e439d8a0642921aec40d23dd0d6601884d70e510c9e2a592f4864b191432586da864716f42e194e4862755c43ad43119ce60f6c738430f89b6133473b430d8c32143a181c03900cd078600386750cf253b20d3c4fb28d9058e235847508e22ffa00ed4151d51006e0d481a7034a26da00bc19b0259001e00b80070b56006c257830d096e0c4c29688b1128e14847a58f5b07ca38aa00bc3111235003e0d691b2800f0c9c191830f002e058c0078007064a005c25b81f5075a437400e831111f5007618181e100390c0e18888e8803b0c44474801b003a0c4c49b91130ebe1dbc92c9592800f001c00b800f064a0c0c00e4327803a14641888960864b019c00d8d888647007445885190623006c21782e6861f0c3c02c801b061a5092181c6f724690b9e377941c82c710bc48d81630986005c00782e7075e019a173c01d2a8243942ce86f70c3a046448d82f12162427485786db0b3a007437b801b097e12f418683132af20b9c716864d0bfe19f4969920085cf006c2178947110e241c1698d748367046484e4163861e0c4c68e801b085e12bc18684b702c606cc2968f508367006c00e830d061e0c4c4a48dcd1c5a3d3c7a2864d06763d6a0b1c01d06220c4c8c1890f12c20c8c16a82d312d2382444740c58c2a199200dc01b003a0b9c4b08c8b12361bb44a383132aa2254425784b7018a16dc0b18959076a14b4791416390321e1c173896112360c441899183121a41fcacd888c818b0b9c00d89610a4222c200dc2e7003a10bc19283132aa2246c186830f06221bbc181835924aa))) (q (q (ReplayFast.packedGroup 6 0x10842624e438b3a522a4ebc9e513ae0ab44ed4a4788c6291a28cc4a909664f2c0ee40bf817e146271fc4a9096a18121b9c07f02920dca5c2c6d10eb5288e3b4812c9433152c1154307970a288c50c82d91465069e18381a69c7b152c13a4e399daa399c1218ee49c6b191c37b81c909e21c242ae854b261138ce37b88750f72171c3288e318b2e2322717cc2719b2091463e4e2b86620ccc25492ae9aef3a2c1058d7695132a2455282ad159938261a48d9a9c0f3bd46c583491dd137ce7588ee5047a3b526f2cddb1dca091c76a4de39fae50dc8464dd7a8723c1a445c88b246650e419e9458818f031c1154a2385a20b7c5114b8585ba0b8c16b8b849b9f1bcc3504591995608f466c42419dea362c1a18eea846b32ac11a8c7c847748ac2c88241047639823b5c2330ed6373a421c8431cd237741228ef69bab387c91d8e169b9f32ac9168c269b9b00c46fd4db998ee0a926d8cc7722ed3696998928c9b274cc409748dfa1621d2446f454f8a9e13126bfc07d045d300e27290608c7f1b9431f46dd8dce1b746014855813e025c42a407980f20e9a46fc50311bd35ee36886c30ca535d6177827519370c6464d4d618aca312a30fc6f30c3e09d26a5c6f320f134f623994029a6b14fc2c14d318de6171a3e7c50f0989187e28283370c3e1f3a690d02d23dd346e2ec9008910f1bdc443408d811a0cda41bc60f106d040626781009a0731dc13a4ceb91921942671c04d03e921a6008886899bb1bc43c44cd78b3a4f3c17986f710be09d2668c4a303e9332e1fb8918997b24641fd8f9c993719d42624869801221a2311d1cd0c461312645c46308de2f02640c0f5201131ee5f68bf508e628fa525ca5308de292a63cc505066931de31286210989318611784bb050515262a482748a87150c262488389ca4f3c86090d90a06220c37b861d0f12318414487090a9619cc635c5df0cf931a61d4833498cb24fc1364c61a79e1dc461544198b421f6c9a8822e80a7014c20c441586664d1420a90410341315e51782d71701314e0d8816682134b640844c518dee2324625c85f0ca1310e61586c90265310603a80ae986f06540c6816697c34f3c379884f0b8d2d8e5f08b62985f077c64f86d3053e14fc2624c2b8bfe308e37886a090d3004c4344c21832a06340b54be78d921afc3284b7196e20b7c16e8a4097c30b7c9c04b71975e0b8c5134b6392ea0b8c4de4b3b809653ac98d4a39a67e0b7416f89e6945306c43e04a1f8ed224324c7c69911e525ae1d4833092d323244424967a5521954273885e92cb04a409381a092c709f400f496190ce0682203ca71152e184454d44058d0a1a2c77c417b8fd61f9c3e687d3080a101c359817b08911a7e3b8869e92bf0bbc13e88f5003d25763b4903492b749f414649599322263c156899892af533c8e1853092ab19cc22b444188824a3a4a9c0d5054e13fc29549518d9e1172445cfd51e29136626c9296894f490c77241bf9db23a4c77281bf09f63b9c2538ee0802b004c00a80110a4e222a22ac4550a920dca3fbd5410a5e13fc3ad47259bae0bea002cc9f037e33646618ccd19be0014663470985de078413a44a79db6001476e43c781de056401483c70e4a0422220c5b907a500162688535061211042e487f7094e1eb43848004810705241b78082929f398c6e7823f1d1d25365b894809297429cacc49498296251e0a3801e883310648f3494185a2506249fc18d231524f617881190341030606480c1076124ee96293f692731b9c0d680612ad524de0db80c3034121be4378640926b137ca4849338cc209ba498c02902b2409a497cdb3079d24b601b95469237186c21d86529233246448d8e4f07ea38d248dc3dd07be38fa48cce491cb50a7681692a2827f039406f811921c60684406811d053a04fc03e8150922701f40d049118cbe0b6ca98426584ca4f8a2e8c6050a9a17442e985bf0b8a09d22a6d45d0c090236046854c910702344414505811a1412191c08d06450c9604683248a7f023429f4451811a1142487c08d2ae924360469582853b023414e455d811a1572309c08d0c250476046811c92030234a1748f9811a3e6a47bc08d297923d604693d48bb302342ec48f3811a539246fc08d1fb51e3604691248f130234a7846db811a4caa32cc08d0cb11b4e04691c68d8b023491840f5811a03d22f8c08d2391156e04690ce82e302340b844a3811a4282249c08d200912460468788891f023480d4319811a411a13ac08d0db5068604681a08387217c329419f811a071c34a86990ad2428426241918fc211da046c19111ee23e4857808d04664cc46408c2b048a33720c8c1910926124485792c911ea1b143698c5119ae00c419d90c30ca24b2c69a83e501de308c479419987f6128a046c1910332334446f819f11ee02340e183771a95070e0c888df19c623d40cf88f90322237c24888f7011a070c3b287910ffe134c13a84a50be218a421e427591ea067c47c819111be23dc04681c30eca1e3c402819919a220041bb8d02838706646688377186d023647c81c30a6a02346108c4311ea40a43c78805100230ba046c8f526ae02320e1c8f911ea310463b8d61011a1e34814408d91ea01bc016819919a2124c04680d307620e242d5855b19b9067e0c890af11be23e42498491259223d418c819f1a7a) (ReplayFast.packedGroup 6 0x29722a7c6c90c2e153a813d55913150236280808ca043445c8af501b8b4e1aa406794b08b27164c49b501994ca299c52e89d329f2297a6e9c6db0989368663b82a68a1336cc19893230a120a9a6bbc5a71ba531a61d780bd18d110766d08d77040e10726e9c0cf04dd358e8db84c48407080c6b1820b03fe374a807c5032a8540167838ee9048e377a801cd671191138e27188809ecb04842e64ded89de41826e8c4cd09a63d926b3c5470a96123a101cded1ace080c6e8500198561b24a8a45f581e60a0a2f7c2c302a112862fa84a10bdd36f6232925f111a1f9c0be87d3221510761028dbc883747bc028d0230ea2106c20e850b00a13ff630d92a89fe3155c2d94fef8b1a46427edc4e329213f664f38a511fb6147c48a4f9994762ea41698b869b8f508c17d93ab1801291e0b1846f148d24566e38b8305b62f3245ed3f1128e0b221eacfd9117a0fb41ea48bd9fb2245445e4a4f8976293a746cf99190e3a327cbd24115893a167428f97175e0b6c5bc4fe7979611945de4fdb93ce294428f8a208a9315243024fd785b23912742cf9705c20b4c5c64e039c063a123e7c7db04de088463b87ce89032d745dd8bb309022dfa503c58d0b16281a7eacb7116162bc417089f29eef1bac36f8bee9b8f28845184d039b8e075a665c6990d2a340a62bc1931eed2aee0a4845e81e703cc55d4b919722315ca394cbd8b32143a48cccbd12320fe466546c78daa1b1c3284f899f123f522c1c4e70a7e1a542c14fcf83d60c327c7c26b26993e1637886509ea74d8c7e78f848b533b7c76b83f11c2115262d488f2855315142a4428185020aa26e2cf8f006200b46e24f4b8fb63d5a7a1cf431e960ce47a94f43867e0d147a14dc78066371a7c4c5231f122f227eacf8915413f3e9b1931707ee3f3a768c6b5232d340e1788d029d233a447828f391c3e0d647684745989a32cc083c3fb020d13ee22783d083cf0b0c95982828087010c27d874503cd3cbe797820729353df61108f7c9f9b152c1924fcba22a42443544e91840238167488e971c0a0d647524fc5896612ac2964fc386723b626e3c02b005e371a7e0cef91c260fec7744fbf8cea4de41644fb99dce38441fd8ed69f6b3ba477883391dd53ece5468a9905aa2ad27d8ca99156a0b844ee4fad9f4e3a6c100949a9d37381474b83e51d353e9e76b8e1107ca3b72797ce6b1ce20f946fd43eb9e5e0fac78083f51e51241e03789069f3b3f1c4ee4f9b861a21fa1f5c3ef07d63c0a188c3111bf53e5e50d8a4105aa289a7c9c18f02cd293e256858291c73e4c4e9463791c6293c29189e28c6318dca0d8ee30c623b9a7c9ca6514d618ec52c4f918fb609b27c7cddf005238523fdd21b0ff53e26290851d15453e167d083f91f313e0e7f581769eff081ca38426ba4ee012493a80c304d53df60f584c483830704801929a9ef34f3c42e86210c4a215c3dc4f778316059a384c6f70e11067e2bd819e911f119c4474f75831a005a7a8c42d2251001e9e7800690d74f3c435413d8dd204f21acc3fb06b11c1e372870690e749b443947c3a79e1f0a4a6c94d196919d633a8f5095032a0465a4f6f84964f2236ec6e50db924de0d490708bbf0bcc49b42c78bbe0b1a251d3cf098905de0ef84a2828f0f9c0bb40fd828e03f27b4c6e52065231616e88c48f8b1b943e247f9a7761fe2427d3cf109d3d9e2b993cf10ae1f2c2874f5fa05a07ac4684f5d9d4e2bea713c1b11eda2572712ce271c4a0f6c7a2454fa79e153a5adce9703f239aa477c8ef16b60abc5d64e2787ae0fc471348db8016236a39dc5bf0b8a1cea6dcd3e70dc22f323b6c2a527761db2150cdb9038e0a82665c3e119963e3a42ed3bb10b93926559948315312aee07b81a0929b327c0ff8c0c91ab253455d48718a4e1bdc43888d4955b094472492b09503327c0fc8c7c8b6b2ab45538a810b6a29ca470c8e117d93d6e37b86509c930b141434a1394620abc5094b239d2a080477a488996ee392444482db0dc206a4591861116f523e608d92090daa23e24f3cf5b13cd29f65458a7d055a2a4a7add3eb05c20b4c54a49e793ce518c4ed4f5184fe0b2a7a7cbef170e0b545d4454f8f96153a79ec75d1b9d3c3603e8230997b3e7465e90d51231240e219843912053c2e07a890e9dff1b847c4849a81cb039406f81a08c47188c13a48758dee21d231dc2db0c753b1e37986a49d0f3a1c57b4eb79b4e04b2569cadd15e254dc5694eb19cd2321c7744ea99e02321c7394ae585b62b92730ce61086610dc58b4ea793fa0b8458f4aed85a62bb2749c6711b9d3a3e1738b169d171f344694e87a72e2c626d3c64d051935f66be8da703fe3a9a6bec20b040235f273ec0f507a139b60a388089b4724f403f880895c7368c57d82ab15c5396e1778e5a9cc702ecab94da19cfa3d7c1048da0920f00ac483486590ca186409949698b2e16644b441f183be07c4251cc9f09453986584843916090b5e5bc82d7144d397e024916324ea12d4251893d1c9e052400f81470cf9396e4a489649cb3052422c4951832e25421e3c3e1078d395692989dc9ca751e4a3d4e5189ce1812163c2c701ee0a0a727c14d029619f2726c283050d39265d18b61177216d459b4e458dc244225b6c47108de279a092c627024a4eec9bb84c4929b253421c842d16da0aac5db48f991f2)) (q (ReplayFast.packedGroup 6 0x35b2053c3790d51026604c80a7003d1f0e88a94eb0f8652b41334281ab820a0255ace751e6208246cb42818f86099c0cd82810cc1281e28e85b3269e18fa283c58b0b1a2ddc50382e11679013605d81ef0a0e01341d34a898a3a532252ec6dd0dc21bac603489b8192226a50bc6c30a1d240e481843708522fea4ebc1571bed25ae7c181f29277447c56548c79caa2aba20fc11b083e1b0446348fba58a4fdc7df48ed8a3e16ca234ca4d08d22912470c37903ed231e36486d10c4522ae0d691a2915303e485b48658d921b4436a86228c2f240c47045cf9aee1d44354451392764a3a248c27706b61b2416543599cba434c72583e31c75080e2e78203260e0d642488865025e10ec2899541075e0e341d4889d0c2e381a445ca3b01162702357c54b058a23b430945138a26173e2bc84908a27080c1ac93cf0dee43fc24884eb1ac2080c1ac812f087625349e789690dee43fc24884eb0c8a14fc628830d075238aa248c203211a0d662df8203025e193429383590a52370c9e78edd0922191c11987090a26193421d928d0aba19ccac38d9e8a270ebc2d589dd115626144548aaf156a46b45464491840604bc326864708760d6493585290a4e173c9e7894d0b7e1c242ae86732b0e124476e848520e228747428a471b7607fc74f43598b82080c097864d0c8e10ec21285290a4e173c37b9541075e4f3c2df926b0e12144c833928d001a09d42488d1b0c2619cc837835908862a644c28aaf1f022a32289c5bf0a26080c097864d08761bdcaa093cf021a1abc3ae86a08d5f191c1d793cf0e1214a4293888b0aba38bc357488b884a19cc42184428a27080c097843b084a149c1d78085180616fc4b5926b021a38d4832888b14b625f45328a550a2649722e7c5cf28ed117e339845e8b9f080c097843b0a4e0ea41989424834f173c0d34203825e080c94681b1216224fc3e0843c8a33284c4eb44f991de3922101c2030aea14645f08202892f1ee43ad42038a3249ac27c83af142e15e43dc812f07521d6c2128c69040651f44eb8a89126e1fcc3c387e70f6a08cc92a91a7063e095c5b7821d2919080e1019255063e51fc50981a904ae41c447d815d043a125c3f687f31fe61e1c52e8d7d00c224e484588c694bb0ac415591a716e9288623a89e0942f1464097842524d613e41d793cf28ee285c2b8856507122d845718a21206642547888a88944300745094a178a3249aca3b84f90f721d6c5718a2114b9284e50982b10556285a63ccc791d0d425651c8ae2a0672b8c813808b13ad367e24289189b0326f423989749afb26f44ce8975135e006cab24c7998f22f1c1718a2c98f30b7c16e8a4c918706b44614a5d875e04bc4eb902720662a2421282e301163c42510cd810406091c6be44f9871a13e43798a5d0a324f3c42685c689f342c49358519025e109404283af14423dbca4a87b9059e1d6c63c88fb1512275c4f38a7d027213e4a3e4c799d5e279c6cf4a21927e49ac28c812f084a02141d790ff18d2405c3dc875b1512275ca3e9027034a24dc3f987870fda3fcc8d38a2098d31464a3b4a5da51a0ebc05e851914ba1bcc1d4949518f2495252ed26b025e10941d780850a320ea463487b90eb651dc52e8a8914723c464eb902728fa006c461817d09f131a628c90ff20c212a46349254944329c48d589828cd319a444746398dce4d4c37386388a3314649e78a211dbb425444e4a21825e28843ad84ff1db92dbe45185ab2af528869359099251a04bc2e28edd09fe140436d90a1051238fc34b866f1442275ca3e8e4908e241a2510ca2111de51fc788937108c60ac41558b6e9e23365c19e8f10a13304bc84c8edca143513c947867b27ed3b76297829b1c0b139414645198a324efc84e4adf95ee2c5c1568ade8e2336cc21e45198b8249ac76e893f202e1c4470284e50fee14bc57185191bc53816421828d15c613843fb4711875e02f42e083a90e220e2c042893f202e3b749358c03021a53a4702888b15c629743ad8d270fed3b7676e84e50a5e426628094249dbb04bc0868e671c223b5c0828edd284a10341d4952a8b6316c44f540578ed2015a47dc8fb20e12d8663b875a96af45e454d48fb922a23ec1578a1316ae2d8224fd361093d425605380991ac71da484e491388e24bba03dc07b122517c62f88d628ab302a404d876888db289c5d3846d175d11461fa86850ab1103e20784508887295c5358a5914be298c2218a60a11b4f3c7194865a79e2192844d0091c59185e51c8616907f1b8c41f467d858a19f22a7c6190a9d41e653282e714b5381697a808107250d665108e0503fe0d6277bcef91dee1a1477950719d2a07fc6c543599b3a361c1ac8d6e80d706b403550699b2e3c4419e8f02a0bf37a41a48d64a0b30d2475a407980e601e22acc5591069233e4c38983131a233c4c0504f930625b4170898ca08f13c471e930893b3275410a89d894bb29944be8a5d13a64884535503194b650645324559a06215624b1d0a712c60b2a821c2ad14d9370e9e787711d5917662ec83ca944336340ff8e9690e71674439491594422452571cae31b8541062908b1aa0731704298467d8a9619f2284d4eb0a1136a61a58da880a7014c1d3503394ca29a452d91cf14ad108608d920b084207d2801c1c920051abe1d4861794ca295c530897d0d5e) (q (ReplayFast.packedGroup 6 0x4a9c12b40d381be0eac05283af0a6208cc069895b2a521bf4283857f06f222240728c8f12a21b5c6498d5b120e350a444c1970a920a32283d3d90726095472d92a6880f28744448a510d1a14842839432812716d44f384070125225e7c485230a420aac5b94407a8f23e84a0c86eb080d0d8e037836290ab3e246008f16902b384c77783e51dd103c60788814829751d4a4e410f955e27745588f5f14e5025e04b806500c610940db80df021e0714998892d1b82077472d84a9095a052c21d93070d8e4a74640889720de3e444a088552821225e998806503ba4e9425481c521b6458c09f914490ab55042fa8e908297025c093843d029649dc1d58b408297052c04b810f266206ec674414b812e019408781dd0952071406f8127036e10f40a5927721b6458c5a0880d205a2adc88a414b9e8e06ec04b843d00ca043c0ee84ad00c6037c0e28e5b1b8224b49988127084a0ebc0a5906f081a32fc135c1b7101a39f20a5c4f912823004771410f875e043c6d38530821f025c06f812700ca018c0db810f08764c1c0a5826b038e49dc72d880d12021dac98384251f22256c7978fa68ed7296c52f8a6514c2296453181af260509ae06f842503fa225c52d8a5f13a6299472d94688297025c08780e1024e1dac0728855038e052c135813f0475215604b810f03fa038442a93cd024e03843b580e5260e10ec06f8425036e052c4068901128241bc5468b190712210a546c5ff0dad25065578a9912822a32087c097021e2f3c176927719d12f3e1d58bce99d30ebc3568f4715c63b8a5e7c097075e043c356843d024e2f3c5a0c0e501be2d025e7c3af03fa4062087c1bb0756025c03280e1024e1dac0728855087a037c0db83af021e2d060e394eb0296203413588ff9f2a40b2087c42503fa3d1c0878b4128224dac28c8a4721c211c454b8f8911fd2d063b58b3b082a08ea42ac3851085025ea1a843b26b60e1c04b8c031c55025e42a809726b521569ad924b1682225c42a4b41a6b60e1ca1a843b24aa314467484b325ea0e346eb945b069250ea553cf9f148d043e5578aa71566277455881a9021d2c66a5585ed29311b763a89254842f53ac92a409f8dba11c423789fe812f06dc1d78097013e21549be82168dbb2c6423a89f888db29dc5428a8f158a2b1c56189e10b1a183c36e85eb1cb902fe234924502c62d045f28bcf17c611b42c680be9f432b0c55090df13c53e7e23885189f2f19342984f9195ce31827a3cdb32a8210f22dac5b5155d3186582941915e101f603e80f305863182432c865084513267a384c91f4213447cf44c98992132c7d14f839c3e0d246b7480789a2201a715c3ab1c5649527c0d34124a93d7e0d48fee9a23119c8f44d05a3de4952674c3ab066131660168c9f099a316465a8519040229f41698f8898b334446748d0518b218cc0a341039c3e3c146f48f371e46040c77a4f5b836e04b2356d33d0d5a4102454c8a907253d368f7826f1aee4f82753c6c90d7e160a55bc2f1127a17be07985ee94a73a9c16f82dd14a517be03e85ee9553499c848822f0cee115a049ca77156e2a140498aa89803148c2908c009e2f0b9c7cb4e6d85de32dc7ec8cd48bbf068407981e684d749d4852826b0bbe12cc6bf414b829639b2788d3e514613bee370849c952b26d44db846513790b4616882df152934f669e93dc861f0c3c73584cf1e0908d611a8cb69d0f261c237898c84d3445c671826894af3e944c2483794b6295c4e98a6b106e29a2068c07301a1397e32f8fd69c8b0b8c7224e5d88ea4eda5eac487091612345ea4a2196da28845634dff9dd2384c1fb8ef287af0f5c6ff4a178d82285a0f6c1ed0ff1117e71f929308bd39567ba9116928f0b2467e894692ff25fc4c28987130626344c590270c1e06bc9604e4982720b0271ac85f1eb538be985828c92bf0e241bc845891bf242c46f45158a2a257a20cc1c9083123ae36f88ea83cf01f40f345a58b4a3f3a6efd3cf1f213776375917c90eb1b8ca6e476b8ed638ba25cc4b910e9115603f84548a8707242a14da3838e397a441d2a111051056025841483cb1acc0f24ceb8dd6484a09fc13f2a8130be0db8da291bf4a3446f495f8c3a33aa20cc41927a1072e0e5895e90fb072c61745d189c217421dbc3b710f92c8e5918ed4949f3d7c6d94a47a8fe51f2234d2b9148e11a23fac5870b121fd23ffcac108ce2b121ccc7ff09410d66716839906b1286e1688a1a800f529452780069b873f747a64dbb9eae4fba6cfc9ef13f227ec394896e90bb1abc13a462181f641ba090c4b50c4204820f4d21b03d21b4442e4c0198020b9c5e448658d8221924d6c1ad273925ee15882af134d25cea058973135a0b4c4bd4d8f85a628f2240c4811751211675d88451e350c0e0248302878f37747098eed1de60f1c777404d8ea21aa402648bd8cea22f40f684c49afb3c8470e83e71e69176ea0483a6808f176c0234d6d9cea1c3c7814d619e2e52ec6ce4c7ba0be377a36bc6d7118d31a6a238c69068e363a634cd8d06823bea628d4b70196033c1994c07a9423cc247bc6950d3223da02bc057003d2fee8c886b51c892db65b688c696ef06a424e4b75959a2b1423989e4949731ec525847108ea30123e1c7c30175237646e849496df52641f094a887ab0f54a4c8f1f07ba3c0259ec0270062) (ReplayFast.packedGroup 6 0x36da1b7cb5714fd0db655092ef15850c46a328f06856f3c246ce83491e71088e373822285673824783426b8a9608b2111c6eb163506ee5298bcd05c628c20dbce851de5069e7478afa82934ed457c413f87161a9a08ec4111901045634484051e75039e79986871e69037e369867d04e9028e7c18e1480ff2b9457e40658a6e3ae2031c07f0146037c032806300fe06dc43540df81be4d6a072c6c30d961a8206fc0a300fd030e08a812c81073894714407f80fe020c0ce8f5a810701fc0db83af0186019407080df01ca144493d8531120a3f1425889570c52039c640808320ce04fc27086430c9222049e38b611bbe09d432d8583023a371418885a91d3605d40fc94410e7e1dcc15982b5056e0a544218a6114ce295424586ed09e904fe06180e501060194833828c823b210c08bcad314bd039e08d826b2ab9020e04180c3036e01fc03283af01ca12c451180191f8a241407080e709c222045b08e4d0207088c12840e7851a020e06180df036e01fc08b8065075e03942588a2312ae3f14482853124f603842728d6b11025244296885f0986545464080e7050a123c67e865b1c9e3fac6e2806901060dbc4af8213020604747428eeb06723ba208ec42908662e3c5fc8bb3244e290a081cf011d3a3c647668f0f1e3e386c79684d30a6a03b40d340fd9d0a3ed2073c3af01860394272888109623f145b081b700fe01945118019120a14c41ec894a81cb01fc0db9445018655a407280c300ca039c7fd84ed0519039e03f8f1281cb01fc069c03f1e25030e03f812e817f141419b40978ffe279204ac27d01f9024e2c08c4280ff034c06193070876025c1d7807f05e20bbc0718cb9012624143268cdf189a02544748198812b1d1466f409385de0bc417983ab01c210941d780bf0126100c04a40bfa4ee0bbc17886d505e604cc07240958d8e1b5493b86d907564b2428782ef05e20bcc0708425075e0254049858108fa1b3c0cb82f308b625448fd83cf06da4f5a04ac0950ada232204ac3ab01c2039c1c9830b04ad01fe06980c30756037c070812700ca018c04b81b7075e068403f93cf1cb6203405f927b120a3f1404a837307261214081811d027e1fec6b582548207539c9fe40bf836e030c21d80d301be049c04b807f279e203403281a107564b2407080bf020604742d287fb0d86168428a4103a79e0eac06f80e100ca06dc7c7821f0616202407981032a660a1a081c0e7072502fe1c2803f029217bc12a407f875e01fc25880c300fe0ebc7e2890501a6049c06f81b7034203840328063012e396c4068f0d04ae02562c0931f10fe3fac2ae407f812a163c1d580d301be0384093806500c6030c983843b0c5206dc1d78e5b101a240403f95410c3a077c8b184a909660c740998da3090a192c48c8e851b8a02fc7988f351e42387478184cd028d01fe061843b01a6037c093880d00ca018c72d8095075603849838097084a0ebc93a80e30206039c03f41038b0203962038b2280ff49d40db843b024e0684964806500c60e4c1b9807f08aa1514404832501e63a44a08409581a6037c0db80650186025c1d780e502064f3c0dd811d0ff620246b5931f012906ee069806500c6037c04b80c30c9a0ebc0db8f8f29ce087caa988531ad60a2a081c1b7018610ec06980df075e03944828c810c9a49ec1d588df2a8241bc2da40e5a79e034c061843b07564b2406f80e502063e3c80685a5110a1684464410381ca034c06f8127101a01940318e5b075603840619307012e06dc10f830b101203cc0a48103072616044f386d71de5052693e810f807e0a2a072c1b7018610ec06980df024e2034480806500c6396c0709307012e10941d780e5023a550430e8c2f22c612a4259831d0266368c242864b072624642a8810e81cb0eac1d780e502070e24073cc430909039621288cd0125038e01f895a81a7025c052935a81870eac21e811b036e030c1788f470a1240b468e81c711fe03ec42488092861030e0dd83af0a62025c05283ab087a030c06980e724ea07f401f81c501be0194031811b01ca0ddc1c4846d00ca018c1d7853124ea07f40e28e5b007e025c05281b708fa038c12b85df0d36040c65a889719a9040e298927503fa00fc78584152822225c08140e5875e025c05283ab087a030c07a853101ce49d40fe81db00ca018c06f81c51cb600fc07286fd1cda0eac1d78b231fb215247a940f58a62052c27c8ee281cf10f408d90c68187046c0db82f301ce030c9e7880d167623fc7c7821f101203d421186c10d921b44249955281a710f408d943501be034c14782f11cc6137440688fe81a750d406f806500c610f408d8097014a034c1c493d902920bb4839880d0909052604b80a5087a046ca1a806300ca034c1c493d906ee037c28381db11121214406814908be1b3c55d9291051122261d78531075610f408d9435012e018c03280d3070602941c493d901be396c21281b708fa038c12b85df0d36241c65a84f9148e146453e88891a1a30ec0ab8c70920f14c421284151e16504427c8a470a3229f408188899c8e3e222efc5310512177c9488381197231640814507a86a01940318097014a10f408d80d30712096a236c485101a1b3c55d840d197d034e0dd80df014a0ebc06981c5007e396c07289e71de6231c5b68cff08d9039601f85810726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf7c7a245bb9de63b3c15d8eba8b4316842dd46d3a02222f416646cf8dee194a363c02d25e119b60ad859f87ee00c4393457189ce167c47b43e987d20fdc1f88f2887d3386c1f48e1c87af0f5c70044bfa79e156211fc06f2511085679f811680d7118421280630cda01ac4e089c30dee3fa44d882df213501ae336843b084a01ac5ee8beb16ca4c1c5d486e305be51843c087cd22f60ea45e8406b88c219b4363842500d61fcc3c384bf042a534c5d5421588c2109403587f30f0e12fc3f68ff30d8e06c410a82d9260e15c411f42158dee1184212806b0fe61e1c25f87ed1fe61b1c0d88215047e3fa42b8ca9900c2035c04290f4847f4c1c5bc421588c2109403587f30f0e12fc3f68ff30fce1f4c3ba86e1035a1b1c21d8e5f260e11fc5d39167244a084c11f821506ae469446e8b2b172e02c42b846c788c21b1c3678a3b01160b8c82b8785097e4c1c5d446cf884a01ac3f487f30e5a1e1c25f86cf260e289a367c8c302fa538a363c42500c625dc4e082e321364c1c4d8466d88c219fc21d842500c6155c36786c707660f3c87186d312ee27040d492e90d6a19b2369c0630d9e10ec21286d514760b8c98386d28dab4e0c8c087eb146e3a2c50a46cf8d9e06c42128063249e1b4e36989c1283226c2369c55720d62ea489681ab1da11b3e2ab806305be4c1c4d88ba9283e148454c46c79eee11842128063090a1b1c9838b708d8f155c3638977138206a45fd46c78aae41ac51d81a5011623ac8b58bd12a462e1a350cd3d1a450b466938c7684f70b449a4412184f604820bdc427076a118c0bd8f868cfb477442045c98b924bda0ebd3cf0bfe3cf2048c6e7087201848c7402b89aa08dc01580910e7a075a336c4731c891986276803c873340a41cc87908c2f0e2412b4611840a04122fec5312182080a2f7c063294517a60fc92968bcb01243f244c18092019a10fc1c503b6076410f84c11ef9177e80f8002812301b47fc8715100a34ac04882db190502fe31180be8ba301bc99a91d5237516ee33691888b6b44f483b45b195160b9c5474123a79e048c62b40e581ca34c21cfc6c1073d16a60cb8f928b4b1a6c34b88f31ba50ca638083288ae33d3435444e9806a03843c643db8fbe0c6a0e9c02b252a074a029c19b00a508ee11d801d03a9052e17e857b0712018c27384df0caa052c27483db07d62fb44e28a3f175a53dc5fa43db89ce137c318414b80c6139c26f86550712052c274863107d62c220a5d08f0af615c427484e709be0e2432a863107d627145fa8bad17e212fc3c1881302963fc21ebc3db07e20f5a1edce8107b637f22cfc6f309c21a542b185bb131e374a2c7c0630b0700dca51454d827644822a4cee11c22376c76b8ec9105e3b9a0eac9f313f210cc09a89fb0a9a15244f5806312de06b40ea89ff1df61fcc3c387f113a51526031896f035a07544ff8efb0fe61e1c2c1858f13fa18742a4458f8b0627bc031896f035a07544ff8efb0fe61e1ca9c89d28b0704d493589fa83ab04d44fd81d50a9b49ac4f741d58a9a274c34682e70fce0ac43e981d513f915364e989eb0dea27bc15582e6826b04d42c189fd00c625bc0d693850fe61e1c4e995390dea27ba09ac9ff0b1e27ac2cf89f5272627b432f86eb00c625bc0d693850fe61e1c3138549037240b413882f10b0627f43f688130fce1dd44e991a311da147ca64854d13d21a1c4f880cf057a04d43e0459f93fe160c4fe806312de06b49c287eb104a1c1c2f585e50bd2160c4fe806312de06b49c287ed1fe61fac3d1887b10ee274c030942b01ae45643fa88f08b2f1e2c18d458f8b0627f4031896f035a4e144ff87eb104a27cc2f5813d05fa27ba2c1c06312de06b49c287f30f0e1f9c3e985ab0b0627ac98389ef1b3e0aac4e945838c3a0754983854883ab438c0ea8cdd0ce219bc4f989ed13ee4fdc23188472aa227d22a4c9ef00c625bc4ff84af06b627b2084c5cb01da04220eac58313fa075421c89f883ab27e40ea89fb0b3a27a42cd89f1075e25bc2c189fd0b0a1b44373925b25da1fac3f3882520ba1ed414c918524d6077c1a189ef0eb616c20eac58313fa16143689429102e1fbc3dd806312de15240ea930d13ea0c7c9048425299a27e22c1c9f910f2160c230859f13f6163c2cc85970d961b0c2fe94cb0ade16ec625459f80c625bc0d686c30b0a1b4443c859f13e610cc7f285110cae194421d885b13ea553c4f8459f8b06163e04f89f28b07018c4b786c30b0a1b4443c858313f64b44288955f0ca210ec4fa954f13e2168c2cf88c88b07160c377930713dd160e031896f0b3627c405c859d13d206b42c286d10c224c9c4fa831f27451536375912b1ed115264f8859b13f616144fc81ad285515161a1930c8a2b07cc10145138a261bac9c6451395861b94562421b8a6e086a284cac7151e2784283c759234d13d6a07873289bb3b5c3878e66896313842a644939442231a236cff501ad00461d78011211a262a008c3af130a18a41d789870f7200449358983204e45dc13b89810ef22f844c64011875e261c21a86290f7249ac5f08e8712fe0d6c467400b8022002c033c06300cd117e2f590b92715116e481861683a700ac0e9445583921da4117822d0cc2243220ac64d0ba110464978512880f120c0b7440586f20132201c00d0026019a1b9c3470672) (ReplayFast.packedGroup 6 0x77425584ad16460bf40fb818f0252049c0ce838104fe2f9c06a8c23022e0c247ea840301ce01ac141427f800a0b2c07a81f703fe063c094803703ba12ac093819d07020bf4a44806305e20ae413b827f11ea072ca8680450d890bc607a81f703fe063c01b81dd095a1c441784381882241ba178c1ff00c60b262018282831f07fc07a81f705960bf4591803703ba12b432a8631031e2bac0d880c31211063e16581f71fc218c432a82fd04ee063a13fcde315c61d3a0fbc1ff059600dc17840f7800a018c094878c81eb00140ff82fd059603dc01b8063279e528c0fb8381072204a417884030f1a0b0c12b827704fe0b2407a88851f350e460ff8063006e528c789438183ee07fc01b82cb21660bc41c580e70d4e52ac17e827706132d245d7953716d507de17e8b2305960c240fb80ad071652ac3538e8483ef0c241c7825703fe018c01b94a301ee236c03393e3008a07da184c1ff00c600dca5182fd16460b2c07b93cf216613ac2c083890ada05bc5b08a510a4252147509487282a3f1a177d2a70bb50b2e0ff8063006e03dc277954705de0b2ca51830907023c4a1c7d2a706f6095a1c0c00503fe018ca5193cf0252236c20182ed0f1a226c407815106fb0d9c1d3430983fe018ca5193cf08060bb444d880f258e0ddc1d342ed80c60ec2165c2ef03fe0a1485e803705fa03dc1be952705960c24a998c4326f20bb21bec1ff006e0bbc2778063279e1b243658679098a528c287430983fe018c9e78037050a551c17784ef01ee549c1658949044a012c2628605061a0bce40783b085df0a1485e82fd01ee17542fc82ed9f5a03d207bc1ff006e0bbc17880f705da17841ac40f781ee42cc177888703fe00dc03194a30f721d6c17942ef83fe018c01b80f72166528c3dc875b279e0a1471982ef05e7504493584f881ef07fc9358037279e03dc85e82ef05e2551c46385ef11de38cc4b4830d0bf2215a178c1ff00c63a4445e42ef85de0bb42ea8fac85df3a447dc42ed800a07fc01b8063279e528c2018067008a0bb47f082c912c90bb627795472a4a21b42bb88571ece186430242c986b213eca5540f7800a07fc01b8063050a03dc1ac8fe12956178407d83d10252113c3c640f783fe00dc03194a31e2600140ff803700ce0114142926b12ca0b2444387b90eb603dc59182571bc62b8c7738ed71bb638441008ee48593556c0ff42bb9eea405a139c0e9033108d60d8886a84031a1c25241ff84023abc10581ff1d4108066bc8d9904023aba114c4bb10e2495a0e9d1ff0761067600287fa832f00fc143418f89f22acc5b49535168d059e10e82c9032a19f2087c38b0c2d01c626a84cf1e6d000e0ac800280330c240378704800b32d40028cd5003206740c7927b0255001600c819d031e001493e812a800b01c46598c4d2522331c64f84f70032337c26586330b920f9c40f907b196e477c613838f06fa0e44002407184e20064946810f24fa006600c8cb900e20d24606407180e200dc00c85110bde32fa038ccb90032327c65a820118fa31340828cc725220a1a00cc0711972327c17782f105e6335465b8cab254e330c0b3919b09e208ac1148cd9184e12ec00c82831966065c1488cb4832f091c17782f105da2b6456d82d305aa17420b3c233033a063c0cb81670259065e05685a882cf018c65b816704e6309c7b78c8e82cf32d462682f305de4a9c6618cb902ce323c63e8a8109b6074a0b3c06305e60bbc9538cc305e20bb49568f6f19b2309c28c821b0c9a337a038c2ef031e065c17882ed00e208d466a8c4d196e336465a8da5049e059c0318c270b0215e40ab89e7129a284c482840313be0e248048b6f1d0908d6109818f032e323c11a808502ce094415d40718aa2084c0c7819700e2094c6478ebf010a059c15dc1d504e722bc6264071989a32dc65a807119664a441c08285198e34bc66f40718426154465b85911972134c64f82ef05e20aec14880ed15b209cc33682570ece33347fc837f00e2330a34bc6970d3605da46ec5031ec9195e36d86569003103495b47b78426095a10dc2470a6a01bc40091d50f6d01c611e82bb00e2086a467c0631edd201e403815b02b237c2403c9d71ee50c2e1c983a9061517ce0da8166894b17cc2528806919b134c36348c780c622f6a519410915f055c65b45f389a217cc8798764915b018c2b04897a61e155c36f907484c3163413048899eea09b243dc4b526ba07d243cc039098121de03194f490b7004c00680668d7f17044b3454d89a640da235c46b0a991abe35f86ae83cf09ac8b640538da2014a07bc0f703cd214e0d78063135921260d68cea9083412c6e347cfa79e1f3a207c40f1a3517c69e785f0901b4f3c4b146af8d961aba404c1c91ef91ffe2738cca888b197423284448ff701ec11647f1889a0e4a3efd5771ff5027e0ea809f161611cc58247bb9daa3bd41038e688eb305bc7ea474581b6427c456473da4f222ba399c4e511011c9e031897c8e2b00e403346e58aba04ba36cc86900cd174e12d822c88270ddc354423b82de08ea14ec16f03a9015627380550a1a0cdc2098335254a071c325853f098a174c2eb91cd0b4e0a7208ec5d502391b560cd82a519c50a8e9c991ef054504567618d85067a3b02073cef7022a039a1efc3df1b863d8a1efc3df1eb20f8c7a443df9fba)) (q (ReplayFast.packedGroup 6 0x36a47bd40c38ba2018c4cf8a7300c2030c2128b4303e22cac173868d28320aac3f68b211fe618741ad80d7164a3a2404282d5080e2d220f8d3070ba1030e2e8930703e2030c5958a730ba20aac2838b2112165502061c1f10a222cac2ed8b490dc6018c4cf81ab14e601842e893cf05f61e043c2877f0e961c844058211041e1a4c0e681df1672550446b828d0bc617e4120865b0bb2282418081b1018639322ecc6e305c21a442398b4283e329cc2e890870bb21b040f845d9965629cc2e892a9168a2d0c29085d91e55176e53985d10de2176c5c9908703e318740f845db8bb617442ff951520020f64756861928a5176e5958a730ba201fc0978b2124ea0aac0c78edf24f63b5c19c8ed92ace54522ecc5d1085a2cfc30d811b084a018c4cf9515169253dc81a8a088a0f17441558b210c3a438c7ef835b2a2a09c45048b250a0e2d220f8c1f1031d0ede9ae8491076e0d6a2e8cb470ba210e45a145d1968e2d0c17e8063133e1b9c92d87f30f0e2caca9c8a728b53152c19245a585ea2b9c16e8a1a8b23155c7a0457190a6409229fd3cf0a7d15761c882868a8f35f42a38e231c31156e09c82bc8a8f35f41f083f91e4d001600285f4823b001408e453f800a15c2287c0050b4902fe00280be89d30014274407d800a01f206fc00501bd107e002841e881f0014207450b800a1762282c0050d5d0236002808c89f7001480144f1800a359a079c00501e512c60028d348957001475344a5800a3202154c0050551123e002862288d300144b24455800a187a20cc00519a110560028a28882300142824323800a0c8a192c00506490f46002890e879b00142ae4391800a184a184c00511e90c1e00288f2858700143c642b5800a1f0213ac0050db505c6002817084830014247422d800a09d20d0c005034104ee09d8d1082d31934258408f884a016493d8403024e023c32786470c9a10eca8c89b3136226dc0b489b5079a0ed411683a9135e0c846da8e40845b118c4dc93830fd61f9c3e687d3018a211c4d39579135505a64d889b3130614449e781691372241437590091232118424a87eb0fda1e8c4098f511bba26bc1c0899c82d3001429485270ce616fc13a408f824e260c2128511279e26ec298925729d2023c2f1829b045a140427f89a7055e18f441587d102d20724118c0050de619bc36d4169824e100c1d48425135e45ec1e884231365023e11892571376100c93d89831362023c80490891c160abc0fc89a71c0613943fb408f8a2226ec4d8823124ae14c4094840324f6260c6d989b7134e0abc307808f1c5a4da44ce83d110a616fc43481450fca05a2118c531080649ec1ce85031c861794866823126aa10f43138d1d11fe1714002840f0fe209d2118c3a90a6108b6270932d1b41089602587e48393495ca8b419d800a105203dc07b033a04bc116824b0c9a090492584930cc210ec0e483cf071648720e4c22d04960a1a0cec22d04960a1c01a81c9033a001403182c30f19072603d822d0252067411282c504fa001401a80770392007ca8280490c02232442f86570c92285a0cec5d7006a01ec03b81c910b6007c14180492a8101ee03d822d048238fc1258e2f09da138403b80ab033a04a41438231031e4294024829f0ff108c6031838b092655fca518fa8833b092c92584930716301a03dc22d049638bc62280ab000a12b4143806300ee07243b4937d033a01ec15a801f046203ca15ac01310d201245c28282833b00140ce4241815a08b2118c005032a1e32116c23100c609047b7822d1c5d0a3e234924502c62fa42398be2845b01dc1208231188a08b49848e3f09c2018c03b92191ede24fc05e93d3050e09dc0fa931b24a909061188c45261201dc054845526a209f430284ef050d08c600280770392180411881b10ab20c0420c812d1f9a08ba118c07f00c601dc7b79219025e192c32280050462151c71e4231800a18042fc8077039208b43ed885d050d08ae01b86d8833f11cc0d4919320b64a2a03dc00500f608c2078c005033d01fe98380050c3a4d74aa090e300c64f3c03f86f701e253d4142893f0ca214a442c90670f9614fc0048883204103c6002861d00fe1bdc9ae81192a82018c9e7828d0bfe18043e5878901e24aa409785c110e240d402483030fca0aa433b93b081e35504146860100fe1bdc30e835b26ba4f3c32680f1096607ac115886d071a0e2411d40f1a1c601fcaa0828d0c9a1bdc9e7935d0c021f2c43e886c80ff5504120807f0a064cc414686010a5901fe30e835b0232438c1478629026601fc32a8285206a041476a8ef51c261eec73482b5005e03c2082c307061101fe002861d02665504120804900c60d6c871842508760c0c3f294f523de0f3c14686010c9634d40fe810500fe11fc1c8896a820b3bbc7098ee90f7604147344241aa8218741ad81b3025e109421d91ef082204cc03f8240882304bc09ad5410c9a1ccc146407f98f20c1c5c8807f02690e467e583b087030d9c354430983aa01fe576807e85e3092c0ec81db038a09dc36941ed8a1607b2165c0050dc90a763648c9a84ff17ec30184c483ff00140d8896083fb210c00e829c83ef03b42cf41cb800a10342f6419d8586156c0e5418f83fa01ae03591ff03fe00dc031840310e60bb207ac2b10eed01ae01f81ff006e018c16580f52912) (ReplayFast.packedGroup 6 0x319c10d8c7486bf176c226844f0006175423e838906ee11e4614848706be319c63a8613188e13bca9386051c264c1c50e435f8006176c23e838906ee07ec614848d090e0fc41af8bd50792018c4df83b1011616ac19f8d41033a10346a3833b1a650d7e0fd83f11852055c18b85db089a000c2ea847d07120ddc23086bb0d6e121c1d583a9279e0f6c1af808b139a225c4e5435f88c20d7c2f043db800613bc302880f064a34221afc44f03f60c5461480031a060f6c39c81690f2e0d7c6a38477069234cc60a83a508d1178661481fb005a000c2f186b7091a05e40c286b1191a324464e902b02d2345c64c869106921c722edc1fb062a176c24683a9090e11e451a84c719fe1862208c4e70d3215a420884c48bb7018c1d8836708f21aec0bc81850d62121c2ed84c712f2292488889e08bb707ec18a8c291a02384c67f85e11a15131e614815702ba31ba23cc479071205ba23cc4790752054c0fd8315000612242458487098e0ddc23f848317ee2ff45ff8be30ba20fc41f28597033a14f46af951b0676103469d453d985207ec016855706ca351c69f84770a79165e61481fb005a35642cb8d408ba330a40fd802d18ce31d42cbc55706c9131e23c83ab075207ec18a86bb091205e40c286b1090e0e4c1b38bfd1392444455e43c983f60c540018c752a360fc41e48d591002067469d847b8676357a23cc489090e12342178bd688ef0cec0fd43db9a82184c6ac41fb99760dd465d8383070a32ec0b78c2903f6319c6a28d491a02056412381d5007e096a0fdcc2903f635746378d0b0052055c123836483f730a41af87af0fc20f6c63a81fb18b50f6e614835f0f661c6465d802902b24a6401f8842817f139c34c85690d2a02fa1e0c4e10b8a09041b9c2750a5d0d961af901d253107ee244848702ba1a2c23d41bd8912121c1fb803109a6517a013c79b0f5a5402001c003004e06f40fd8383187107ee00181bd183e11dc61f802719c20fe43ee8375186906f61c3802799c206f401381fb06e63492139d5011a2907ee2fa8027837a131c13980270bb6018c23b8ce10912121c30f8597068e0cf43cb87bd07b60f041bd8617205235242e88d5d1aa21e543c8836506ba1d0c3f08cb1195211e40a98f6f193a07ec26c4597898e09cc0138ce109ae165a1edc47719c234dc1ed8d3a8c3f11dc670863118dd131e0de800308ee33846198d2d0c3e3492139c1bd000611dc6708273186634b469284c70c3f1f741bd8d14898f09cc0de8d2519c20dce1fc8c5e84e706f467083730c4606f41398c6f08ee06f46ae80310436187a139c62308ee3384627803107b6307401a82731ab20ce42f78d3a84e711dc670803107b609cc6af85e5195200d42638d3b0bda1c0431644c7a79e06f424484871046131c0258e5917c509ce01a8ce100620f6c9e78477068a0cec6ac8d3b0096049c094830904e6007a318c3db18e9188e67081bd000630e41fa85db0062307a30fc37b1a890f6e26b83da8c2f338426b831b0f221f8410d95031a9a351469b85d91aa9176e67084d7000611dc61f8c3907b70f6ca8145d188ee33846ac8c6d1a8200c41fd821ba5c254020dec003071630a2001cce10bb613442e88003005a443418d854d0f221f84a8181bd1a7e0ddc6a641bd8ba2000c67085db09a215340de821b06ee319a10dc02d09a20c6c3c887e12a061e543a1878b0e0215346a2902f043506f667085db0ba2000c01684d106361e443f095030f2a1d0c3c587010a9a06f430f8d450437086c30b461f99c2176c2e8800309a215341bb8cc48c2f32546aa8617068e306230bc58f00c653d469b85ed1949086e2ec83771a6e325419e85ed183221dc65240038ba2176c670821b0c2e0dd41c18d452a061f8c39580030436185c1ba8c668c2f086c68a85d10c2e0d9c30cc48d090e2f4230bc489090e2f8a10dc5d119c2176c65d8383091a3eac3d787e12a0631bc10d8d0a8c2712347d5923f0f6517462e88cbb0beb33841fd8c4e8bdb1234245937a8ba317b42ed803f0706123464a902f0e721e5c7d585d08bdb33841fa83f90bb6338434284d119760dd401f848d188e319c1228d168bc301bc246848929f6184a2edc47719b5176620683a117a917461ba8d4488ef0e1423b8cba8a0f34a41a18c1288ef11dc67084d70a0e17442a64507871a30a223bc47706f2319a23bc38506f20e346708489090e17b423b8d1507f6176a23bcce1071a141c1bc83850bda11dc26585d90bea11dc26585ed0bb21782309c489090e53f22f6c489090e30cc1fd8389205230e43c887e108f2056c61644778c2617b46198c35187a137c2e08389205230e43c587910f2e1f841b28477184a19fc97545ed8c26122424385ed1a2a176e1c490291a8a176c3c8461387f617d61fc83891a4917b62f084d70a991786244848707120d7ca848d248bb70564a8345d987f615361af87a9266d141e1c68ce10a0e09346148cad070a32ec2a685d187ea0e24667454d89ae15341bc8cc48a9b542c99b450799c208cc63f8389070a333ca378cba8417141c605820b1931141e1038205183511de244848708ed0dce1fa83fb18dd0cfe7d58fff0a990beea749257279e545c27094550a1d0bbe01792f8841f1aa41774165806a059416140178362005a0f8cdab03e20d141b941f183e20d0419f8dae83e3))) (q (q (ReplayFast.packedGroup 6 0x541f64027802a0e344434015802a0e1c2df802701ee405c0ca818d09d2080a07bc38d0a4e179416586c907c201fc6714027875e00542df80270a4e0dec1c5838706ca03dc05e87e50a2903de29480f7279e149c29483cd0ce60c9c601838d0dee49ac261807f0b9a142c48c8ebf022d03de1c686f70ca60c04941854e804f4f3c326812f006a1f9446d895d017900561c5838706ca0e3437b93cf015a02ac04e84b9080e16fc00a864d004e190c1e0830702e20c6433b8641260e0f2c147949901f90056203837b0dee00543298529071a153c831828c802b0e2c20385bf015602b41c38365002a080c9e7838d097214a41e6867303c21bdc34f926b051a418c807828911fe0f4c48c828f036d00562df83cd0fca005407b4407871a221c1f6d3cf071a12e437b8e310b8d0f8637b93cf0b3a43dc8068709208d0f6e373873c87930fa470a83ed1e010f0e1c8828886cb0ea4a75838704064d54964843b2552559c10140c7818e08ba1afc045074d0ce6a5586cc804b00946b84309875e193414d8403039213fc280823105df5584a27429184b601ec129427380ee4862120c5c1109e075c2e0812f24f60ebc20194e90dea1bcc9e7824109c2515c28787f7046213fc1e89083293e116c27c8ede84830a241cf8dcf0eb619aa11fcbb308722eda10dc4e104ea14b2104d3cf0fb5072e2ac812c80eb101c03a85fb03960a1c10484830362475c8558c2123fa42b41848005006a1fe402482a68413072c14381b100ea180c2fd93cf0d3a42ac61091fd215a00147a585690ffd07ee07782ee8397524c03a8ded080d000e00190ba837b000c805419d800649c20c3c003030d064600186bc830b000c3fe417f8bf6180c407417982f237347354179806600bc70a4163847e404a03ac407051a42cca9d402789c20c1c2624003832233240fd8027033a000c27085010c9a14ac0de8027279e0674280800309c2058c2468489090e0dec1d4895517ad009e013816300ea05fc013807502f234e203ac1cb030a01d4104821b19f2353c3088c72843705e40c24209830a01d410d82088397061403a821b039608261a48c988397064410d807500b2072c20e835d0d1d072e0c2807503960d2467c41cb830a01d40c880030396200419c41cb830a01d40c880fb10961cfc1a487731aae339c1ae81bd0e6e329a0c2c0750436000c2458241039607ec6948c8519da349410481851a321034400835d079e32849088ce505222a0a0c2c1cb1a5201d410d8c850412133c0c2820b81de0f8494041bd83f6000c2ea840d100217641e5801301f244c471f833682f30d2403ac0750322009c0b18003091205e467a8c1119de07ec1bd8cf719e204a462a838d02d20fdc67d8cf30f7e0f0a0bcc075043605e4605820b03f6306442587410f2632bc1fb8c0882f3009c0de8c6304e6086c0138075037a32240b181310e821e4c1af83f702f10d7e03a86a304e7009c0b18d39044a306a03ac21b000609cc93e8c8500ea1ecc62f8ced0e8604c4694427382c6000c3308c128437086c1398cba86730d246ab421b82c60e340b18cdb06f6313c662803104360e2c1fb8cce84e7000c0b1803b233109060c88163070e347a0c8c2410322303a120c19d037b08940b1419d804e33020c8c347039632ea0bfc3871a2505e61c58d36804f009c0e5816302f2347c03a87ab0f3217b465083410bca304a0bcc16306f605fc01381790f361eb419c8d592a0235020bcc027067a17b419c817881c314fc34a8240804f03840018027033a19fc0bf81630912121c1c581bd1aba4cb46548c750bda0fdc0c8879c837b058c1c580e10006009c0ce867f04e60d7c1b285ed0f361eb4a808d45037a319a1b2cca5037a31221afd32d0005038600180270c9a13840e580750f561e642f690c11941009e0b18027071a072c1af402782c60d94070827303960f246948d15004e17b46508ced29ea321462f81310e721e5c03a43c982c60d94139833b1a8e54043d587990bda1794653436586ca0cec19e8c1a86cb072c283435f88f634b2139c37b02c501d60b1838d06f609cc696407380e601d423442bf8bca063a0fdc38b02c5072e1c38162830b058c1c38c5e82ff0e340b1417982c6305c2f28ca282d3103496483a50395058e0fd8c29091a1224243847902d22f5c5228179062e0eac4e4808b02fe058c1c484850cfe06140ab8c671a2e31d20c2c48d1a1e345c680416382fe121c244816908f22914614848d17ae07ec0bc83ab1392022c5888315072616040b18cce82ff05e40b48489090e07ec1bb831508f229142638cfe82f312242438be302d307ec61480030bc61adc246817f02f2061435884870bb611841bb838908fa05a48c1835f06ca2f445f783db170e0eac1d4815713822fac348883d106620ec390877510260afc10991150186414c1a480da86cb313c1af816903f630a40ab83e51a0d0d7e0b485db08fa0e241bb8479185207ec016848d0916121c5218a35147629341e483a91492155c2e8836507ca34fa0b4c5db08fa0e241bb847903f6000c246848b090e0ecc1af8a43146a28ec52683c9075229242e883f10b2e05a429e435f8006176c23e838906ee118461481fb005a178c35d86b70d62121c1af861917de0ea45f583db02ae1a4441d88131a02086c2a684cd0b5d0f6e61481fb005a) (ReplayFast.packedGroup 6 0x29a204cc00f13ca025c5668b7501322a4c0548ac905c6197c09c82db227e441c04285510f6e2e52054c00f13ca02645498097159a08cc45d88b70b56568a04cc00f012e2dd456689e5013222dc45d800f012e2dd411980a914f2018c4c5821524d62b22054c097159a003c5ba89e5233e026626b8aa2812f0264031813b015229a40078097265227942898ac12a9a1fb47f992fb032606244c581a90b0204ac10e805901ae422c0428aab04b221dc6bb4097813204ec05480631592262c00789e5117622dc53c871f216a118404b85b906f60072065c0cb212d02a609d80991592003c4f280a908c2025c2dc914d06ae2aac171808b226e44648d240a9801e279444980a88277003c4f28ab308e22a4c04c8ac900c6262c85a87f30f0e1bd455182d322850266abf809924d62a8c00789e5156622e4426813b02ce391c54941678aee060c33882fb1d8d04ee04c85771a61032e31283b681330ebc4c5800f13ca29a40458099158204ec054c6f5154502662ba86f30cde11f4352400f801e0b74564400f801e2a8c04c8a6900c6262c03a8acd05be481c559400f801e4714564400f89f606d404c8a690aae003c53c8063131606b405485f3013229a40a180ca815306b404c8a690aae22e404280a9013615644758aab019e287c0d080cb9526051416c923d1581003e04c8a690aae3fb454982e30b1a003c836808508c205b204cc2e3211e2a8c03a80cb14f202648f18461258d032e8478aa3035e0b745648075159a08cc45d88b7114a452480a8849216a11bc5594099917240540b391a104fa032c04c8c3685bb47145518075159a2acc23782dd09e113ee03a8acc89e32acc562846f2afe426a16ec2dd159a0bd417082df202a279453480ad124d0b7656286ef075e262c0d684f109361f9c3f6905d1fe60ea4555908b00b201d44f282dd05a629a454990b121264bec10988d914f113c68f18ac489af0b848f143d7959a2a8c4f28ac529ee0b8e031898a84db0b8c0d484730aae164435a916084130824a33426b8136257211bc38d27f1085638f90b483c337e411b8ec482eb348441341359cd635cc1a48e768107018c11480830762192432786f10d8649ec3148f75026a5544a8c83a706ee0d9c458828f072104d603180830452192448284032012130c2c7828c8107018c09a8229120a236c20184d70c02086c2ff93c711025244aa084c320123dd44709307010605d4136826b042905d603188db1b26078412b81c5237219ec242828f003a3e7474f408380c6086c46d927b0106364c0f083d504ae07148dc867b0909020e93d83d7010605d40318f7511b60164278888904d7096c13544f18a2209bc74d825b1b9207e43938a5514b6535453344d7826a4f3c1148fc51c0a070a09ac2290c9a04d46b5828c826b018c2018229120a1074326927b0c520f3409a867b060219c4147848507233cd470e8f211e06371426b8146826b08a4031864d080604d41e1422980c64f3c37b85270a52100c114864d0c8e17042df8319079a35d433982890722037c3fb807f10ee0952114c4f10452149c27d828c89e308a4031821f0b82100c29485270dee096403f85bf0be21572114c063043e170420193cf1b2621dc438822923da5504141828909e2095a10ac2550429143e1b483a68a171bc4465822c8a0f52ac2ee906e89fb2be41d7899089a3056470944cf86123e5a266c1bb087231e21afc04b06bd0dae1d8836b074d0f4e09793cf124600d44ae42318c9a0a6c0e49561046214c216bc2d715cd0dc6326829b0a0213fca274331881a0f4c468928f06620dc4a9044c78a024d92247c4e50a0214ba078c6971c7d03862fd8699070a1a542bd8569279e203c26280f1091e0384186843d1e250b2e34a82ca83ff4f3c90681fe8973188414444b790a6006c516448d85ba3b52245c84929990e061c083b0805f00cc59e4023806200bc011427589fa09d2244c03f1b4d121e990909c83fb00fc1c2838704b60e141c1838703f90dce1e6837288f7096c0fe4477a162116207cc0f9274d0fb652e849c85af169416b430789561a641838410837706ec7ae42bb94724ce214fd02712f60fb213dc27b268e4d220f9d11703e509a601a803704b5031e2e280c6845f39ec6438f0883c3364c4448f7503c20e72063c22f09ca031c86082ba845f08bc14580c70b3a13848608888845f08bc097839d057508be2ce85c1018e486c097800b0fca0464a74812d031a208488b829f045a0b1412d822e818f11dc29380c70c3a1b3c27d8e54818f11dc29485270b3a4f3c13484fb07b2335c11080c7073a222223bc6f708ee43da23ccef1068a3ba223bc565279e1afa22fc1ad0e89107621d900888270b8425b43ed931626ec15589a882c7058c93e8ee682c7178c1c383851bca0dd41c383851dce38440b18def1eaa00a41c18f6102b24a6438b8741103a00fc73f416387063b9c26883871c22376c7708edb00520564342816287c321e40c743c180c6271a165c69904590a7618f8938818f1bdc2948527059609a414e854b018d0d9621a845e84eb140413a837d1fd50c9e79d86331e6d085e1d4821686331d741e6421f831224820e2c037038a389a0f0c90b0092087c80641b782fa036a0b8c4130761047e19e8e1681fb2c54a0c8af881ef11b49ca40278faa175408f4015804e)) (q (ReplayFast.packedGroup 6 0x7540bd814903aa2c5407c8b0d160e109c0ca8af901fa0b541808ae8832b03e45868b070292075458a842700c6265c9838b1b0c1a4e543f587e70f9a1f4c0ca847f16260a8c2418b1c85470ed4213846f072d06569838b1b162a2c1c07c8b0d1f7a563c5748145207e2c4a0a4c195163a2c1c37a80f9161a2c54213815315f203f40a4953e832b018c4cb81a501f22c3458a91930fd61fb43f987cd1fe61e1c8d38af905462c6c0ca81810226036c5708059087a4122151d1930fe61e1c8d3930715f1065607c8b0d160e2c540508b13084e18342f5840912220ecc574918306ce4d7c58040f9962a0a8c58380f903aa11c415382cb15f20b3c58d8435032a391c570909715d10b3e21d951485971bd415142a788e20a8c313861b15c22c6c0ca86f515f10656156819485472c1c58e80f903aa1b840318997035a10cc24e87f30f0e469c17e8af881f306c40318997023604b484e84250876016458d80f7010a299c39880f915c106569778433160d05ee03a8b1c82932e440a481d502f62be49c38ae10556299a0bdcaf90dde06540a78b1308ce55347e987eb0fce1f343e982a3161a2c1c219817b088e031418f835715c2425c3688321074e2c02151d39315c20ab458d829d8de217fc48d40f9962a2c1c62b8c3714ce06c49ae807f127a243458d814501f22ba4589903f161a0a7468e4227844e299423082fd14b6478c23e82ba84fb0a643a9825e844f1c9c24281d5112a299444c84610546299c85a87f30f0e0e2413e8a5b0cca41fc52c8671109230ac52a8ae306b609dc11381828547297c2428a6508c215d413e8a5b23c6296c0ea82d314b2213c3388e930cb230ac2f18607001e15c42888be084fb1bd4242426d88e6164c045928a84b329f42d8424585e248520a0ca9f048a05040e5c1b1279e072a122c26d048a050412c8a4703660afc137cc03099e0a3212cc26d15ee050403189b700c2362402a85e5031e300c71c42458282021403189b704b22f0c54f80610a42035c3908817015a2f0c57b8ff1048909b6056814084b300540a04235836254720a0c259178a314c0a083d318ae427411a84cf24fa05140d892392ac22ea454f852329350966629814107a6315c84e8055084a08d403a814502de11840d890f5279e277c32286010bf2192c24090e300fe3d2c14280df04b108d65d48c57153e314c0a0814505124fdc1e9909d051a00dc11a8049007e3d1c1ac8e2d0106291a122c075178d08ee058817d20a209ba11cc751031d00162eb800482cb47f40b290f4846f020c29841e1929e078411c82451bb107d65d48b6505562aba05fc43f06c502f63778db88137300c01d83af017a0e1c04d8561015e31041c681f5292a1bec16781051dea381c03984788137054c01d837b002a0e1c60193cf0b5647141c687b901360e2c11b85591ac621dc15380bf1bda0a2205fc1b123fa0a1405f42379dae3b6c7728e111dc200c46e885350b3e11440768ee7050a3b2210acacf15ae0b5456840d19e0a38547848e9711fa3b2a05ec3871bda02f42ce93b905120e2c8308c2121561b2c917859d095a06c46dd90ac817b300c01d83af18820ebc2cd859d017a03442cc83351f0211a478941f5980652543798236812306b404841e9801207a2012c0330049071e2df948e836b15ac2d0407d832a01f20d4c2510475064e17a8840831306b46de4183a79e0b420b3c277054504761fd839881534f3c4a340998336047203ec18900f901ae0358fe3024e04a475b903880ab01ac7f18055051901ae17e8063279e01540358629087602641c483b106f20e342c08083110a2f9c1af8067006e0e140b7828b079e0e4422b828e8133159c2b980a880d7059c1c28055071215e42c08531013221dc0358ed51dce3b8477186891275026670882330131059e2bf8055070a4f3c1c4838d0af215b40b7853102ce21dc5b0801d803a14620b3c16f0b0215e411994ab045e514431986371efe0f5a05fd28f123213e2054c38d045238d204ccee71cce4dbc76b405580aa018c46d8099008a02a480b8389071a15e44968757047502a62738063279e0ec404c804b008a238440785d50d860de43548389099e015493e8059084a0bfc0c7949f14e62a6455780eb1309026604c85c30c961a6417e86fc8133019c01b87e500c6100c267805509ce49f41c480990152191421d92b7026612c4119816f031e527c2498d6c81534f3c054816701c20e8c05f416781320e2403380370fca133c031805509ce49f42f184252526059c0bbd2eb0475059e9e7823305fe15b45b0818f001e527c26e936b148e2a2414f40a985da02669e784cf00aa139c2ba85650b7a0c8c1d484c51ca20c3421d833280ab139c93e804900c602a402a838d02ce100c04c864b0c8a1074258838906f249aca4f8759078d026602a8167013101560bb84e7009202a410486450596018c201841d00aa192c43b857907620e244708379032a033c0268459242a25aa0bbc5810133139c02480988153071c25a80a903e905b60b68e571c760f74725416d9f160fdc7db41678092179443b86950d3210640bb93cf0d3a139c0548543047502a625d85d71b61026643d8604812f0014144400f958a0264534800f012e2dd456689e501522b241d7898b0277230c8c9817d113e1fa2054c097159a003c4f2809904da) (ReplayFast.packedGroup 6 0x3361c28202811b15e4097808d019a17047fe8fe3051a139c71740cd811a04bc1d784030a82012c9e7856f0de6158c22a866f07a2107a046c12f07524b22029c19700a60234097927b0ca9023693e812e80a70334079838300c64f3c21d803f070e0f3c1c283b106ea0e54029800d0c8a192c27685d724fa42c43a4958f101e11dc141813301be0ae414781e11089014e1ba806307060ec41c2843b079e0e1c06680f305ea11dc046848700a50236a6587490cd5014e14780cd00c60e0c1d882f506ea10ec01f812b2162014c04681c7074d014e03183b100a60f3c55a86510df2151c16e42f586ea10ec18e927b110a12a41d3835f066d0336031819b0762033438a812a85e3089411b42e588061072171c07514610b7e2be943e85bb2abc7d891e315310b6653b8a9f289213d2013c61b004d0a9628e8521001d03b6076806c85430a941508f8d23ae3112074c0e9100106f6315862f0c6606f2036c06d0e164cba15ec00d025d08061fd8200853b44dc90790b48537387474f8f3511fa3b3a124c8071cad05ae378816a84774f1c1674231801a007a0c3c1870ec2098210cc58d016e117a0ffc1ab035e2652011c0231bf9003600684cf0c9a13842fe400da3320dc40068230821b220408640a5814a0ec20fac61d0b9907a6281954a83af0ebc9e786f30b7e170408994e903ae07f40f481f5075222fc1018403024e4d5421e83d11c0a21920fac1fd0612080a0f4c1d70a060a6c0898e052181075e06382410a06458c09741b7a18209020afd27b025d044e2e081d68217044c03a810a82274c1c5d489c103d22e1c5f784af0efa1dd43c287210f021dbc32f8f4f021603ac37681ab05ca06c40af89df16ca2f740898615033a16142c680c3036e061c11d81df03ea49620dbc4af0f0a1c840d5817d1862036c04280591139057e871811904e242749308059036d042e9838ba901d607a45c389c1147641fc3bf880b0efa1dd43c287210e5e04e47cc81ab128625140858bef0cbe46748d882710432057c07682890bc60ffc41f855303fd086651d81e9170e4c1c5d480eb20fe042c5f7877f10163e6410c84d10e6908664458b05010a28ec0f48b87260e2ea4075907f0efa1dd40858bef236a46720ffc6ed24de45d406b80b3016a086402f870a82174c1c5d480eb03d22e1c4e08a3b20fe1df43ba81391f321bb49e785ff03fe2c1444588c52a7a11845e8810b2996154428582490b4e030a085c0eb0cb6042c9139205018507fe2ff81390b0230ac32d81ff057907a6075930717521bb44e081ab155e1c3429095c500c2030c5e891ff03be1c94155914b16c905ae6bd865307b2142c7b840eb85fa07a45f980eb147a2eac17080c502d62fc41588ed483d305ac0f48bf1018a018c4e1873117d505ae0b59307175505ae5f580eb147a05ac2098bf282d703145f5829d17be05ac15581e983d22d9a168c42d24b505ae21682e681d7018c4e1908f175606ac03a8bf30dc62fac0b5846109361fcc3c38875160e03ac825416b82d6423c5d5416b80ea2fac0d882d117ca05140b542d197e6018c4e181ad24be1fcc3c382f9258e2c1a0ffc271051107a637a81ff01962e241198bab018a01d40f48a3d05620b4c5f883c52a821ccc2718eb083ff2eac062807f01f22fc403a82b1091a28f20f4c0751b1e3b52075d08f175603ac5b382ab018903ae07593cf1dba06c40c9811900aa3db413481e903fd03ae84780631386030c5d593cf1dba064c5f58059084a03aa167c083006a17bc09e42cb8d561ad42db42a78e0614920a6caa9029a257a151c96d130e11cc4c6426da4aa01547894177870a381a00fc01f071a05dc2b6857f04da0a8c0c7823718d10a8e00f81770ada15fc13688811e2509b649a8245031d007e176801f04da530200fc3ab279e05dc2c0823306f20e341c482370806236c843955f06be007c01b821f039e22c422e828f1ad905de1c68389029604bc7f18237210e557c9e7850b02ed09b649a8c68848b02ec3a891ef149e408a11ac80f11c1073e1f483c91e05064e0d88f6d07a5053e008800f01ee291a09ec37b074d031655880c513c62b0c0a78abf08c6018c4c481ad03620bf45508193159619740e7800f0e8e10d43bc88910bd61fac5489343104a43d4533813d048a2a1a0e7c0c513c60c04548814f157e018c4c48ac3035a06c4558930313be2ae20c9c0c5039d053e06289e3028a08d2062cab100c6262445a88b3034a064c55c80c5001e10ac0a78a91158611c43a387e90e5a09b4167414f83262ae4062800f156210ac0a78acb05962b0a0a7cac30dea2a84558819315720314007842b08e2438453380cb26d60db2062c19315722ac45618471084e0a8c983914b15422a1c7c387eb0f9a03144698abf07660a9c0a78e8315950a8e5488ab103262ae4561842700c6262445a88b305460b3e56586f51c8e2a82151c1a5126e416c136419385462b2c5618ab1032610d414e800e83270a8c56586f515422ac4561847100c626240d28f870fe61e1c14e82cf26d6064a167c2a315962b0c37a8aa11562438453380cb1c8e2a42151cac305460b2e17e82a7956211c455082e121350a8e56184331561074610e8490827711cc09d41cf80ea278a0cac9c513620ac44c2417b8362219c17b41498bc60a3207ec1d1192e073c71d40f98292)))) (q (q (q (ReplayFast.packedGroup 6 0x5304136851d00b20c7c771956f2aad0916046840505d908ee81c857f0ada0e1418e82451e2505460a8844f115108ae13484c081ef0dd435482ec81a708ac03a823a805f128c164850e804b06ac0694023805e0094011406380c603da172c06305c90e469e78db0819b4f3c06641ff80c607fa085c063021508d603193cf04690a8e03182a2832b018c0ca416ba79e05aa0b2c06302c909fe9e7827e80af4f3c02b4381a79e142a1b5c06306d50dc603184b683874f3c0e14307a79e0c1a0b8c06302e10db6031838084e7018c1394319a79e0c621b1c06311c10d669e7841082ff4f3c0bf408f80c6023a19ad3cf1ac5074e03181d286674f3c465432780c62a52191d3cf11350a7e031829e8643018c6c0431da79e2d8218dc063209d0c0e031897285ff4f3c4b442fba79e1c2217cd3cf1191006e031801a85eb4f3c43f42f3a79e19ca177d3cf10cd0b769e78850859b4f3c40c42c9a79e203a163c06324310b0e9e787688573018c43142a780c6218214dc06312d90a4e03189828523018c4c9428380c62642137c063133109ae03189aa8483018c4c0423b80c625c2115c06313490866031899c83eb018c4d041ef80c626120f6c0631361078603189b883bb018c4c341d780c6268a0e2c06313a1053e03189a681cb018c4ba40d380c625e205ec063139d02be03189b2814b018c4db409380c626ea03ec063137901ce03189b480cf39946e58dfb1cd620bc73d403780c601cc057401d80fa0ea405e842500ce01f4052926b10ee063c03188db006e03947bc8055008e160c02c801102c60e1c1c1801c80230044007926b282237545238519029e1b9c976815702b2426c54b407d85fa029443b818f00ce02f443b807d1e8e0314007806300b20a7c52382a5035a0864a1585850456078203ec0630b06029417c4067817a04a403180370586100c052842510ee550401f806701ca551c0ee8885095a01f41728933031e4c1c83780c5022e042c52b80c280cf02f401f803700ce0114031858300aa029443b93cf03b6024c17e818f1c66034c18683b106be04f41b48377119252ac0b781b789260b72069d3cf110a17e417940a5817a04a401b887709ca1fdc069803700ce011405240d380c60b0c298852f09fe003439d82c7051102f643b8f7501a6029429882410179029699884e50106005411d80a4817b018c01b80d32662071446d84e510ee1fdc93d858f05fa4f3c02c94e910de06dc14f8519148e3ed405e88d51c362ddc0ab846c836f3b7c7e18ed681a7018c2c180d2823b0a6c798404b8096018c2c187e508f5031e9e78edc815718cc342811c807b07d446e401387160234009903d03ae5252009c603007a4f3c42885ff018e023413580ab013a3b1c8eb866f0ee206dc1d4826f040653ac0f681ef00260bbc0f8426f844a179465e41b78c0617fc00681b684d7023413585fd1a61031e379808d018e43da135c3af008e236c90c40c7801a031a0f9c119008e42720f3c08d0f7106ee7518ea50d0a3a7a0cbc5b903ce28648ca40f1a2364e12023c097037603c402391c5032e06c40f9826b15bd07ce0dd91c5008e025c0cb8b1715ee1ba41d7805907520a4a0cbc047075e025c0dd81970b56471427e80f1036207cc4ac826b9e8e47920f9c0970376011c73082e6832f025c0dd8047238a065c57181bb036203c46d9843d23c9065e0dd8047012e39840d680f1238a01640d382e7032e1b9c9ca8313059a4bb43f68aef1fe6406c06d80b715a1065e0d382e715b61cc40cb41bb808e4f3c0dd803504d609bc20341bba79e02341148e3282472c5c1588af681e301d402480470362048c87a8877037601fc1468c5302de30dc0788c451afe07ca0ddc097008e47141d793cf011a0e7471983030ea22b8ca08417b95c63b7a091c03500924f3c0bd4047811a011c43b828d00ea0a42023c3af080606c40c981650246076c02387f7054e02b4114404783620ebc0c98165008e4f3c0468e330879048e0c983af0362059414682871e8e06ea023c43b1b6602341d78047001a06ec14385830f7201d409141bb875e175c1644047851a0a24201803705064a3c02380668247048c211928f03760a1a153c00d24ae56620ddc1db25260a2207bc99b0556267203ec07d0511039615c842510ee025c04687b9031e49ac3ad8ae320f1025e17f82fb011a125c184808d012e00dc4214097861202344218309046603940d890f5186e077449684ad012d03960dd82a724d60bec17a8233011a0ebc44380e5099a2d8c07b8c78854f08cc49641bb846624b4071830905fe0bec17a808d0b5613240c78ee91dea3a546e28fc11df213dc18d8633054d03de1198059037603dc1238326861308cc04d808d1d7e08cc1d7803505fe0bec17a93cf00b215841358425010a02343dc818f24d6101c3ad814e85ff01243f2887705fd0bee17d823326620bfe046884285f70ebc46d8233006a02bc13783d285f3058ca0842f58466023471c809b1bc90ae69e7808d1c650a661fa849e85272bdc4ca84bd15fd07868218a70838f20dc52f419794b61ddc53241918b121d52099c5a71ead000e05b819100061d8c1498298819b23e422d408d819a0e1404685c11e25033602a80cc825736b47d783491ed503361c280cc81e705641fc85df09b103361cd808d875253ac06680550119) (ReplayFast.packedGroup 6 0x1ccc0cc810712a603bc76983311e4900560718015007a3cb200ac011002a007473c80e31e0e38841f88ee5249a07e42988ea3073a321c119807e802b007473c80e31e0e388400a8f2d07e21b3200ac0e31e0e007473c84db1c424a5c3a08793002900f600a87950e863884783801d1cf2136c01e800d1e763b949b785e91d461794421403d803a39e47108f3702623b9200acf071c4240a479d800d1e6e0d243518d9b07ca0cec7928f15025205a2008c011007e004400e80150406443c008801d042e080a008c28d002a0044046803d226a0034280850309fe013c04d809724d61d6c904825b161e05ea04dc2bd0079013e01e8047801a049201ec1e70752013c01e84ef003a005401f9293040653aca2781f0807b00f402781e7002a0044046884304b649ac71f8047044e1eec925818f020a0d6c852404f85ba352a01ec011011a11ea00ac6f7002a00f408e40478022011c44e403d85fe00562df8015002208a401e81fd040500f60fe85270c8e0c6417d8529079a0bcc0278c6b0daa00f40088229222e037c24281e92139013e2938529079a0bcc32383190dee004404682a90a960e4c80781f3090900560088229025d004e05a80da8023026c00e828d0026003404d800b01760b1c00a8059002610941c383a9044a179401a808d031e3de40084013870e026c00a82250026013c0e48f12809f026c2f2803510b621cc1c3838b0752002c05d82c7002a007402c8013010a023406683eb0466039c129804f16aa30145ed81c50426463205dc0470137005404d812f070e080c0bb816f001a02ec0ef842524d6004c042808d07520e2ca5594252466358483480c3032a292c34280b701e205745e3417781360e1c10180bb24a905be25f909c8137004c49f911700f605bc04d828c82df092c146416b9dfa0d246c84163803a096a0aed3330e363fcc82e87ed22261a345ec414b828228b2066cd89006a17bc066814b062a5042066cd8902ba020c11b85bf0b8a0ea49aa80cd000e129c0a58e6702c6321a066d4e9001a13840668ede82c7052c18a8fb882bb001c6c4885b02960c542f287e5044a01140ae82ed0a6224141bd838b027a130c36186cb2012086c1ef81be82bb3624003814b0b560c2400a80131cce07241c580331dce52e477282991dc1052e0a58ed6829b49ec1f0414b82c6362209bc0b7027204dc13e4113a832042a06ac0d50bfe2f9c4428381188503562ff8e050bfe044c00386a728aa1bc40a58647045a19c4983888129220bb40e9838b070602a41bb91b9074e378c12b819b01aa045c25c83c2829717fc37892cf02263f1480084df038501ae0358072824b00740974037806a00da090c1db05bd047e25f8272823b02342e3409983160262086cfa50915040e1bc838e81e310e41ed40e1840a082a06fc08d061503461238200818316a417c40af922246c408390d6815303041b540a785d60a5414b8186804b006c429802506e1022e9838af080d70ed405740679ade047c70a404f9d5218d4117401fa2025332003c01f00d60234a5294530712007c046806b009e139c003801d25d60e340d44007803e01ac003808d009e139c9de84ab064a04ba027c04f003e01ac1c68379011a0e24a5280a7000e19549b2842517ce0e14a55808b06ba10340c780d5066e11040048549023a0344a4486cd00cd022ea558457260e1d640859419174e2ebc2328c06809f007c035808d000e195405394a52ac5001e053801f00d60234a528007074a013a003c0a7003e01ac04682ed0116074c88a8c510b4e001c2028627205a02a402a835d0712053406f86fd036606e455b40a9803e052a045c0a70176063c007808b025e0c4c18e408b803e01ac04680a70176063c1c68379071203141c282ed0aa2109402a8487054a301c63d86d70546065c8a68ebd11c6022c4ec40a7870a09b2037c01d051901ae03a808d05da15ec1c4806f0de20ccc0548f8502d64c7c0358373084a4c1c338808d05da24d405388810a22007c0468551070a5094a5580e1018a394c2d980f105b1038616b9070815317dc34a835901c101be04685690af60bb4298806f031e10141c2826d23de1434092406f811a14c400f82ed018a003c1c2838d06f20e541c4808d054a09b47718cd31e0a3cc478e8de9074601bc1838f3903c61e2c3cb83610a7214ec0de401f8152007c2bf85811c5d02a612684eb03b202a4081828102421d6c31282f4820702a404684eb03b209343e182ed0ada44541c8812104f20c8c11a40a9870a02a4064c01d018d02a600f8389011a0074298824f18f651dc6038e0705fa057428c401f811a15fc2b682ed003e01542c09307071a02a408680c904a205bc17c85a3064a05dc1cb821d02062ab20b7c0a90519032604680a9070a08c414640a9811a0bb400f805503b202a46b5893506c6063406482cc81530934046838507124c1c2b682ed003e01542c08245031e381c0b782f90b4602a20b7c08d070a007c02a82451c0e063c126838d07124c1c176858117ce08ec0b7832f05ea19d41cbc0c713cd05be0ec816f101a279a054c1d905f20a14186832f258e02a44f34245811a0bb41269115070a02ec11d410d811a0434925423b803a495200fc3850476023400f423b847602342988245031e003c18ec08d048a063c06282fd07120e341c288b11ca6)) (q (ReplayFast.packedGroup 6 0x53347e887e714e21f4c06786a9037a0d5c07b8171153a029c54c84631f9248942348a8b1ea605b42ea9378814f029c6df40ab85260164261800f012e065421c8fd114e206f407b8171153a04ac053c463153102362da94cc807718a401d4081ab0201c203bc40f1231019e32f80672516567c5ca90450c1618243aa40678eea1bac945865f2362567c0ce82db172a1f1484285cb0321016e10980408027016c009404f8c1e0abc28f863e809b001c01e4041811a095a01dc523022500d60c68ee28043024c077843f178a00d45e6803b146204ec239802104ba01045c18b950426070414e92168083008401a8bcd01262f1401d8a3102764ca457d4021806a2f3404980ef178a00ec51891930fce417459a858d016e097c10992c501de2cd42c68035179a024c5e2803b1462464c3f3905d08e6229c494892b02764c4401080870fda204c3759273016e097c29b81370aaa09840208bad24461dd45c1891503ca067201dc035179a024c0778bc508fe2eb423790b50fda204c026858b261e00ea026cbc5012603bc01a8bcd175a11bc85a87e9101611fc5d0914d17060ee401dcafb015a4e8201ac2e3178a024c07780350cce45441ab8ba1053a11c45d6403588fa024c0778bc5175a11c485a87ed1fe642c402c80d7032a025c04282488007163405b82eb014e000a004c009000e210c75f8077046600ec08f82c7006a0dec0d8838b05ee30840a180710bde083a01dc12f0012001c75f8843007a08cc1c3803b00ea09cc1c586a7001a381c12181348077002400388431d7e01ec14640098012001c1198de51be600ec4568077003a0cd2004c007009e0074004804d001208cc601404f801208cc6018009007a08f400e803b04660e1c0278d6f1b32360c6c6904d115a054c1c58d97015607dc6ce82851b0d013e004803d047a007401d8233009e3af40b788ac809f002401e823d070e00741c590ad119e4162004c009009e00fc0f4404f807a0074123803f1c0d0026004803d04664cc424781fd200a013c19e8de1048e3baa004d307108600740338233024a378c27785ff001a3704aa380090102063c703889d057502062fc8125001a0824060850d24a9019e06a812500ce122401440679086007401e9005009e0cf40408d6100ce3bac0688de081030a24092843b1bc608cc6288081072601fc44e90b10a0a0f3c9b64125824a001c42141e9803a31ea027c04f1b15079e88a807083c70d9c03841e18b0e453a0e9ce7503a6365c1c38c071e0607841a38f2883c33c0c006833883a739d40388395000e00f46f392bb0e721e5c7d58f1b06ee0e841ba906882270a9406240118022044a07bc01101ed014e00880528393004417840eb802203aa085c0110215031600880c4838b004411b40f9802203e2054c0110151070e0088222837f00441f64171802205c20dec01106d906e6008821a83530044a4841a58022074a0cdc0110e6506660088854832f004431b419580223e220c6c0110d59061e0088fe682f70044482417780223f120b4c0110cc505760088d6a82b300449e3413f80224eaa098c01117690476008852c8213004437e410780222cca082c011173d040600881e081e7004451740f180222d7a077c011179103a60088bc281cf00445c040e380222ef2070c01116a102f600880bc81bf004459340dd80222d2a06cc011141902fe0088924817700445e540b980222d4a04ec6871de900a6014809b839a0a3204cd24b001d00a604c803f1cce39ec31984cb070e0e0c6e58e75013639c41c2803d0d0a0dd47378dfb28e200a41fc81090942399440d93f70f2e02fa04dc099007e0e0c73a83871b96399c73d8633099639ec6fd85c921de24c204cc03f1ced025e0088530808f0044023408d8062094a038c01105d901361c38e06808f04f41764031807602340188047009a1bd4142824f013a0e2c76a80d500ea475c779876d154d01360468047049600c412786f5050a025c06a807509de0e1c1bd838b293e073c04c8425001a0a84026818f289209642dd8f9f01b90136008804d05d9011e1c5837b011a00c4127824b007e0044142803d09de08cc0e7949f1bfe026447d9293260e3e340238071072a0bb2023c68b008e0fdc75a8ecb16b23b5a023ce0d1c1e2d64708403186f602340568047002200fc018824f011a092c1c582ed002203ac01e8233072a4454061801d0b1a026c14280710d1629040ad80a281371bd4008809701aa03ac0128b8b28563e62018c03f049e00f41258eb30a6e384c1198ee909a600c441a80ad0f161e3c3cb88050abe19fc04d8ef3051e10fc94d837b1dd9026e242837f087e4a6c7764097850a4312046c24f027e093c046838b01cd0236008808d01d63ddc056824b010a29041e08bef034a025c06c90cb1fe60a3c3c192c5171a41fc17e8bae812f0f0405b80b9018644545e9408d871600fca5540718b762112027c2471ac900f600880151b3600f4796834706960d047838f371fb63c5201ec03d007e00f471080151b363b9473c8205009e3cdc03883431e2a0e1c1c18deb1e66038407981591e4a3cec0748100809f00546cd8ee51cf2081401e8e21001a3cec9428deb01e60e0c799403d9dca00546cd8f0705663cdc0068311007a39e410286cc807b0044710801505663cdc0068f3b2466131c2808f0709ca) (ReplayFast.packedGroup 6 0x6f4994831f04d602bc1a6402f82d202ec03e8b371156533200dc067004e05a403b92ed035a006c02e849d0fda3fcc06d80b1010a03cc51292370b4e00ba042c077004e05a40d6849d0fda3fcc06b8085085d019e0138077035a006c0b4805d012201c424e90810fda1b2c7f980db016202dc1be8067020d02460798a05016e007a03bc01b00120a0c072805f828a02b423f91408037009c0b4805d0036017c080807d126e1fb440985210f4a377418f81bd0431017e013816925da006c02e849d0fda3fcc06d80b700be02ec5d18b3706ce1aa4033c31f0a421e9202fc01b004e05a424e87ed1fe6036c05b80b100ba1fac3d192ed00be019c290834f020e0c7c0de406780ba0c142908027001202fc07c95a3020a041c8d480e680bf009c2398169003612743f68ff301b602dc05892ed00b61e94017c31f005d016e2c292d1020a169c083402f86fa01c2013c0a500ba03a40a5801b004203545e386df29862cc4ae28b9d00c214840048af7021611d4017802708522ecc261831f00b6017c5bf83f307de435c8ae8350804f00840a5805d01d214840528061003603545e386df2b8a2e74a618b31021600bc01385a7019e36541678654805f029406a8bc701d2006c212802f063e1aa40de8357177645543eb87d90f9a3fcc40980db0f62060435c84c327122eca017c425014a03545e3801b01d20d4c3cf87a70f461f24391881101b61ec40c086b9081610ec5d940278296008405280d5178e042c23a805d003603a436f95c5173a530c59885a700c214840a985e3004e109419286450cb600bc18f83530f42202c8428a1d23fe059c3a8402f804e003401086010bf2052c05280d5178e042c23a805d003603a436f95c5173a530c59885a7019e1484030800915ee001c0178171061a08ac6df4027804217e42f1814b014a03545e3810b00ba03a400d86df29862cc402f8171037a03dc01383cb07a9017e0a58021014a03545e3810b08ea0174074801b0dbe530c59895c5173a0184290815300122bdc18f805b16fe287409c865f22d21a4441c87a306a20fc41a9405b843a47fc47d841a809f00240d980c715c500ae07f90c88043016c0ca805d00ce00940158bc501de00844948a310dd6530cae28bbf1e22018459a8ba12a9a22347fb92d5283e169c06787eb016a02cc04486b50f461bfc44783570032354c1d383bd0f2e0c7c3c5883506a100ae09f809300ce009402d8195000e017403b80e9145a530c598804f063e017c0e88b7f00561094218823f1b6608ac097402b81d201841a9879f0f4e1e8c3ba87c90e9a1c8c40880db01ae50a42d982cb03021ae42058bb3205a36cc13881df0ab63924015820c80bf025c11c805c809f01dc02e8067004a016c09f80e92b8a2e74a618b31019e28b40498195012e1aa41ab81e301ee05c45dd836900be2d74a3f8f430c1e01840278a07105620b441487210ef61d3440980d722aa08440f0942880bf4d7447f805f17661a84218843d1f5101de02d805d027e024c03389390e620c7c03b80f101e6027408380b70121027603881d1037a1aa407380e306ae19a203bc09700ba24e418f843900c24e543f587a322b20c540388025032a001c004801f2856532405885850bc60e9c0f183770d4e042469e8dbf1f52007442d80771d19024e02d8195012e01740048af715f603e403084391b32532400e814880cf016c0ca809700ba00240a081b1035a019c57d81c301f201c449c806129860c7c6cc8ad102ca3f2a033c09700ce01be0d880c7003a216c0b294a700dd019e003805d00ce06ca02dc195012e001c02e80090506024c02d80c700cf08ac0c7405b8202029421c80090506001c02e802501ca4e143f587e70fd21fb441287d30e5a202c409804f1bba053c10c81d104d604e4033805b0c72178c353847d08c20274039405b88724e143f387750c0e1acc8bb827100b60b02033c26b01ca040437582b900fa0c841818066813b4d740048283000e032c135922506ae06d40c1875b03d609fc25186a70706048202fc121094607ac3e7405d813a2a6c062805d0c52065402f8aa5153e10e41498fd114e2002452d93950fd61e8c04b8071014e0c7c196832b07420d340da83150242128c43d91fe813b031402e8629032a017c5528a9f08720a4c7e88a71272a1fac41287cd000e100438385e30d4e05c41cf831f23de1d6c1b7405f953e031402e8629032a10e414981ad0cfe06fc3f68813012e532404e85b280bb003c14980d5154a2a7c0608a9b085a002452d80ab00b2031c4ed8473018a1bac16887e910161cb43f387752a9e2a5c02f805d035a228454c80a1153a043454591b12516435c488959f04e203fc2f183fb00320d9c145803f1df9043645088a305260314994810d14e10306007843b153e2304055c293001e0354552800914b603140d680ab098610ecaa8831f07662a64219846f271646bc3f585110f461f1c71b834f01820ff2055c293001e035455280c50dd62a6c21682d12a9e007c3f587e7152e05f405b87cd0fa629c4055831f23de55041b740c1862a0a4c06a8aa5018a06b400384c32aa20c7c1d991f703122a5c54e8a99086611bc1fd88a71fee0d9c5388085072611fc227844d13b6244488e8a8a814f029c261800e81571aa40de83570b2a2a72053c0ab052618a421c803b012e))) (q (q (ReplayFast.packedGroup 6 0x17c21d8063040e008402e937902a1018e0cc8ee280bf47bc25281cd00ba081ca08405da936514202dc00722c612cc2e94059800e010c17e8001001200cc0e68255007a016402d807f03ce49d202dc0f9031a3af47718de9056220c4386826e80b309541ce807f012d010e01981c5031d00ce0198059039a0332019c2bf005e07342f28b5b0066001c2f287e5001207e41c5837b00e20d7c36186cb037206ec01e903b1d3100aea0c8000803f0004a0c80c506360104109808c801f003c00081dd053607bca9f84351c8e0a7c06582408033031400086ed011a14cc83b8a4720ba032c3be944928c1004e17e801903ea007c00c800900b601842908013000e2b54056802b02c63662015c0130032002456a80ad038a2272009c01f00b6000400c8007141600f406188e511ce06ac0098b4f01aa2d341588c5d086e1d7a009c52100c206ac37691a705c215542a984750f0a1dfc89990570e5e1c8440586b50b12021c044801301b61a440be85e70056058200fc0dd0033000402d801901ea038406a80b90826036400f941905aa0c0406f4019800e00f4000800900b6030c02e8019075a010c0eb8063086603548a584131c8e2ca2021c3ad055611c40d794f7216a1fac3f687a30e963fcc03085210866019c1aa80911f760c5c2c3914f0abe083402188028033016c00080c300ba017c18081b100ea01c40038001001200642129419042a010406382f702064fb4134835f05dd017e5078433075a0354a0c82ab14220b54500914b140501760d7851f056210d41b287291226034a02dca7700b60bf4000805d001e017c53d807513aa01ac8f18fd305a60ab453780cb14d901ae02f8a7b00ea275423880c280bf0bf4000805d00b6104c4ea802100be29d47e9405d81864c1c000805d13aa01d453d846f23c60b541808a6e80bb104c06a8a7a80b7002452a402f805e057a027c00d051900be2448096805b032414640278012008404b80348043054c00480970042063457180750362013c08c935d000e0424038803d1c3e007442d81331cee13540fd8f2307a24c740a284e9274100860c98007009e01bc1158f46803f109400cc12f00160f4a00bc007010100060138001084a00bc00c8a27085a06c45d2821f002e0ad200cc027003e008400c802d035a00bc5d7925f0fce1f4ca0683b300b655445d2405b804e10b4000402d804e0004016843301d500b60108009005a00bc045805f174d00be0138433000100b60138019000200b42198bae805b009c00f801902d20004010805d001210cc01687ed10263fcc3f587a3035a468c0458a27018611cc216806101221484ae28453174a036c02d84c301620c7c1a887650f16401c9978b9522de2de2016d0b5232611bc513401f8002009c21981ec80370ba430a81848033035401040018042035400f802702d20004012801b1a7a12643f387b50042017400c80bb146600bc5e08baf005a2ee4aa884c327ee0c7c871930d0ea247fc5d1402d8fda204c3f387d308d6148416540198002006c242802702d2009469e84990fda3fcc02e8021003e004c40987e90e5a1f9c3ba87eb0f9a001c004801901c628ac57a891d123e2e9c8d18b2f005a01ac2618bb101ee0244229852101124b5403b86b916fa044410e91ff00da08ac08a406b81c60c7c033c061246d00b600d800101c6007c0138169004a0174ae28b9a8033007c01381690002006c69e805d00120064012849901e61fb47f980850121006600f802702d20004012801b1a7a12643f4872d0fce1f4c3da802100ba00248aa940d06ae0eccaa88131234600648918af3165a00b45cc806716f624441f390d680cf452c033401980020094013816900ba006c69e8499003e1f9c3e9940d00420eccaa8813122aa1fb44098ff3174a0efc03089170026422c7fb80890032114a033c21d0b9d00b697685452609007e01381690002009400d8d3d09321f9c3e9802100fa01cc072940d076607b4aa8806a8003054c00d802700ba00240008187064e322ca66852100c21fac3f6801f0f463fcc40980b306aa024446684528003054c00d802702d2017400484950fd61fb43d187cd1fe6204c00080e3178201cc48e891f0a42019c0d680612b8a004c0488fe5003e48dc1aa86b90b1202cc01686c723764b343898111065100060138169092a1fb440987e70fa61fac3d18021000e0174004800102e6068c0d6805302020a0c03e80c70a423774056915300b208641ab835307260c7c0b84001804e05a424a87ed10263fcc0a9805d001200040488101050637740568219011e0164063408f80ba04042908027246e0c7c0b88d691bea023c6fb409180c2035a000c02702d212543f68ff30fce1f4c3f587a300ba002400081010176018432e908b01b60414058817d016e02cc2258449020e0d5c2d383a7063e0d4c1a7851b067e1b1c1f18efe8003009c0b484950fda204c3f387d300ba002429084531fca162c04282b9054e01f400080670e261e5c3fa8fab088a0eec0f640858a423f942c3858b092a1fb440982cb0fd61e8c030801f06aa05f4059844b2376407495a40678a2e15542d9401b80ba006c030806680ef11cc31d90d7172a46c4076819e80cf006c02c802702d201740048101050601f429080c7004a0394190849d1fca1fac3f387e90b1a1e8c3ba872d0432) (ReplayFast.packedGroup 5 0x6dc1808fb28007035400a801d03b60764097893f087601c4001815d033606a408e864f015209d4161809500ad000e00a801d025e001c01e9307005a009421d8425007e00c400080d5056e31ec051925528ee47bc009818f2a82031400f86ed158e27840ee8a850d02055400140158c52008c00a828b008600bc0bd817920fa051c00780fb2012107426181c9025d010e1458015004618a432a8029061e10ec0bc8147079e003a020c1e308fe0e4a002c0050269004e0d28012806f097408b4035800a39da019c0051cd500ae0028e72804700146fd4019800a39d200bc0051ae500560028e7a801f39c4002c1cd050e00141c38009000a00bc00781cd24962274003825b044e11ea002c005001e073400b924a800b001400781cd002d001600a8425000a003c0e6828d05fa175c00c800700461b740048001084a09dc0d98a5914ca0754169802a8047001421281cd051a175c00c80230ea2003c49f955504b6010482a8265008d008e0e6828d03d6001c12d8041044209fc03d401985fa003c49f8009039a377c632826709ce13cca1f86d100f61d6c12d889d038d005600794c0800b005400781cd051a0c040d881b3127e001200bc2bd0519005617e8009001e0734146812f001a492c00a8017000e0064571803480330734007828d025e003492581cd04b600f4007802300120e2c1bd8e0703a61a2c81d816b1e39005e2eb8009001e073406a86010876124c03881b705920f3c0e98325102a089c08782c513cd005600981cd001e0a34097800d249603142c6842504e209dc3a481a3002a0264703942b28910056003800101aa01fc00f8508801f00cc007927d0051003e00b8007039a003c00a807500e20a340bf8019009611ec03c82c6802b005c004803301fa1ce43cb800f000e010c00a8071072a0e2c1bd80370362423c0e591fd084a09ec81840378012005c163803704e601a40e7806506c21c3c77e40438012003c0038017039a010c0d8908f21ea11ec491847f004e10ec3b54043801e001c00b81cd08f600660048226801f010c00785e50349003e02182fd015a001c00b80130092011402082132afe006400740458086026c00380448093026c003804301aa011603d80408087001c0e6825a807300e43ef812900a500ce0e681c500e21f940228225027a1b0c36581b90519005e01981c500ba04a40c5804300920bf40e68059000e00cc43d800b00b6216c9f9814d00be014475584212886105c00b847d089a08b4084807f09e6202202ec04300920bf40e68059000e00cc43d800b00b6098c42d814d038a0174093811b00bf47bc789405d825a10940d08009039a)) (q (ReplayFast.packedGroup 4 0x53dc01240038006009a02ec0030245016e00181fe80b3000c1134057800603e202ac00300fd014e001827a80a3000c04f404d80060752025c003034d00de00180368093000c0c640478006110a022c003206100ee0018ae28067000c163403180062baa016c0030e4d00a60018a6a804b000c58f40218006296200fc00315f5006e001826e8033000c53240178876341200ac003001203e4212829115ba31845828b031616533434187ef003500460ad8018800700440018097002a00d477a801d00620a146f48e1f1dc6055c00b82fd0a3200fcaa48d05217900560018113054a00ec05e8061002a00740188d8b1aca362400b8d6f02ae065a00bc003211e008200ac003022600ec15280bd00c2025c0c78017045601540018097006a00ac0898345029a00ca008c003012e00a41468031003a000c04b8c7b056e381c051947705fa055c00180970042065c78280d10099003e1a2927d0065000e001800f005e05ec0bb800d09c2128c0ac850118d2020c7ba8046801f000c2ff9307001e00740188285007e31ec92a8e0702ea028ca1e81570ea2063c00980c7000e007c4f0400f800617e498385ff004600d400a800700220014330825a800b001401982e507ca003a008c0eb0a42004200ac035005604bc1a280390065004600084250022) (q (ReplayFast.packedGroup 3 0x141c01b4003809e0006000812f0012007401a8049003a00d4000802b001e1952000c4250012001c0028011007e42c449f800100ea42740d98003082a005c18084bf031e01040234001800a42c4000800900b6109402b804d002a006400d94230ebe012a00dc009009a0064000805d056200ec00d9419003e4e1c018401980120004016801929ee5064173802905a600ec9c38020802b004401f8005001203540288017180e063c02c4011800a109401180092496011400880750602014a008c009009a01640084005800e00f4004805700021bb400e8035004601242d680550876035401c8043002a17e4002401f803e) (ReplayFast.packedGroup 1 0x5fa00040018097025e002c04183d30065000e00080970002003401780090c9e10ec02a800309ca066c0ae83730026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29491 : (runProg 6 (evenMask 217) (s29491,get4 s29491 0) p29491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h84 h88 h90 h92 h94 h100 h102 h104 h106 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29491 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z979,Z5089,Z979,Z979⟩,⟨Z2189,(R Z5869 u112 112),Z2189,Z2189⟩,⟨(R u90 Z3006 90),(R Z7048 u74 74),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z239 65),Z4144,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1277,(R (R Z5240 u84 84) u106 106),Z1277,Z1277⟩,⟨Z2384,(R (R Z6180 u24 24) u88 88),Z2384,Z2384⟩,⟨Z3182,Z7251,Z3182,Z3182⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4468,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5394,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2623 113),(R Z6503 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3318,(R (R Z7526 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),(R Z4772 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1960 102),Z5660,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2799 102),Z6777,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3616,Z7744,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,Z5136,Z1053,Z1053⟩,⟨Z2240,(R Z6032 u74 74),Z2240,Z2240⟩,⟨(R u127 Z3057 127),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z287,(R Z4209 u84 84),Z287,Z287⟩,⟨(R Z1388 u92 92),(R Z5265 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2511 49),Z6255,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3225 u94 94),(R (R Z7317 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z555 79),Z4536,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u36 Z1770 36),(R Z5436 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2666 36),Z6553,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3397,(R (R Z7553 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z757 79),(R Z4809 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2004 104),Z5730,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2847 127),(R Z6824 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3653,Z7767,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1093,(R Z5177 u106 106),Z1093,Z1093⟩,⟨Z2300,Z6096,Z2300,Z2300⟩,⟨Z3097,(R Z7139 u74 74),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z328 79),Z4264,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1473,(R Z5305 u84 84),Z1473,Z1473⟩,⟨(R u113 Z2538 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3249 127),Z7449,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4656 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1827 36),(R Z5489 u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2731 113),Z6611,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3495,(R (R Z7640 u92 92) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4885 u106 106) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2104,Z5746,Z2104,Z2104⟩,⟨(R u104 Z2897 104),Z6880,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3703,Z7838,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4005,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1154 u24 24),(R Z5202 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2348,(R Z6132 u74 74),Z2348,Z2348⟩,⟨(R u63 Z3136 63),(R (R Z7188 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4348,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1516,Z5349,Z1516,Z1516⟩,⟨(R u113 Z2569 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z694,(R Z4712 u112 112),Z694,Z694⟩,⟨(R Z1894 u38 38),Z5607,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2779 u38 38),Z6712,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3542,(R Z7683 u92 92),Z3542,Z3542⟩⟩,⟨⟨Z922,(R (R Z5069 u84 84) u112 112),Z922,Z922⟩,⟨Z2143,(R Z5841 u106 106),Z2143,Z2143⟩,⟨(R u113 Z2958 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R Z5095 u106 106),Z986,Z986⟩,⟨Z2212,(R Z5959 u74 74),Z2212,Z2212⟩,⟨(R u63 Z3019 63),(R Z7062 u74 74),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z258,Z4168,Z258,Z258⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),(R Z5246 u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6199,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3196,Z7282,Z3196,Z3196⟩⟩,⟨⟨(R Z484 u26 26),Z4492,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5401 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6515 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,(R (R Z7530 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z742 79),(R Z4781 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5690 u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z2811 63),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3620,Z7755,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,Z5142,Z1070,Z1070⟩,⟨(R u36 Z2244 36),(R (R Z6047 u24 24) u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3071,(R (R Z7113 u74 74) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4225 u84 84) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1393,(R (R Z5288 u84 84) u112 112),Z1393,Z1393⟩,⟨(R u113 Z2525 113),Z6287,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3229 u94 94),Z7356,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u76 Z609 76),Z4545,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1791,Z5453,Z1791,Z1791⟩,⟨Z2684,Z6559,Z2684,Z2684⟩,⟨Z3418,(R (R Z7557 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z762 15),Z4836,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5734 u106 106) u112 112),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2855,Z6839,Z2855,Z2855⟩,⟨Z3661,Z7787,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1100 u24 24),(R Z5187 u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2318,(R Z6107 u74 74),Z2318,Z2318⟩,⟨Z3108,(R Z7159 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z341 79),Z4296,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1494 u94 94),(R Z5310 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2542 49),(R (R Z6383 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4664 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1834 36),(R Z5493 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2743 113),Z6623,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3506,(R Z7648 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4894 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2122,Z5750,Z2122,Z2122⟩,⟨(R u49 Z2920 49),Z6902,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3716,Z7843,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z194,(R Z4024 u106 106),Z194,Z194⟩,⟨(R Z1177 u88 88),(R Z5206 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2354,(R Z6140 u74 74),Z2354,Z2354⟩,⟨(R u63 Z3140 63),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,(R Z4356 u112 112),Z406,Z406⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5360,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R (R Z6450 u92 92) u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z719 u74 74),Z4728,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u102 Z1900 102),(R Z5636 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2787 102),Z6727,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3559,(R Z7689 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z960,Z5073,Z960,Z960⟩,⟨Z2147,(R Z5846 u106 106),Z2147,Z2147⟩,⟨Z2976,(R (R Z6956 u24 24) u88 88),Z2976,Z2976⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z996 u24 24),Z5101,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2219,(R Z5983 u92 92),Z2219,Z2219⟩,⟨(R u63 Z3031 63),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z272 u38 38),Z4184,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1343,(R Z5255 u84 84),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6215,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3200,(R (R Z7307 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z525 15),Z4508,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5408 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R Z6530 u94 94),Z2647,Z2647⟩,⟨Z3328,(R (R Z7535 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z746 79),Z4788,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1969 102),(R Z5704 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2823 63),(R (R Z6798 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3637,Z7759,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,Z5146,Z1075,Z1075⟩,⟨(R u36 Z2250 36),Z6062,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3085,(R Z7128 u74 74),Z3085,Z3085⟩⟩,⟨⟨Z300,(R (R Z4240 u84 84) u112 112),Z300,Z300⟩,⟨Z1412,(R (R Z5295 u84 84) u106 106),Z1412,Z1412⟩,⟨(R u113 Z2529 113),Z6343,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3235 63),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4624 u106 106),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R Z1812 u100 100),(R Z5460 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6568,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3458,(R (R Z7561 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4852 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z5738,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R Z2881 u24 24),Z6850,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3668,Z7793,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3950,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5191,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2338,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2338,Z2338⟩,⟨(R Z3119 u92 92),(R Z7163 u74 74),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z349,Z4306,Z349,Z349⟩,⟨Z1502,Z5316,Z1502,Z1502⟩,⟨(R u49 Z2546 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3257 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z669,(R Z4680 u112 112),Z669,Z669⟩,⟨(R (R u36 Z1841 36) u40 40),Z5506,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨Z2753,Z6667,Z2753,Z2753⟩,⟨Z3521,(R Z7655 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R Z886 u26 26),Z4903,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z2134 u106 106),(R (R Z5819 u106 106) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2940 113),(R Z6920 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3722,Z7852,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4044,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,(R Z5211 u84 84),Z1235,Z1235⟩,⟨Z2361,(R Z6158 u74 74),Z2361,Z2361⟩,⟨(R u127 Z3154 127),(R (R Z7209 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4424,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5366 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2577 113),(R Z6463 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7517 u24 24) u88 88) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4753,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1911,(R Z5648 u112 112),Z1911,Z1911⟩,⟨(R u102 Z2791 102),(R Z6738 u74 74),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3582,(R Z7722 u94 94),Z3582,Z3582⟩⟩,⟨⟨(R Z965 u84 84),Z5080,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2151,(R Z5850 u106 106),Z2151,Z2151⟩,⟨(R Z2989 u26 26),(R Z6989 u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,Z5127,Z1046,Z1046⟩,⟨Z2235,Z6015,Z2235,Z2235⟩,⟨(R u127 Z3049 127),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z281,(R Z4191 u84 84),Z281,Z281⟩,⟨Z1356,(R (R Z5261 u84 84) u106 106),Z1356,Z1356⟩,⟨Z2477,Z6223,Z2477,Z2477⟩,⟨Z3214,(R (R Z7312 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4528 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u36 Z1727 36),(R Z5414 u112 112),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u36 Z2661 36),Z6547,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3380,(R (R Z7541 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z750 79),Z4797,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1993,Z5726,Z1993,Z1993⟩,⟨(R u127 Z2837 127),(R (R Z6803 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3644,Z7763,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1083,(R Z5173 u106 106),Z1083,Z1083⟩,⟨(R u36 Z2259 36),Z6087,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3092,(R Z7133 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z309 15),(R Z4246 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1447,(R Z5300 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3241 63),(R (R Z7403 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4640,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1820 36),(R Z5481 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2712 49),Z6591,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3488,(R (R Z7565 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4856,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2087,Z5742,Z2087,Z2087⟩,⟨(R (R Z2885 u24 24) u40 40),Z6855,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3684,Z7834,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,Z3980,Z141,Z141⟩,⟨(R Z1127 u94 94),(R Z5196 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2343,(R (R Z6126 u74 74) u94 94),Z2343,Z2343⟩,⟨(R Z3123 u92 92),(R Z7168 u74 74),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4324,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1509,Z5340,Z1509,Z1509⟩,⟨(R u49 Z2550 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,(R Z4696 u112 112),Z689,Z689⟩,⟨Z1885,Z5597,Z1885,Z1885⟩,⟨(R Z2774 u38 38),Z6683,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3531,(R Z7674 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u90 Z907 90),(R Z5061 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2139,(R Z5834 u112 112),Z2139,Z2139⟩,⟨(R u113 Z2952 113),Z6942,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4126,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1264 90),(R Z5220 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2370 u38 38),(R Z6168 u74 74),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3165 127),(R (R Z7213 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4452,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1630 u24 24),Z5370,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2609 49),(R Z6483 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3297 127),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4764 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5656 u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u102 Z2795 102),(R (R Z6765 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3596,Z7737,Z3596,Z3596⟩⟩,⟨⟨Z972,(R Z5084 u112 112),Z972,Z972⟩,⟨Z2155,(R Z5857 u112 112),Z2155,Z2155⟩,⟨(R u90 Z2995 90),Z7032,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,Z5090,Z980,Z980⟩,⟨Z2203,(R Z5870 u112 112),Z2203,Z2203⟩,⟨(R u90 Z3009 90),(R Z7052 u74 74),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z244,Z4148,Z244,Z244⟩,⟨Z1287,(R Z5241 u84 84),Z1287,Z1287⟩,⟨(R u102 Z2394 102),Z6194,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3186,Z7252,Z3186,Z3186⟩⟩,⟨⟨(R Z481 u12 12),Z4472,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1659,(R Z5397 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2624 113),(R Z6504 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3320,(R (R Z7527 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z737 15),(R Z4773 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5661,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2801,(R (R Z6779 u24 24) u88 88),Z2801,Z2801⟩,⟨Z3617,Z7746,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1057,Z5137,Z1057,Z1057⟩,⟨Z2241,Z6034,Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4211 u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1389 u92 92),(R Z5266 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2512 49),Z6275,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R Z3226 u94 94),(R (R Z7318 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4540 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1771 36),Z5443,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2667 36),Z6554,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3399,(R (R Z7554 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z758,Z4811,Z758,Z758⟩,⟨(R u104 Z2009 104),Z5731,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2849 127),(R Z6826 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3654,Z7768,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1094,(R Z5179 u112 112),Z1094,Z1094⟩,⟨Z2312,Z6100,Z2312,Z2312⟩,⟨Z3099,(R Z7144 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z334 79),Z4268,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1490,(R (R Z5307 u84 84) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2539 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3250 127),Z7457,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4657 u106 106) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1828 36),(R (R Z5490 u106 106) u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2733 113),Z6614,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3496,(R Z7643 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4886 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2105,(R Z5747 u112 112),Z2105,Z2105⟩,⟨(R u104 Z2899 104),Z6881,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3704,Z7839,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4007,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1167,(R Z5203 u84 84),Z1167,Z1167⟩,⟨Z2349,(R Z6135 u74 74),Z2349,Z2349⟩,⟨(R u63 Z3137 63),Z7198,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4352,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1520,Z5350,Z1520,Z1520⟩,⟨(R u113 Z2570 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z695,(R Z4716 u112 112),Z695,Z695⟩,⟨(R Z1896 u38 38),Z5630,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2781,Z6715,Z2781,Z2781⟩,⟨Z3543,(R Z7684 u92 92),Z3543,Z3543⟩⟩,⟨⟨Z937,(R Z5070 u84 84),Z937,Z937⟩,⟨Z2144,(R (R Z5843 u106 106) u112 112),Z2144,Z2144⟩,⟨Z2965,(R (R Z6951 u24 24) u88 88),Z2965,Z2965⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,(R Z5098 u112 112),Z990,Z990⟩,⟨Z2214,Z5963,Z2214,Z2214⟩,⟨(R u63 Z3023 63),(R Z7067 u74 74),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z261,Z4172,Z261,Z261⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),(R Z5247 u84 84),(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6202,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3197,Z7284,Z3197,Z3197⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4496,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5402 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6519 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3325,(R (R Z7531 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z743 79),(R Z4782 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5691 u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2814 63),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,Z7756,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1071,Z5143,Z1071,Z1071⟩,⟨Z2245,(R (R Z6048 u24 24) u88 88),Z2245,Z2245⟩,⟨Z3075,(R (R Z7115 u74 74) u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4227 u84 84) u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1399,(R Z5290 u84 84),Z1399,Z1399⟩,⟨(R u113 Z2526 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3232 63),Z7361,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4547,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨Z1808,(R Z5457 u106 106),Z1808,Z1808⟩,⟨(R Z2694 u100 100),Z6562,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3420,(R (R Z7558 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z766 15),Z4838,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5735 u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2859,Z6843,Z2859,Z2859⟩,⟨Z3663,Z7788,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,(R Z5188 u112 112),Z1108,Z1108⟩,⟨Z2319,(R Z6108 u74 74),Z2319,Z2319⟩,⟨Z3109,(R Z7160 u74 74),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z343 79),(R Z4298 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1495 u94 94),(R Z5311 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2543 49),(R (R Z6384 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3254 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4668 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1838 36),(R Z5503 u112 112),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2744 113),Z6624,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3510,(R Z7649 u92 92),Z3510,Z3510⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4898 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2130 u106 106),Z5751,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2921 49),(R (R Z6903 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3718,Z7845,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4028,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1179 u88 88),(R Z5207 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2355,(R Z6148 u74 74),Z2355,Z2355⟩,⟨(R u127 Z3151 127),(R (R Z7205 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4360,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5361,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2574 113),(R Z6454 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4732,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u102 Z1901 102),(R Z5637 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2788,Z6728,Z2788,Z2788⟩,⟨Z3560,(R Z7693 u94 94),Z3560,Z3560⟩⟩,⟨⟨Z961,Z5075,Z961,Z961⟩,⟨Z2148,(R (R Z5847 u106 106) u112 112),Z2148,Z2148⟩,⟨Z2977,(R (R Z6957 u24 24) u88 88),Z2977,Z2977⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5116,Z1023,Z1023⟩,⟨Z2223,Z5991,Z2223,Z2223⟩,⟨(R u63 Z3036 63),(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z273 u38 38),Z4188,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1349,(R Z5256 u84 84),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6218,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3201,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),Z4512,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5409,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,Z6535,Z2652,Z2652⟩,⟨Z3372,(R (R Z7536 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z747 79),(R Z4792 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1975 102),Z5706,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2824 63),(R (R Z6800 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3639,Z7760,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z5147,Z1076,Z1076⟩,⟨(R u36 Z2253 36),Z6063,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3086,(R Z7129 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z302 15),(R Z4241 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R Z5296 u84 84) u106 106),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u113 Z2530 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3237 63),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z4628,(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R Z1813 u100 100),Z5461,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6571,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3460,(R (R Z7562 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z786 79),Z4853,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,(R Z5739 u112 112),Z2083,Z2083⟩,⟨(R (R Z2882 u24 24) u40 40),Z6851,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3670,Z7794,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3954,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5192,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2339,(R Z6120 u74 74),Z2339,Z2339⟩,⟨(R Z3120 u92 92),(R Z7165 u74 74),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z353,Z4308,Z353,Z353⟩,⟨Z1503,(R Z5320 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R (R Z6389 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3258 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z671,Z4684,Z671,Z671⟩,⟨(R (R u36 Z1843 36) u40 40),Z5507,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2755,Z6670,Z2755,Z2755⟩,⟨Z3524,(R Z7657 u92 92),Z3524,Z3524⟩⟩,⟨⟨Z887,(R Z5057 u84 84),Z887,Z887⟩,⟨Z2135,(R Z5822 u106 106),Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z6929,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4048,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1256 u26 26),(R (R Z5215 u84 84) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2364,(R Z6159 u74 74),Z2364,Z2364⟩,⟨(R u127 Z3162 127),(R (R Z7210 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4428,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5367,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2593,(R Z6471 u92 92),Z2593,Z2593⟩,⟨(R u127 Z3292 127),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4756,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1923,Z5650,Z1923,Z1923⟩,⟨Z2792,(R (R Z6750 u24 24) u88 88),Z2792,Z2792⟩,⟨Z3585,(R Z7727 u94 94),Z3585,Z3585⟩⟩,⟨⟨(R Z966 u84 84),(R Z5081 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2152,(R Z5851 u106 106),Z2152,Z2152⟩,⟨(R Z2990 u26 26),Z6995,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1048,(R Z5131 u106 106),Z1048,Z1048⟩,⟨Z2236,Z6019,Z2236,Z2236⟩,⟨(R u127 Z3050 127),(R (R (R Z7090 u24 24) u74 74) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4192 u84 84),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1366,(R Z5262 u84 84),Z1366,Z1366⟩,⟨(R Z2478 u40 40),Z6226,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3215,(R (R Z7314 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4532,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1737 u38 38),Z5415,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2663 36),Z6548,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3392,(R (R Z7542 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),Z4800,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1999 u40 40),Z5727,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2840 127),(R (R Z6804 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3645,Z7764,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1084,(R (R Z5174 u106 106) u112 112),Z1084,Z1084⟩,⟨(R u76 Z2278 76),Z6090,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3094,(R Z7134 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z315 15),(R Z4247 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1452,(R Z5301 u84 84),Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3244 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4644,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1821 36),Z5486,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2717 49),Z6595,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3489,(R (R Z7566 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z792 79),Z4857,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2089,(R Z5743 u112 112),Z2089,Z2089⟩,⟨Z2886,Z6870,Z2886,Z2886⟩,⟨Z3686,Z7835,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z147,Z3992,Z147,Z147⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5197 u84 84),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2344,(R (R Z6127 u74 74) u94 94),Z2344,Z2344⟩,⟨Z3124,(R Z7169 u74 74),Z3124,Z3124⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4328,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1510,Z5341,Z1510,Z1510⟩,⟨(R u49 Z2551 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z690,Z4700,Z690,Z690⟩,⟨Z1886,(R Z5601 u106 106),Z1886,Z1886⟩,⟨(R Z2776 u38 38),Z6690,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3536,(R Z7675 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u90 Z908 90),(R Z5062 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2140,Z5837,Z2140,Z2140⟩,⟨(R u113 Z2953 113),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4127,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1265 90),(R Z5221 u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2372 u38 38),Z6174,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3166 127),(R (R Z7214 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4456 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1631 u24 24),Z5371,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6487 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3299 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4767,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5657,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u102 Z2796 102),(R Z6767 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3613,Z7738,Z3613,Z3613⟩⟩,⟨⟨Z973,Z5085,Z973,Z973⟩,⟨Z2156,(R Z5858 u112 112),Z2156,Z2156⟩,⟨(R u90 Z2998 90),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z984,Z5091,Z984,Z984⟩,⟨Z2210,(R Z5871 u112 112),Z2210,Z2210⟩,⟨(R Z3012 u106 106),(R (R (R Z7054 u24 24) u74 74) u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z247,Z4160,Z247,Z247⟩,⟨(R u90 Z1323 90),(R (R Z5243 u84 84) u112 112),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6195,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3194,Z7256,Z3194,Z3194⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4484,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5399 u106 106) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6510 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3321,(R (R Z7528 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4777 u84 84) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5662,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2806,Z6789,Z2806,Z2806⟩,⟨Z3618,Z7747,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1058,Z5140,Z1058,Z1058⟩,⟨Z2242,Z6043,Z2242,Z2242⟩,⟨(R u127 Z3062 127),(R (R Z7108 u74 74) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4212 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1390 u92 92),(R Z5267 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2518 49),Z6279,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3227 u94 94),(R (R Z7319 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4541,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 Z1772 36),(R Z5447 u106 106),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2669,Z6555,Z2669,Z2669⟩,⟨Z3412,(R (R Z7555 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),Z4812,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2010 104),(R Z5732 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2850 127),(R Z6835 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3656,Z7782,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R Z5183 u112 112),Z1095,Z1095⟩,⟨Z2316,(R Z6102 u74 74),Z2316,Z2316⟩,⟨Z3100,(R Z7151 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z335 79),Z4272,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1491,(R (R Z5308 u84 84) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2540 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3251 127),Z7484,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4659 u106 106) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1832 36),(R Z5491 u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2738 113),Z6615,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3498,(R Z7646 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4887 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2107,(R Z5748 u112 112),Z2107,Z2107⟩,⟨(R u104 Z2902 104),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3708,Z7840,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4008,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1168,(R (R Z5204 u84 84) u112 112),Z1168,Z1168⟩,⟨Z2351,(R Z6136 u74 74),Z2351,Z2351⟩,⟨(R u63 Z3138 63),(R (R Z7202 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4353 u112 112),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5352,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2571 113),Z6411,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z706,(R Z4720 u112 112),Z706,Z706⟩,⟨Z1897,(R (R Z5634 u106 106) u112 112),Z1897,Z1897⟩,⟨(R u102 Z2782 102),(R (R Z6717 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3553,(R Z7685 u92 92),Z3553,Z3553⟩⟩,⟨⟨Z941,(R Z5071 u84 84),Z941,Z941⟩,⟨Z2145,(R Z5844 u106 106),Z2145,Z2145⟩,⟨Z2966,(R (R Z6953 u24 24) u88 88),Z2966,Z2966⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z993 u24 24),Z5099,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2217,(R (R Z5974 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u63 Z3024 63),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4176 u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),(R (R Z5251 u84 84) u106 106),(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6203,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3198,Z7287,Z3198,Z3198⟩⟩,⟨⟨Z512,(R Z4500 u112 112),Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5405,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6522 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3326,(R (R Z7533 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z744 79),(R Z4783 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5692 u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2815 63),(R (R Z6796 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,Z7757,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,(R Z5144 u112 112),Z1072,Z1072⟩,⟨(R u36 Z2247 36),(R Z6059 u94 94),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3080,(R (R Z7117 u74 74) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4228 u84 84) u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1401,(R (R Z5292 u84 84) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2527 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3233 63),Z7387,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),Z4548,(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨Z1809,Z5458,Z1809,Z1809⟩,⟨(R (R Z2696 u84 84) u100 100),Z6563,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3452,(R (R Z7559 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z767 15),Z4848,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2066 104),(R Z5736 u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2860,Z6844,Z2860,Z2860⟩,⟨Z3665,Z7790,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3942,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1109,(R Z5189 u112 112),Z1109,Z1109⟩,⟨Z2327,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2327,Z2327⟩,⟨Z3111,(R Z7161 u74 74),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z344 79),(R Z4300 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1496 u94 94),(R Z5312 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2544 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3255 127),(R (R Z7496 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4672 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u36 Z1839 36) u40 40),(R Z5504 u112 112),(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u113 Z2745 113),Z6659,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3515,(R Z7651 u92 92),Z3515,Z3515⟩⟩,⟨⟨Z864,(R Z4900 u112 112),Z864,Z864⟩,⟨(R Z2131 u106 106),Z5752,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2927 49),(R Z6906 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3719,Z7847,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4032,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),(R Z5209 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2358,(R Z6151 u74 74),Z2358,Z2358⟩,⟨(R u127 Z3152 127),(R (R Z7206 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4364,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5362,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6455 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4751 u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u102 Z1905 102),Z5641,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2789 102),(R Z6731 u74 74),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3572,(R Z7696 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z963,Z5076,Z963,Z963⟩,⟨Z2149,(R (R Z5848 u106 106) u112 112),Z2149,Z2149⟩,⟨Z2979,(R Z6979 u92 92),Z2979,Z2979⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R Z5120 u106 106),Z1025,Z1025⟩,⟨Z2224,Z5999,Z2224,Z2224⟩,⟨(R u63 Z3037 63),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z276,(R Z4189 u84 84),Z276,Z276⟩,⟨Z1350,(R Z5257 u84 84),Z1350,Z1350⟩,⟨(R Z2475 u40 40),Z6219,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3208,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4524,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1712,(R Z5412 u112 112),Z1712,Z1712⟩,⟨Z2658,Z6539,Z2658,Z2658⟩,⟨Z3375,(R (R Z7537 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z748 79),(R Z4795 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R (R Z6801 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,Z7761,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1081,(R Z5168 u112 112),Z1081,Z1081⟩,⟨Z2254,Z6071,Z2254,Z2254⟩,⟨Z3087,(R Z7131 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z305 15),(R Z4243 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5297 u84 84) u106 106),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u113 Z2531 113),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3238 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,Z4632,Z618,Z618⟩,⟨(R Z1814 u100 100),Z5462,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2706 49),Z6580,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R (R Z7563 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z787 79),Z4854,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2084,Z5740,Z2084,Z2084⟩,⟨(R (R Z2883 u24 24) u40 40),Z6852,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3680,Z7812,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3966,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1125 u88 88),(R Z5193 u84 84),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2341,(R (R Z6123 u74 74) u92 92),Z2341,Z2341⟩,⟨(R Z3121 u92 92),(R Z7166 u74 74),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z375 u40 40),Z4312,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1504,(R Z5323 u112 112),Z1504,Z1504⟩,⟨(R u49 Z2548 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3259 127),(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z676,Z4688,Z676,Z676⟩,⟨(R (R u36 Z1844 36) u40 40),Z5508,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨Z2764,Z6675,Z2764,Z2764⟩,⟨Z3525,(R Z7665 u92 92),Z3525,Z3525⟩⟩,⟨⟨(R Z888 u26 26),(R Z5058 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2137,(R Z5824 u112 112),Z2137,Z2137⟩,⟨(R u113 Z2946 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4124 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1259 u26 26),(R Z5217 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2367,(R Z6163 u74 74),Z2367,Z2367⟩,⟨(R u127 Z3163 127),(R (R Z7211 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4440,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1606,Z5368,Z1606,Z1606⟩,⟨(R u49 Z2597 49),(R Z6475 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4757,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5652,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u102 Z2793 102),Z6754,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3589,Z7735,Z3589,Z3589⟩⟩,⟨⟨(R Z967 u84 84),Z5082,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2153,(R Z5852 u106 106),Z2153,Z2153⟩,⟨(R Z2991 u26 26),Z7027,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,(R Z5134 u112 112),Z1051,Z1051⟩,⟨Z2237,Z6023,Z2237,Z2237⟩,⟨(R u127 Z3051 127),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4202 u84 84),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1381,(R Z5263 u84 84),Z1381,Z1381⟩,⟨(R Z2479 u40 40),Z6227,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3220,(R (R Z7315 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z550 79),Z4533,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5416,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u36 Z2664 36),Z6550,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3393,(R (R Z7543 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z752 79),Z4802,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2001 u40 40),(R Z5728 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2841 127),(R (R Z6805 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3647,Z7765,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1085,(R Z5175 u106 106),Z1085,Z1085⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6091,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3095,(R Z7135 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z318 15),(R Z4248 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1470,(R (R Z5303 u84 84) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2535 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3247 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4648,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1822 36),Z5487,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2719 49),Z6600,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,Z7629,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4858,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2090,Z5744,Z2090,Z2090⟩,⟨(R u104 Z2888 104),Z6875,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3697,Z7836,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4000,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1129,(R Z5200 u84 84),Z1129,Z1129⟩,⟨Z2345,(R Z6130 u74 74),Z2345,Z2345⟩,⟨(R u63 Z3127 63),(R Z7171 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4340,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1514,(R Z5345 u106 106),Z1514,Z1514⟩,⟨Z2567,(R (R Z6396 u24 24) u88 88),Z2567,Z2567⟩,⟨(R u63 Z3265 63),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z691,Z4704,Z691,Z691⟩,⟨(R Z1892 u38 38),(R Z5604 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2777 u38 38),Z6695,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3538,(R Z7677 u92 92),Z3538,Z3538⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5066 u84 84) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2141,(R (R Z5839 u106 106) u112 112),Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4132,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1267 90),(R Z5235 u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u102 Z2382 102),(R (R Z6178 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3175,(R Z7233 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R Z455 u74 74),Z4460,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z5372,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2621 113),(R Z6494 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R Z3316 u112 112),(R (R Z7523 u24 24) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4768 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1957 102),Z5658,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2797,(R Z6768 u94 94),Z2797,Z2797⟩,⟨Z3614,Z7739,Z3614,Z3614⟩⟩,⟨⟨Z974,Z5086,Z974,Z974⟩,⟨Z2159,(R Z5863 u112 112),Z2159,Z2159⟩,⟨Z3002,(R Z7043 u74 74),Z3002,Z3002⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,Z5094,Z985,Z985⟩,⟨Z2211,Z5872,Z2211,Z2211⟩,⟨Z3018,(R Z7058 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z249,(R Z4164 u106 106),Z249,Z249⟩,⟨(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),(R Z5244 u84 84),(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6198,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3195,Z7278,Z3195,Z3195⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4488 u106 106),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5400 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6511 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3323,(R (R Z7529 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4780 u84 84) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5689 u106 106) u112 112),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2808 63),(R (R Z6793 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3619,Z7754,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1064,(R Z5141 u106 106),Z1064,Z1064⟩,⟨Z2243,(R (R Z6046 u24 24) u88 88),Z2243,Z2243⟩,⟨(R u127 Z3063 127),(R (R Z7112 u74 74) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z290,(R Z4224 u84 84),Z290,Z290⟩,⟨(R Z1392 u92 92),(R (R Z5285 u84 84) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2524 49),Z6283,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3228 u94 94),(R Z7350 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u76 Z600 76),Z4544,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u36 Z1773 36),Z5451,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2678,Z6558,Z2678,Z2678⟩,⟨Z3417,(R (R Z7556 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z761 15),Z4827,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2029,(R Z5733 u106 106),Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R Z6836 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3660,Z7786,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1096,Z5186,Z1096,Z1096⟩,⟨Z2317,(R Z6103 u74 74),Z2317,Z2317⟩,⟨Z3105,(R Z7158 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z340 79),(R Z4288 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1492,(R (R Z5309 u84 84) u112 112),Z1492,Z1492⟩,⟨Z2541,(R (R Z6378 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u127 Z3252 127),Z7485,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4660 u106 106) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1833 36),(R Z5492 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2739 113),Z6619,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3501,(R Z7647 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4888 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2108,(R Z5749 u112 112),Z2108,Z2108⟩,⟨(R Z2907 u88 88),(R Z6891 u74 74),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3710,Z7841,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4020,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1176 u88 88),(R Z5205 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2352,(R Z6139 u74 74),Z2352,Z2352⟩,⟨(R u63 Z3139 63),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4355 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5356 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),Z6439,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4724,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u102 Z1899 102),(R Z5635 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2783,(R Z6719 u92 92),Z2783,Z2783⟩,⟨Z3557,(R Z7688 u94 94),Z3557,Z3557⟩⟩,⟨⟨Z943,(R Z5072 u84 84),Z943,Z943⟩,⟨Z2146,(R Z5845 u106 106),Z2146,Z2146⟩,⟨Z2971,(R (R Z6955 u24 24) u88 88),Z2971,Z2971⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z995 u24 24),Z5100,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2218,(R (R Z5975 u24 24) u88 88),Z2218,Z2218⟩,⟨(R u63 Z3025 63),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z271 u38 38),Z4180,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1341,(R (R Z5254 u84 84) u112 112),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6210,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3199,Z7288,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z524 15),Z4504,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5406,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,(R Z6527 u94 94),Z2645,Z2645⟩,⟨Z3327,(R (R Z7534 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z745 79),Z4786,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1968 102),(R Z5694 u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2820 63),(R (R Z6797 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3635,Z7758,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1074,Z5145,Z1074,Z1074⟩,⟨Z2248,(R Z6060 u94 94),Z2248,Z2248⟩,⟨Z3084,(R (R Z7127 u74 74) u94 94),Z3084,Z3084⟩⟩,⟨⟨Z294,(R Z4232 u84 84),Z294,Z294⟩,⟨Z1403,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1403,Z1403⟩,⟨(R u113 Z2528 113),Z6310,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3234 63),Z7395,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4552,(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨Z1810,Z5459,Z1810,Z1810⟩,⟨(R (R Z2697 u84 84) u100 100),Z6566,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3456,(R (R Z7560 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z768 15),Z4851,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5737 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2880 u40 40),Z6845,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3666,Z7791,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3946 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1121,Z5190,Z1121,Z1121⟩,⟨Z2328,(R (R (R Z6115 u24 24) u74 74) u88 88),Z2328,Z2328⟩,⟨Z3114,(R Z7162 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z346 79),Z4304,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1497 u94 94),Z5315,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2545 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3256 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4676,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u36 Z1840 36) u40 40),(R Z5505 u112 112),(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨Z2750,Z6663,Z2750,Z2750⟩,⟨Z3517,(R Z7654 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R Z885 u26 26),Z4901,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z2133 u106 106),(R Z5818 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),Z6913,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3721,Z7850,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4036 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,(R Z5210 u84 84),Z1181,Z1181⟩,⟨Z2360,(R Z6155 u74 74),Z2360,Z2360⟩,⟨(R u127 Z3153 127),(R (R Z7207 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4368,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5365,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2576 113),(R Z6459 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4752,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u102 Z1906 102),Z5645,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2790,(R (R (R Z6734 u24 24) u74 74) u88 88),Z2790,Z2790⟩,⟨Z3575,(R Z7701 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R Z964 u84 84),Z5077,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2150,(R (R Z5849 u106 106) u112 112),Z2150,Z2150⟩,⟨(R Z2988 u26 26),(R Z6980 u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,Z5125,Z1038,Z1038⟩,⟨Z2229,Z6011,Z2229,Z2229⟩,⟨(R u127 Z3045 127),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4190 u84 84),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1351,(R Z5260 u84 84),Z1351,Z1351⟩,⟨(R Z2476 u40 40),Z6222,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3209,(R (R Z7310 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4525 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u36 Z1726 36),(R Z5413 u112 112),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2660,Z6546,Z2660,Z2660⟩,⟨Z3378,(R (R Z7538 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),Z4796,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1989,(R Z5725 u106 106),Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R (R Z6802 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3642,Z7762,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R Z5172 u106 106),Z1082,Z1082⟩,⟨(R u36 Z2256 36),Z6072,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3091,(R Z7132 u74 74),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z308 15),(R Z4245 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z5299 u84 84) u112 112),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u113 Z2532 113),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3239 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4636 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1815 u100 100),Z5463,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),Z6587,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,(R (R Z7564 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4855 u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2086,Z5741,Z2086,Z2086⟩,⟨(R (R Z2884 u24 24) u40 40),Z6853,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3683,Z7833,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z139,Z3970,Z139,Z139⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5195 u84 84),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2342,(R (R Z6124 u74 74) u92 92),Z2342,Z2342⟩,⟨(R Z3122 u92 92),(R Z7167 u74 74),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4320,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1508,Z5326,Z1508,Z1508⟩,⟨(R u49 Z2549 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,Z4692,Z688,Z688⟩,⟨Z1871,Z5587,Z1871,Z1871⟩,⟨Z2768,Z6679,Z2768,Z2768⟩,⟨Z3527,(R Z7673 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R Z889 u26 26),(R Z5060 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2138,(R Z5828 u112 112),Z2138,Z2138⟩,⟨(R u113 Z2947 113),(R Z6935 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4125,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1262 90),(R (R Z5218 u84 84) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2369 u38 38),(R Z6164 u74 74),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3164 127),(R (R Z7212 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4444 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1629,(R Z5369 u112 112),Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R Z6479 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4761 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5655,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2794,Z6759,Z2794,Z2794⟩,⟨Z3591,Z7736,Z3591,Z3591⟩⟩,⟨⟨Z969,Z5083,Z969,Z969⟩,⟨Z2154,(R Z5853 u112 112),Z2154,Z2154⟩,⟨Z2992,Z7031,Z2992,Z2992⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3848,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1052,Z5135,Z1052,Z1052⟩,⟨Z2238,(R Z6031 u74 74),Z2238,Z2238⟩,⟨(R u127 Z3056 127),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4208 u84 84),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1382,(R (R Z5264 u84 84) u112 112),Z1382,Z1382⟩,⟨(R u49 Z2510 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3224,(R (R Z7316 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z551 79),Z4535,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1765,Z5417,Z1765,Z1765⟩,⟨Z2665,Z6551,Z2665,Z2665⟩,⟨Z3395,(R (R Z7552 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z753 79),(R Z4806 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2002 u40 40),Z5729,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2846 127),(R (R Z6818 u92 92) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3652,Z7766,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1086,(R Z5176 u106 106),Z1086,Z1086⟩,⟨Z2295,Z6095,Z2295,Z2295⟩,⟨Z3096,(R Z7136 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z320 15),(R Z4252 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1471,(R Z5304 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2537 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3248 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4652 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1826 36),(R Z5488 u106 106),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2727 113),Z6607,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3493,(R (R Z7633 u92 92) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4879 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2096,Z5745,Z2096,Z2096⟩,⟨(R u104 Z2891 104),Z6878,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3701,Z7837,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4004,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R Z1153 u24 24),(R (R Z5201 u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2347,(R Z6131 u74 74),Z2347,Z2347⟩,⟨(R u63 Z3128 63),(R (R Z7174 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4344 u106 106),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1515,(R Z5348 u112 112),Z1515,Z1515⟩,⟨(R u113 Z2568 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z692,Z4708,Z692,Z692⟩,⟨(R Z1893 u38 38),Z5605,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2778 u38 38),Z6703,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3539,(R Z7679 u92 92),Z3539,Z3539⟩⟩,⟨⟨Z917,(R Z5068 u84 84),Z917,Z917⟩,⟨Z2142,(R Z5840 u106 106),Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4140,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1268 90),(R Z5236 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u102 Z2383 102),(R (R Z6179 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3177,(R Z7236 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z466,Z4464,Z466,Z466⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z5393 u112 112),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u113 Z2622 113),(R Z6495 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3317,(R (R Z7525 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z734 15),(R Z4771 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1959 102),(R Z5659 u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2798 102),Z6776,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3615,Z7740,Z3615,Z3615⟩⟩,⟨⟨Z978,Z5087,Z978,Z978⟩,⟨Z2162,(R Z5865 u112 112),Z2162,Z2162⟩,⟨(R u90 Z3004 90),(R Z7047 u74 74),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29491 ok29491)
