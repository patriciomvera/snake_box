import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s25371 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539321) (lf 90117) (lf 90117)) (node (lf 33538124849165) (lf 8855364991469339918380) (lf 33538124849165) (lf 33538124849165)) (node (lf 130855776895118) (lf 7231889365801174908940) (lf 130855776895118) (lf 130855776895118)) (node (lf 16712130743) (lf 1062940778772693030) (lf 16712130743) (lf 16712130743))) (node (node (lf 24740152582149) (lf 1116999922857476160) (lf 24740152582149) (lf 24740152582149)) (node (lf 4094058533) (lf 9298239982621621616704) (lf 4094058533) (lf 4094058533)) (node (lf 137453652033738) (lf 134150351650852) (lf 137453652033738) (lf 137453652033738)) (node (lf 141304224719085) (lf 891820483057057840) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550643867) (lf 1116998268757737488) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109979) (lf 12818448420) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 108861583917126) (lf 15503777959) (lf 15503777959)) (node (lf 3473689) (lf 972878680488017976) (lf 3473689) (lf 3473689))) (node (node (lf 88858040197222780681601030) (lf 6346436651858344083484) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 945864779774967878) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 828760191729549348) (lf 7584210991) (lf 7584210991)) (node (lf 3195211) (lf 1098993765584617552) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 10938941456) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169870) (lf 7896044228741662457902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309248211) (lf 801717704855011340) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445145505848) (lf 8560262118987189125158) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 81605370723237347941498886) (lf 756690501989793808) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101717107957927) (lf 9298239996915272777818) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 1098971777499824170) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 127550328799280) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 1135043453861691408) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311917) (lf 1044940128051331110) (lf 68723839311917) (lf 68723839311917)) (node (lf 1117024664621465828) (lf 129752305074256) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162407) (lf 8560172059089269456956) (lf 3162407) (lf 3162407))) (node (node (lf 26940786663461) (lf 9150368772665060474908) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575395639430) (lf 127550328922192) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722695761) (lf 1062950674377408548) (lf 62129722695761) (lf 62129722695761)) (lf 3342675))) (node (node (node (lf 1105927) (lf 138551552344080) (lf 1105927) (lf 1105927)) (node (lf 26941189333009) (lf 8855419035764380090414) (lf 26941189333009) (lf 26941189333009)) (node (lf 134154915823764) (lf 7453367388276404027404) (lf 134154915823764) (lf 134154915823764)) (node (lf 9445854497302812360920) (lf 8707709972986590625834) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013707411) (lf 783720896249823248) (lf 12013707411) (lf 12013707411)) (node (lf 4362543145) (lf 12819005476) (lf 4362543145) (lf 4362543145)) (node (lf 1990819) (lf 882803393432158258) (lf 1990819) (lf 1990819)) (node (lf 8658034753) (lf 7231970451485188653106) (lf 8658034753) (lf 8658034753))) (node (node (lf 778267) (lf 1116987273641295896) (lf 778267) (lf 778267)) (node (lf 1135012671898730668) (lf 12818448432) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16040943819) (lf 1099008061383540844) (lf 16040943819) (lf 16040943819)) (node (lf 3244337) (lf 8707908141265799938108) (lf 3244337) (lf 3244337))) (node (node (lf 1400875) (lf 6420241649148895789096) (lf 1400875) (lf 1400875)) (node (lf 50033081278475) (lf 81373256089612) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255348851) (lf 909835981346619428) (lf 8255348851) (lf 8255348851)) (lf 3162467))) (node (node (node (lf 1138699) (lf 1116987276527599660) (lf 1138699) (lf 1138699)) (node (lf 91882494582086001678942224) (lf 8043744288718243676218) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108004270019068054) (lf 9003074034455920082956) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16846250171) (lf 882806686598234160) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 1116988373152940048) (lf 14429642899) (lf 14429642899)) (node (lf 136352328261814) (lf 129755191083116) (lf 136352328261814) (lf 136352328261814)) (node (lf 16443613413) (lf 1062950677062189112) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 7969876246530466807864) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 927847081589604376) (lf 2214830097) (lf 2214830097)) (node (lf 96718788228421268288241712) (lf 105015977574460) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16175177963) (lf 891806189405683748) (lf 16175177963) (lf 16175177963)) (node (lf 3408193) (lf 972886377069412422) (lf 3408193) (lf 3408193))) (node (node (lf 26941055131685) (lf 9297942734051098345516) (lf 26941055131685) (lf 26941055131685)) (node (lf 13557596300) (lf 846753699786424332) (lf 13557596300) (lf 13557596300)) (node (lf 13724936103172250681444) (lf 134148203872292) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3457393)))) (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 103915460059277) (lf 8855419034664868462636) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465169) (lf 8560054939110678544396) (lf 5436465169) (lf 5436465169)) (node (lf 16577781943) (lf 828753597075750950) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293049483) (lf 92361661284368) (lf 95118293049483) (lf 95118293049483)) (node (lf 7852236857) (lf 9150548944137946316878) (lf 7852236857) (lf 7852236857)) (node (lf 1126020317460381850) (lf 846767999343362086) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606975724) (lf 1062957271447273520) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111115) (lf 1080977167783411728) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 127556167467044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8121098345) (lf 1044943975134068806) (lf 8121098345) (lf 8121098345)) (node (lf 3440925) (lf 1098979471933440056) (lf 3440925) (lf 3440925))) (node (node (lf 100617059377319) (lf 6862963500321660567580) (lf 100617059377319) (lf 100617059377319)) (node (lf 1876165) (lf 1062958376529264710) (lf 1876165) (lf 1876165)) (node (lf 16175194319) (lf 945853783786012708) (lf 16175194319) (lf 16175194319)) (node (lf 3342667) (lf 134148203970640) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 107213926793232) (lf 1597587) (lf 1597587)) (node (lf 131403384971431) (lf 9297996778346138517550) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564352197) (lf 828739302619283468) (lf 14564352197) (lf 14564352197)) (node (lf 136905775554745) (lf 828755793683021866) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706439) (lf 837755296490422288) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 105012755988492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876611) (lf 107762072191024) (lf 876611) (lf 876611)) (node (lf 2105535) (lf 1044953867785797680) (lf 2105535) (lf 2105535))) (node (node (lf 6936696433977169445004) (lf 1080949679992307736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107741) (lf 882810541734133802) (lf 8389107741) (lf 8389107741)) (node (lf 1117024664621465768) (lf 1044950572203835474) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3326247) (lf 8560181066288524214332) (lf 3326247) (lf 3326247))) (node (node (lf 57727649128487) (lf 8855274910680699322396) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047012421) (lf 134148203995216) (lf 7047012421) (lf 7047012421)) (node (lf 62129454063665) (lf 103359462211620) (lf 62129454063665) (lf 62129454063665)) (lf 3490135))) (node (node (node (lf 1368199) (lf 107214061027352) (lf 1368199) (lf 1368199)) (node (lf 62125695688721) (lf 9298276001523035996206) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 891789697402585100) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 891806190077001770) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14161436819) (lf 927836086473162768) (lf 14161436819) (lf 14161436819)) (node (lf 8120639529) (lf 105015307042866) (lf 8120639529) (lf 8120639529)) (node (lf 7852597349) (lf 1044932980017791026) (lf 7852597349) (lf 7852597349)) (node (lf 2105597) (lf 9002893911361545863218) (lf 2105597) (lf 2105597))) (node (node (lf 1319067) (lf 864786790262095896) (lf 1319067) (lf 1319067)) (node (lf 1135012671898615964) (lf 6376095792) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 15772246187) (lf 891803990382395428) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 7969885260326791331908) (lf 3359031) (lf 3359031))) (node (node (lf 102816082665643) (lf 7084333443002902364200) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175328519691862294538) (lf 882786900220870668) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577896691) (lf 108857825738788) (lf 16577896691) (lf 16577896691)) (lf 3309923))) (node (node (node (lf 5033517067) (lf 878307492130979886) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 8043708263219759530048) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120901719) (lf 97866467393572) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084829) (lf 101161244229680) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1261038684137005078) (lf 1080963973643681808) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 94902964506261946789871642) (lf 105014500835364) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892455) (lf 909830488754569276) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 9002893914660080746552) (lf 3244301) (lf 3244301))) (node (node (lf 4362346513) (lf 1116998268757737496) (lf 4362346513) (lf 4362346513)) (node (lf 106115557171361) (lf 107764957970500) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175177957) (lf 1062942977795899428) (lf 16175177957) (lf 16175177957)) (node (lf 3522881) (lf 9002956972751445442630) (lf 3522881) (lf 3522881))) (node (node (lf 33538124898341) (lf 9150404810258172526636) (lf 33538124898341) (lf 33538124898341)) (node (lf 15839297676) (lf 76971182948364) (lf 15839297676) (lf 15839297676)) (node (lf 139104933028069) (lf 118753430536228) (lf 139104933028069) (lf 139104933028069)) (lf 3178869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103365704237196) (lf 9298276000423524368428) (lf 103365704237196) (lf 103365704237196)) (node (lf 1728595) (lf 846753699786522636) (lf 1728595) (lf 1728595)) (node (lf 66528440393833) (lf 8707745999584586399782) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537246853) (lf 102258473893904) (lf 10537246853) (lf 10537246853)) (node (lf 11363716799950966112292) (lf 9298140911126400680014) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 778331) (lf 1062940781457539110) (lf 778331) (lf 778331)) (node (lf 1139548161054703804) (lf 108857825738800) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 51129505521677) (lf 1080981565829988368) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311931) (lf 134148203995172) (lf 68723839311931) (lf 68723839311931)) (node (lf 108807751488355205487820840) (lf 972888580119265354) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440927) (lf 8707836081472738623544) (lf 3440927) (lf 3440927))) (node (node (lf 127005875314855) (lf 8855211860285916020764) (lf 127005875314855) (lf 127005875314855)) (node (lf 6912860231) (lf 111057050402890) (lf 6912860231) (lf 6912860231)) (node (lf 16040911055) (lf 1098976173398310948) (lf 16040911055) (lf 16040911055)) (node (lf 3490127) (lf 9002984000946279481426) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630618117) (lf 105564055535632) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260750) (lf 8855301942174068244526) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14161584277) (lf 8707691942095406694412) (lf 14161584277) (lf 14161584277)) (node (lf 141303956283609) (lf 1062942977795948586) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10035389081661512728588) (lf 1116978477548142608) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653868811560468630) (lf 882782499154460684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 115458653700144) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 129749620588592) (lf 2023663) (lf 2023663))) (node (node (lf 846763051944411276) (lf 1116985074618007576) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139101174472891) (lf 93464864358442) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315742795) (lf 1044953870738718808) (lf 7315742795) (lf 7315742795)) (node (lf 3195179) (lf 1044938474622943292) (lf 3195179) (lf 3195179))) (node (node (lf 57728185999397) (lf 8855301932278463594524) (lf 57728185999397) (lf 57728185999397)) (node (lf 5973352517) (lf 1098993765584724050) (lf 5973352517) (lf 5973352517)) (node (lf 132507192107241) (lf 1062952873400696868) (lf 132507192107241) (lf 132507192107241)) (lf 3178845))) (node (node (node (lf 13355901063) (lf 783720904101576748) (lf 13355901063) (lf 13355901063)) (node (lf 35737416605713) (lf 9150449851752004452406) (lf 35737416605713) (lf 35737416605713)) (node (lf 103366625961301253300994070) (lf 945832893065330700) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8255135803) (lf 1098971775352045610) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771907383428) (lf 1135001672419213328) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023577) (lf 107762072412228) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315693637) (lf 882806691967041592) (lf 7315693637) (lf 7315693637)) (node (lf 17249018049) (lf 7231970454783723536440) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269911) (lf 1116988373152940056) (lf 1269911) (lf 1269911)) (node (lf 516143) (lf 891817741525762098) (lf 516143) (lf 516143)) (node (lf 68727060930661) (lf 972868784883023908) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522871) (lf 972885277557784644) (lf 3522871) (lf 3522871))) (node (node (lf 129205167038635) (lf 9150449844055423057960) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197963) (lf 972858892768444428) (lf 13893197963) (lf 13893197963)) (node (lf 16577880275) (lf 111056043720740) (lf 16577880275) (lf 16577880275)) (lf 3178861))) (node (node (node (lf 13624254603) (lf 1135002774548742190) (lf 13624254603) (lf 13624254603)) (node (lf 837769598262853778) (lf 8043744292016778559552) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248486510616) (lf 108861583835172) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 68727329235005) (lf 882808885621522480) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330573028833030774806) (lf 963872580610506768) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 94905178124557991190806554) (lf 105015708942372) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16040927463) (lf 1044938477575929916) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 7969885253729721565240) (lf 3375377) (lf 3375377))) (node (node (lf 303139) (lf 1080977167783411736) (lf 303139) (lf 303139)) (node (lf 1153027620231151776) (lf 107758515617860) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175177901) (lf 103358119936036) (lf 16175177901) (lf 16175177901)) (node (lf 3260741) (lf 1044943972181180486) (lf 3260741) (lf 3260741))) (node (node (lf 59927477723179) (lf 9150422824656682041388) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523139599) (lf 1098955282677268492) (lf 44535523139599) (lf 44535523139599)) (node (lf 1135043461982863588) (lf 127550328897572) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3309941)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 129754989961356) (lf 8855256906177794457646) (lf 129754989961356) (lf 129754989961356)) (node (lf 12470512453668770955282) (lf 972854491231944716) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950943320) (lf 972868784883367974) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1171471) (lf 119852807421968) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 8855419057754612645974) (lf 31339772796967) (lf 31339772796967)) (node (lf 1769632) (lf 846770198366617642) (lf 1769632) (lf 1769632)) (node (lf 1007735) (lf 111056043720752) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280076) (lf 1117012562409111568) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 860290894061338662) (lf 68723570860061) (lf 68723570860061)) (node (lf 136905372803301) (lf 115458653700176) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 9003074058645175894072) (lf 3195173) (lf 3195173))) (node (node (lf 8486285992611741450374) (lf 6862972507520915324956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486173319) (lf 115455096930384) (lf 127007486173319) (lf 127007486173319)) (node (lf 1974385) (lf 101160438923300) (lf 1974385) (lf 1974385)) (node (lf 3162451) (lf 1099005860212703324) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1613957) (lf 131952334995472) (lf 1613957) (lf 1613957)) (node (lf 35737416622125) (lf 9150512897748741242926) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443449493) (lf 846753701128798220) (lf 16443449493) (lf 16443449493)) (node (lf 136905641107641) (lf 7231970447087142141994) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5570256915) (lf 864783491727163408) (lf 5570256915) (lf 5570256915)) (node (lf 8120639543) (lf 76972189941772) (lf 8120639543) (lf 8120639543)) (node (lf 1990887) (lf 129752305074224) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 1099008059235991600) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 864785690750451736) (lf 270351) (lf 270351)) (node (lf 106115557073053) (lf 107764957872176) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040960235) (lf 129752305074268) (lf 16040960235) (lf 16040960235)) (node (lf 3408175) (lf 8560262131081817030716) (lf 3408175) (lf 3408175))) (node (node (lf 128105521160359) (lf 8855364982673246896156) (lf 128105521160359) (lf 128105521160359)) (node (lf 1477237858288320580) (lf 1098997064119607384) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 140753663541484) (lf 972885277557686308) (lf 140753663541484) (lf 140753663541484)) (lf 3293533))) (node (node (node (lf 11275387012) (lf 1080958476085461027) (lf 11275387012) (lf 11275387012)) (node (lf 62126769446953) (lf 9298239977124063477814) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415303) (lf 1098955282677628940) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980598971) (lf 882803388063301680) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691175955) (lf 927837185984806928) (lf 3691175955) (lf 3691175955)) (node (lf 136901614297257) (lf 9932890192) (lf 136901614297257) (lf 136901614297257)) (node (lf 6778560549) (lf 945857086750343224) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 8560136028093227171896) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 1080963973643681816) (lf 1564823) (lf 1564823)) (node (lf 1564847) (lf 882810542673657912) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314407980) (lf 93461709930532) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3473723) (lf 8560262135479863541828) (lf 3473723) (lf 3473723))) (node (node (lf 8633859947400709554314) (lf 6862972516317008347180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13624713357) (lf 1098959682335047692) (lf 13624713357) (lf 13624713357)) (node (lf 16309182643) (lf 118753162035236) (lf 16309182643) (lf 16309182643)) (lf 3342701))) (node (node (node (lf 13624369291) (lf 1080969474624847936) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 8855419045659984740416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2040025) (lf 118757188632612) (lf 2040025) (lf 2040025)) (node (lf 114852675792889672121417788) (lf 103360267518000) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144219) (lf 927847081589604368) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 107758515421220) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911047) (lf 107762072289348) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 9002902921859335503928) (lf 3522833) (lf 3522833))) (node (node (lf 1400995) (lf 1080983764853276696) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 1098986069003329604) (lf 614467) (lf 614467)) (node (lf 16980484269) (lf 118753161773092) (lf 16980484269) (lf 16980484269)) (node (lf 3211591) (lf 9003074066341757288518) (lf 3211591) (lf 3211591))) (node (node (lf 59926672416805) (lf 8855301941074556616748) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644899552838074382) (lf 8707610877302113878028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986667575) (lf 1099008059235991588) (lf 7986667575) (lf 7986667575)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 59927477723173) (lf 9150512896649229615148) (lf 59927477723173) (lf 59927477723173)) (node (lf 130855776862350) (lf 7305676342096147333132) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577880279) (lf 7231952430489609371686) (lf 16577880279) (lf 16577880279))) (node (node (lf 24740957921293) (lf 1135012670153392192) (lf 24740957921293) (lf 24740957921293)) (node (lf 7852236851) (lf 9298276011418640646208) (lf 7852236851) (lf 7852236851)) (node (lf 120410617757850) (lf 91269397610534) (lf 120410617757850) (lf 120410617757850)) (node (lf 141304224719037) (lf 107757508788272) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698127515) (lf 1135012667535654928) (lf 14698127515) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 6375997476) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076870068535266164902) (lf 945864783331737670) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 101161244426296) (lf 3490073) (lf 3490073))) (node (node (lf 88859811120685952419553314) (lf 8855193845887406506012) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1728707) (lf 972886377539240006) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 846774590507466788) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 1044953867785797712) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 4496490512) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122137102) (lf 8043618181331607306286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698569875) (lf 8707664920497642422284) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955257345633878072) (lf 9002983976757023670310) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11745222795) (lf 774704900767711248) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 9298276037806919712880) (lf 101717107957911) (lf 101717107957911)) (node (lf 942181) (lf 97866467393584) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 129749620490288) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638229) (lf 774704900767711256) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311901) (lf 1062954526560845862) (lf 68723839311901) (lf 68723839311901)) (node (lf 9150666052579048063144) (lf 134150351650896) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211559) (lf 8707746011679214305340) (lf 3211559) (lf 3211559))) (node (node (lf 31338833174565) (lf 9297942725255005323292) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466157489704943750) (lf 129755190755408) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722695729) (lf 1098979471933243428) (lf 62129722695729) (lf 62129722695729)) (lf 3359063))) (node (node (node (lf 4765048839) (lf 94568939094040) (lf 4765048839) (lf 4765048839)) (node (lf 62125695688745) (lf 9150566940944269787182) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098997070428668052) (lf 882782498147827724) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9445854497302812360888) (lf 7305793452179133595690) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161191059) (lf 819749693805658128) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 105014501736486) (lf 4362543129) (lf 4362543129)) (node (lf 8929278100447367282850) (lf 891810592686915634) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 8707709977384637136946) (lf 8657969217) (lf 8657969217))) (node (node (lf 188431) (lf 1135001672419213336) (lf 188431) (lf 188431)) (node (lf 1135012671898730652) (lf 6375997488) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040943787) (lf 91262686642212) (lf 16040943787) (lf 16040943787)) (node (lf 3375413) (lf 9003056046445689634876) (lf 3375413) (lf 3375413))) (node (node (lf 90067113590792198824411146) (lf 7084324435803647606824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175328519692063694914) (lf 801722106928054284) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679251) (lf 108857020432420) (lf 7852679251) (lf 7852679251)) (lf 3195235))) (node (node (node (lf 2885787659) (lf 1116999921515298860) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 8855401027962940342330) (lf 1466419) (lf 1466419)) (node (lf 1108004270018969750) (lf 91269397528612) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16846119099) (lf 891813885987192880) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 1135002771930857488) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475176) (lf 129752305074271) (lf 136351858475176) (lf 136351858475176)) (node (lf 15906676933) (lf 1098979474081218616) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 882806688208945208) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 963875879145439256) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 891820491177246788) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132507057873069) (lf 93463857414180) (lf 132507057873069) (lf 132507057873069)) (node (lf 3440961) (lf 1044943972181082182) (lf 3440961) (lf 3440961))) (node (node (lf 33538393350187) (lf 7084369473998944649260) (lf 33538393350187) (lf 33538393350187)) (node (lf 129755929673868) (lf 882782497342259212) (lf 129755929673868) (lf 129755929673868)) (node (lf 139104933028083) (lf 972892974139195428) (lf 139104933028083) (lf 139104933028083)) (lf 3482023)))) (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 130304812884139) (lf 9150566939844758159404) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843434513) (lf 8707628891700623392780) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577650871) (lf 8560118003799113007142) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246859) (lf 94560952975376) (lf 10537246859) (lf 10537246859)) (node (lf 7852204069) (lf 9298122896727891165262) (lf 7852204069) (lf 7852204069)) (node (lf 68725718605853) (lf 91269397872678) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 1098986069003108400) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698373275) (lf 1117005965339246608) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 129755190755364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642281) (lf 1062958373643583558) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 7969939296925250109496) (lf 3490077) (lf 3490077))) (node (node (lf 96218610196615) (lf 7084324429206577840156) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613957) (lf 1062958370959122502) (lf 1613957) (lf 1613957)) (node (lf 16175194287) (lf 972875381952888868) (lf 16175194287) (lf 16175194287)) (node (lf 3359055) (lf 1062977062656868432) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7158066364012550996100) (lf 95668450738192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971407) (lf 7600923345159537033262) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443449555) (lf 7969822179145682452492) (lf 16443449555) (lf 16443449555)) (node (lf 136905775456473) (lf 846770192460939306) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13892968591) (lf 864776894657298448) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 860278797688422412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 108861583835184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 1062968266563715120) (lf 2056439) (lf 2056439))) (node (node (lf 720662262378037388) (lf 774711497837576216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570745373) (lf 882798991828877354) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117024664621449384) (lf 1062964970713350226) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3457321) (lf 8707755018878469062716) (lf 3457321) (lf 3457321))) (node (node (lf 57728185999399) (lf 9297996768450533867548) (lf 57728185999399) (lf 57728185999399)) (node (lf 5973352519) (lf 972892974609006674) (lf 5973352519) (lf 5973352519)) (node (lf 111225898279995991999184976) (lf 972880879511109668) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3539287))) (node (node (node (lf 1630343) (lf 107215269134360) (lf 1630343) (lf 1630343)) (node (lf 35737416605737) (lf 7896071254737473241142) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106587207) (lf 8560181039900245147660) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854496202495295672) (lf 8707755008982864412714) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7748434236364146507923) (lf 963864884028997648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 105015709696056) (lf 8120639513) (lf 8120639513)) (node (lf 7047258181) (lf 1062947378527305778) (lf 7047258181) (lf 7047258181)) (node (lf 17249050817) (lf 9002902918560800620594) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319063) (lf 927837185984806936) (lf 1319063) (lf 1319063)) (node (lf 532543) (lf 129755190755376) (lf 532543) (lf 532543)) (node (lf 9224444023324234301610) (lf 909818389160312868) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408183) (lf 8560181070686570725444) (lf 3408183) (lf 3408183))) (node (node (lf 96218878664843) (lf 8855220874082240544808) (lf 96218878664843) (lf 96218878664843)) (node (lf 99740291233317385788735498) (lf 891794099475628044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846332147) (lf 1044943972181000228) (lf 16846332147) (lf 16846332147)) (lf 3342691))) (node (node (node (lf 9597722763) (lf 1080971124630487086) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 8855365002464456196160) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973401625) (lf 101165002326052) (lf 5973401625) (lf 5973401625)) (node (lf 70926889558109) (lf 1044936275599491120) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1261056276323049494) (lf 1116992771199516688) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 94905178124558541550665770) (lf 105014769303588) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047274567) (lf 103364025778236) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 7453376419664914595896) (lf 3293453) (lf 3293453))) (node (node (lf 12953329821) (lf 1135012667535654936) (lf 12953329821) (lf 12953329821)) (node (lf 141300197728441) (lf 107758515519556) (lf 141300197728441) (lf 141300197728441)) (node (lf 132507057823917) (lf 1098971775351734308) (lf 132507057823917) (lf 132507057823917)) (node (lf 3547567) (lf 972886377337913414) (lf 3547567) (lf 3547567))) (node (node (lf 24741897609229) (lf 9297978762848117375020) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 972854491231846412) (lf 1695823) (lf 1695823)) (node (lf 16980582645) (lf 1044953867785797668) (lf 16980582645) (lf 16980582645)) (lf 3195253)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 129754989961386) (lf 7084369475098456277038) (lf 129754989961386) (lf 129754989961386)) (node (lf 12470512453668972421186) (lf 882782497342357516) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077785) (lf 891803991053746214) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11610988677) (lf 105557411430416) (lf 11610988677) (lf 11610988677)) (node (lf 1387172460931514418) (lf 9150666037728258162766) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 778327) (lf 1098969578476568614) (lf 778327) (lf 778327)) (node (lf 1153060609204256956) (lf 1044943972181000240) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 51131384569869) (lf 1117010363385823248) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124077) (lf 860280998456541222) (lf 4094124077) (lf 4094124077)) (node (lf 136905372803303) (lf 111060607270986) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490079) (lf 9002983986652628320312) (lf 3490079) (lf 3490079))) (node (node (lf 100617059360903) (lf 9150359765465805717532) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302181895) (lf 972888576562495562) (lf 5302181895) (lf 5302181895)) (node (lf 16040911023) (lf 846777889042399268) (lf 16040911023) (lf 16040911023)) (node (lf 3539279) (lf 1098997064119582808) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630814725) (lf 107215269134352) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664227982) (lf 9150449847353957941294) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443400341) (lf 7231970430594467725324) (lf 16443400341) (lf 16443400341)) (node (lf 141303956283577) (lf 7231952432688632627242) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10035389090458612408334) (lf 1134992876326060048) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1515577) (lf 891817738975625228) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 118757188632624) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 134148203970608) (lf 1958079) (lf 1958079))) (node (node (lf 846764701413179532) (lf 1134999473395925016) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 103916399599773) (lf 1062954526829281322) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315742763) (lf 1062968269248233560) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 1062952873400860732) (lf 3309867) (lf 3309867))) (node (node (lf 57728186064937) (lf 9150449837458353291292) (lf 57728186064937) (lf 57728186064937)) (node (lf 7047094341) (lf 118753631895640) (lf 7047094341) (lf 7047094341)) (node (lf 141303419347177) (lf 1098981670956531748) (lf 141303419347177) (lf 141303419347177)) (lf 3195229))) (node (node (node (lf 13356032135) (lf 878297596391964716) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446957) (lf 9298023804341949300790) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215052822) (lf 972854491232206860) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599027) (lf 9002983978956046925866) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 819750793317302288) (lf 1237015) (lf 1237015)) (node (lf 66524279021593) (lf 108861584040006) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693605) (lf 891813891221798968) (lf 7315693605) (lf 7315693605)) (node (lf 2105585) (lf 7305757431078695960632) (lf 2105585) (lf 2105585))) (node (node (lf 1269903) (lf 1135002771930857496) (lf 1269903) (lf 1269903)) (node (lf 1581247) (lf 105015306485810) (lf 1581247) (lf 1581247)) (node (lf 13429788193594314408036) (lf 91265639432228) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 1044942872669454404) (lf 3359035) (lf 3359035))) (node (node (lf 102816082649227) (lf 9298023796645367906344) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698504331) (lf 81373256450060) (lf 14698504331) (lf 14698504331)) (node (lf 16577880243) (lf 972888576092618788) (lf 16577880243) (lf 16577880243)) (lf 3244397))) (node (node (node (lf 11476787339) (lf 1135014320159031342) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 8855401031261475225664) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777879) (lf 111060607123492) (lf 1777879) (lf 1777879)) (node (lf 68726792364093) (lf 891816085010481200) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1261056277933719577) (lf 1080966172666970128) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 103916399648939) (lf 101161445556260) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577798375) (lf 1062952876085444668) (lf 16577798375) (lf 16577798375)) (node (lf 3440913) (lf 891813887463702584) (lf 3440913) (lf 3440913))) (node (node (lf 319523) (lf 1135020364117164056) (lf 319523) (lf 319523)) (node (lf 1153027620231119008) (lf 1044942872669577284) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16980484325) (lf 107756703318052) (lf 16980484325) (lf 16980484325)) (node (lf 3293509) (lf 1098987168514932806) (lf 3293509) (lf 3293509))) (node (node (lf 59926403964941) (lf 9297996777246626889772) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 6936723446222775697420) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023543) (lf 129749620588580) (lf 2023543) (lf 2023543)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 9150404811357684154414) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1044912086343614476) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445950943288) (lf 1044926379995037734) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3154255887) (lf 131948911722512) (lf 3154255887) (lf 3154255887)) (node (lf 93694038668630720082395158) (lf 9150566962934502342742) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 17181638816) (lf 93468421128234) (lf 17181638816) (lf 17181638816)) (node (lf 1007711) (lf 115454224498736) (lf 1007711) (lf 1007711))) (node (node (lf 86322065875085) (lf 1135026961187029008) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575917) (lf 909832139229970470) (lf 4362575917) (lf 4362575917)) (node (lf 132506789388457) (lf 118757188632656) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227941) (lf 7305793462074738245692) (lf 3227941) (lf 3227941))) (node (node (lf 8486322021408760414342) (lf 7084333436405832597532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575865442498) (lf 118753631862864) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129856946225) (lf 972878680487821348) (lf 62129856946225) (lf 62129856946225)) (node (lf 3195219) (lf 9003074085033454960744) (lf 3195219) (lf 3195219)))) (node (node (node (lf 10000375941) (lf 131954482479120) (lf 10000375941) (lf 10000375941)) (node (lf 26941189365777) (lf 8855401021365870575662) (lf 26941189365777) (lf 26941189365777)) (node (lf 16443285653) (lf 7969840193544191967244) (lf 16443285653) (lf 16443285653)) (node (lf 141303956185305) (lf 7305757423382114566186) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5570453523) (lf 927833887449874448) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 972854491702034444) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892547) (lf 134150351650864) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 6936804531906789441586) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 927836086473162776) (lf 778273) (lf 778273)) (node (lf 139101174472877) (lf 107758515421232) (lf 139101174472877) (lf 139101174472877)) (node (lf 16846266603) (lf 134150351650908) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 8707836083671761879100) (lf 3457327) (lf 3457327))) (node (node (lf 15637749927) (lf 9298086840443081441308) (lf 15637749927) (lf 15637749927)) (node (lf 1477237858288402502) (lf 134148203995228) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 140753663541480) (lf 1044942872669356068) (lf 140753663541480) (lf 140753663541480)) (lf 3342685))) (node (node (node (lf 11275387012) (lf 1080958479508570156) (lf 11275387012) (lf 11275387012)) (node (lf 62125695639569) (lf 8855301948771138011194) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441649815) (lf 8707836057283482812428) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315739) (lf 97861903990832) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691175943) (lf 963865983540641808) (lf 3691175943) (lf 3691175943)) (node (lf 136902151184553) (lf 115458653806674) (lf 136902151184553) (lf 136902151184553)) (node (lf 15906709733) (lf 972878684514615352) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 9002857885863061717048) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 1116992771199516696) (lf 1564815) (lf 1564815)) (node (lf 1581121) (lf 101161445752888) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590572) (lf 828755793682972708) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506491) (lf 9003056050843736145988) (lf 3506491) (lf 3506491))) (node (node (lf 8633913990596238000266) (lf 7084333445201925619756) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906463885) (lf 765688905285795852) (lf 15906463885) (lf 15906463885)) (node (lf 9224480056519836713138) (lf 6174670884) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3285391))) (node (node (node (lf 13624500363) (lf 1080969471201927232) (lf 13624500363) (lf 13624500363)) (node (lf 4094107699) (lf 9150566950839874437184) (lf 4094107699) (lf 4094107699)) (node (lf 1794139) (lf 9932865572) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 1044938474622779440) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107389979) (lf 963875879145439248) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393259) (lf 108856349286436) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040911015) (lf 1044942875622441028) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 909828285167910968) (lf 3375385) (lf 3375385))) (node (node (lf 1466531) (lf 1117024657037197336) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 909835989198389318) (lf 680003) (lf 680003)) (node (lf 9298240007368016167084) (lf 127550328537124) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3375433) (lf 1098989367538090058) (lf 3375433) (lf 3375433))) (node (node (lf 33538393350157) (lf 9150449846254446313516) (lf 33538393350157) (lf 33538393350157)) (node (lf 113813078204559) (lf 765688905688498188) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 7231889380094826070054) (lf 16712130803) (lf 16712130803)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 59926403915789) (lf 8855401020266358947884) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071970524325265550) (lf 765688907835981836) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880247) (lf 828753596270444582) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887652990688889487364) (lf 1135014321366990912) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852154917) (lf 8043744299713359953998) (lf 7852154917) (lf 7852154917)) (node (lf 137453652033690) (lf 801732003069575206) (lf 137453652033690) (lf 137453652033690)) (node (lf 141304224653501) (lf 972885277557686320) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627475) (lf 963883575726948368) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 118760074313764) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1908841) (lf 972886381096009798) (lf 1908841) (lf 1908841)) (node (lf 3522841) (lf 1044936275599687736) (lf 3522841) (lf 3522841))) (node (node (lf 88859811084653856798556166) (lf 6420241642551826022428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 108858027245638) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 891810587452260388) (lf 16175194347) (lf 16175194347)) (node (lf 3260747) (lf 1098997064119550032) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204363) (lf 13086425104) (lf 1204363) (lf 1204363)) (node (lf 91277957943849737030778894) (lf 8855274920576303972398) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605361377491) (lf 7231952416195958210572) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554793) (lf 8707908129171172032550) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13892706443) (lf 783712100156669968) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 105013293711372) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 101165002326064) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 134148203872304) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638221) (lf 783712100156669976) (lf 103914654638221) (lf 103914654638221)) (node (lf 4094009373) (lf 1098983323579875366) (lf 4094009373) (lf 4094009373)) (node (lf 1080992019110461608) (lf 972892978165776466) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3227943) (lf 9002893916859104002108) (lf 3227943) (lf 3227943))) (node (node (lf 57727112241189) (lf 8855256896282189807644) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436399685) (lf 129749620613200) (lf 5436399685) (lf 5436399685)) (node (lf 70926084186161) (lf 882808885621522468) (lf 70926084186161) (lf 70926084186161)) (lf 3424599))) (node (node (node (lf 1171591) (lf 107213926793240) (lf 1171591) (lf 1171591)) (node (lf 35737416622097) (lf 9150666020136072118318) (lf 35737416622097) (lf 35737416622097)) (node (lf 134154513055892) (lf 8560172032700990390284) (lf 134154513055892) (lf 134154513055892)) (node (lf 9445854497302812229816) (lf 7453367404769078444074) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013723795) (lf 837764092583575568) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 105014770171946) (lf 8120705081) (lf 8120705081)) (node (lf 1876069) (lf 97866467639346) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 9002857882564526833714) (lf 17249050873) (lf 17249050873))) (node (node (lf 778263) (lf 819750793317302296) (lf 778263) (lf 778263)) (node (lf 9298023808194401632412) (lf 118753631862832) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16846250187) (lf 828753594659684388) (lf 16846250187) (lf 16846250187)) (node (lf 3391797) (lf 9003074060844199149628) (lf 3391797) (lf 3391797))) (node (node (lf 90068884478223274941366282) (lf 8855211866882985787432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175256455500754599946) (lf 828743704692326412) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679219) (lf 945864778902454308) (lf 7852679219) (lf 7852679219)) (lf 3228003))) (node (node (node (lf 5033271307) (lf 819750800632234030) (lf 5033271307) (lf 5033271307)) (node (lf 3959873587) (lf 9298239979323086733370) (lf 3959873587) (lf 3959873587)) (node (lf 1108003719927611542) (lf 93468420816932) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 101160438923312) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 864791188308672528) (lf 14429642887) (lf 14429642887)) (node (lf 136352328261800) (lf 134153237594228) (lf 136352328261800) (lf 136352328261800)) (node (lf 16443547845) (lf 882808890990297148) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935))) (node (node (lf 2214797329) (lf 981890277923356696) (lf 2214797329) (lf 2214797329)) (node (lf 96718788228421268288176160) (lf 891820484734795844) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16980484331) (lf 972870983906312228) (lf 16980484331) (lf 16980484331)) (node (lf 3473729) (lf 1062958370958999622) (lf 3473729) (lf 3473729))) (node (node (lf 26941055131661) (lf 7896026213243641315372) (lf 26941055131661) (lf 26941055131661)) (node (lf 15839346828) (lf 891789696731217932) (lf 15839346828) (lf 15839346828)) (node (lf 16712114419) (lf 115454895603748) (lf 16712114419) (lf 16712114419)) (lf 3506545)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 130303739125901) (lf 9150666019036560490540) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583965201) (lf 9002776796880513089548) (lf 7583965201) (lf 7583965201)) (node (lf 9150697582724241866934) (lf 882796791798988838) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11610988683) (lf 95660598820880) (lf 11610988683) (lf 11610988683)) (node (lf 7852236837) (lf 8855419053356566134862) (lf 7852236837) (lf 7852236837)) (node (lf 191323345494106) (lf 972868788909965350) (lf 191323345494106) (lf 191323345494106)) (node (lf 1153060609606975676) (lf 108857020432432) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1286173) (lf 1135020364117164048) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 129749620613156) (lf 1548349) (lf 1548349)) (node (lf 7584161833) (lf 1098987170662613062) (lf 7584161833) (lf 7584161833)) (node (lf 3522845) (lf 972878680756518968) (lf 3522845) (lf 3522845))) (node (node (lf 127005338443943) (lf 7600833263271384809500) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 1098987168514957382) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 97862709297188) (lf 16040943823) (lf 16040943823)) (node (lf 3440975) (lf 1099005860212703312) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1089541) (lf 107214061027344) (lf 1089541) (lf 1089541)) (node (lf 855780147877691534) (lf 7896071250339426730030) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564352149) (lf 828739303424589836) (lf 14564352149) (lf 14564352149)) (node (lf 136905775325369) (lf 93463857463338) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 26939175854093) (lf 963856087935844368) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925142) (lf 860280996711710732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 111060607123504) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 1098997064119550000) (lf 2056431) (lf 2056431))) (node (node (lf 846764701413228692) (lf 864783491727163416) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557187757) (lf 891817740988891178) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925227) (lf 1098993767732379730) (lf 1925227) (lf 1925227)) (node (lf 3522857) (lf 9002902924058358759484) (lf 3522857) (lf 3522857))) (node (node (lf 31339370061861) (lf 7600923335263932383260) (lf 31339370061861) (lf 31339370061861)) (node (lf 7047094343) (lf 1044950569250971730) (lf 7047094343) (lf 7047094343)) (node (lf 111225898279995991998988336) (lf 103360267517988) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3211609))) (node (node (node (lf 11208351879) (lf 774708756574732316) (lf 11208351879) (lf 11208351879)) (node (lf 26941055115281) (lf 8043645207327418089526) (lf 26941055115281) (lf 26941055115281)) (node (lf 65426915254355) (lf 8707754992490189996044) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615707) (lf 9002902914162754109482) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312403) (lf 1080958476085461008) (lf 10537312403) (lf 10537312403)) (node (lf 35737953443865) (lf 105015978131516) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047258149) (lf 1098976175546335282) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 1098976173398556722) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 963865983540641816) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 134148203995184) (lf 516155) (lf 516155)) (node (lf 1941613) (lf 91264834125860) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 9002902928456405270596) (lf 3424567) (lf 3424567))) (node (node (lf 129204361732267) (lf 7600923341861002149928) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698537163) (lf 81373256351756) (lf 14698537163) (lf 14698537163)) (node (lf 16443662547) (lf 1062958370958917668) (lf 16443662547) (lf 16443662547)) (lf 3211625))) (node (node (node (lf 10403029131) (lf 1116988376039227438) (lf 10403029131) (lf 10403029131)) (node (lf 133602945163411) (lf 9150512907644345892928) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526426882073) (lf 103364025614372) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366109) (lf 1062950674377408560) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330573028833030774806) (lf 1135007169977434128) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 94905178124558541550665754) (lf 12818186276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 945859285773598780) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 891813886658396216) (lf 3326221) (lf 3326221))) (node (node (lf 1319069) (lf 963883575726948376) (lf 1319069) (lf 1319069)) (node (lf 869299194305118368) (lf 945863680263340100) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980517101) (lf 97859890708516) (lf 16980517101) (lf 16980517101)) (node (lf 3178821) (lf 8560262136579375169606) (lf 3178821) (lf 3178821))) (node (node (lf 59926403964965) (lf 7084387488397454164012) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523139655) (lf 1044912086343516172) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114405) (lf 1062968266563715108) (lf 16712114405) (lf 16712114405)) (lf 3228021)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 129753983303820) (lf 7600878309163263246382) (lf 129753983303820) (lf 129753983303820)) (node (lf 12470404365078690807826) (lf 891789696731316236) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 9002902911963730853926) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11611119757) (lf 113254932348944) (lf 11611119757) (lf 11611119757)) (node (lf 1387172460931514404) (lf 9298239990318203011150) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 778319) (lf 93468420866090) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 1062958370958917680) (lf 1056887) (lf 1056887))) (node (node (lf 10478020867438799962124) (lf 1135024762163740688) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094124061) (lf 860285396503117862) (lf 4094124061) (lf 4094124061)) (node (lf 132506789404841) (lf 1044946174157324362) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522847) (lf 1062950674377703480) (lf 3522847) (lf 3522847))) (node (node (lf 6715398561535624495238) (lf 9297933718055750565916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821735768159698950) (lf 1098989367538212938) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040714415) (lf 882806686598234148) (lf 16040714415) (lf 16040714415)) (node (lf 3211601) (lf 9003074076237361938520) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155205) (lf 117660831105040) (lf 1155205) (lf 1155205)) (node (lf 8781505959233624260750) (lf 9298023799943902789678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449541) (lf 7305757406889440149516) (lf 16443449541) (lf 16443449541)) (node (lf 136905641238745) (lf 828755795293700138) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1204243) (lf 774711497837576208) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 909832137485139980) (lf 4362543159) (lf 4362543159)) (node (lf 1876131) (lf 9932865584) (lf 1876131) (lf 1876131)) (node (lf 1153058960071049406) (lf 1062977062656868400) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 270363) (lf 783720896249823256) (lf 270363) (lf 270363)) (node (lf 139100906021037) (lf 101161445556272) (lf 139100906021037) (lf 139100906021037)) (node (lf 8255266891) (lf 1098997066267263064) (lf 8255266891) (lf 8255266891)) (node (lf 3326251) (lf 1098981670956695612) (lf 3326251) (lf 3326251))) (node (node (lf 10920940896786848227366) (lf 9298023790048298139676) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7047159877) (lf 1044953867785855064) (lf 7047159877) (lf 7047159877)) (node (lf 1153054011731837160) (lf 891820483057057828) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3244381))) (node (node (node (lf 11275387012) (lf 864785697394393132) (lf 11275387012) (lf 11275387012)) (node (lf 62125695672337) (lf 8855401025763917086774) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038389123694614) (lf 1044912086343876620) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599019) (lf 8707908131370195288106) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691192343) (lf 837765192095219728) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719529) (lf 111060607295562) (lf 106115288719529) (lf 106115288719529)) (node (lf 7852564549) (lf 909828289731313720) (lf 7852564549) (lf 7852564549)) (node (lf 17248952513) (lf 846777890384609336) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564827) (lf 864791188308672536) (lf 1564827) (lf 1564827)) (node (lf 1564859) (lf 1044940128856637490) (lf 1564859) (lf 1564859)) (node (lf 110016824881924623630630956) (lf 1044926379994693668) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391803) (lf 1062957271447371844) (lf 3391803) (lf 3391803))) (node (node (lf 6862972516324592599178) (lf 9298239969427482083368) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 1044916486806503436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 1062960569982205988) (lf 16846315731) (lf 16846315731)) (lf 3260781))) (node (node (node (lf 13624270987) (lf 864791194952532022) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 9150548936441364922432) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711885015) (lf 9932767268) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419772) (lf 103359462211632) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 1116994970222805008) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 105015977410596) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638257863) (lf 1098981673104474172) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 8560181064089500958776) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 981902372551442456) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1062957271447494724) (lf 565315) (lf 565315)) (node (lf 139104127590573) (lf 108856349163556) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342661) (lf 8707908146763358076998) (lf 3342661) (lf 3342661))) (node (node (lf 33538393350181) (lf 7600923344060025405484) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465358) (lf 747674509326467084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147479) (lf 1062977062656868388) (lf 8121147479) (lf 8121147479)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 9297978763947629002798) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309215443) (lf 1062926485121531916) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950812216) (lf 1062940778772955174) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301739535) (lf 136347495104528) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 9298140915524447191126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2097312) (lf 972870987933220906) (lf 2097312) (lf 2097312)) (node (lf 974959) (lf 118753162035248) (lf 974959) (lf 974959))) (node (node (lf 103914386186389) (lf 1117024657037197328) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362575901) (lf 91265841102886) (lf 4362575901) (lf 4362575901)) (node (lf 136904835899561) (lf 9932865616) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 882808886426894396) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707295297670) (lf 7895990175650529263644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963883583311200390) (lf 12818546768) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856913457) (lf 101161244229668) (lf 62129856913457) (lf 62129856913457)) (lf 3227987))) (node (node (node (lf 13221601413) (lf 136352529055760) (lf 13221601413) (lf 13221601413)) (node (lf 62125695688749) (lf 9150548926545760272430) (lf 62125695688749) (lf 62125695688749)) (node (lf 134154915823812) (lf 8560136003903971360780) (lf 134154915823812) (lf 134154915823812)) (node (lf 141303956054201) (lf 846770193803214890) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10134659219) (lf 1080956277062172688) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 1044940126306500620) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 828760197903614002) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 828760193340211250) (lf 8658067521) (lf 8658067521))) (node (node (lf 221207) (lf 963864884028997656) (lf 221207) (lf 221207)) (node (lf 139101174472861) (lf 108864469516336) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906726091) (lf 1062977065341255784) (lf 15906726091) (lf 15906726091)) (node (lf 3506479) (lf 9002983988851651575868) (lf 3506479) (lf 3506479))) (node (node (lf 15637881001) (lf 8043744272225569259548) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 1099008059235991647) (lf 1663051) (lf 1663051)) (node (lf 140753663525096) (lf 1062957271447273508) (lf 140753663525096) (lf 140753663525096)) (lf 3318163))) (node (node (node (lf 1376390) (lf 1080958476085649452) (lf 1376390) (lf 1376390)) (node (lf 62126769446929) (lf 9150449853951027707962) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108004270019068102) (lf 9002983962463372509196) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16846315707) (lf 1062947375842476080) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 981880382318559248) (lf 5838921751) (lf 5838921751)) (node (lf 105565532897448) (lf 118757188690008) (lf 105565532897448) (lf 105565532897448)) (node (lf 16443580645) (lf 101165002620984) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 7305793459875714990136) (lf 3195139) (lf 3195139))) (node (node (lf 855771900466610318) (lf 864793387331960856) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 35738222010417) (lf 1044940129259290680) (lf 35738222010417) (lf 35738222010417)) (node (lf 13429788193594314358828) (lf 846770192460890148) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3350935) (lf 9003074065242245660740) (lf 3350935) (lf 3350935))) (node (node (lf 8633913991695749628042) (lf 8855220876281263800364) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906414733) (lf 76969035464716) (lf 15906414733) (lf 15906414733)) (node (lf 2007157) (lf 127550328799268) (lf 2007157) (lf 2007157)) (lf 3375473))) (node (node (node (lf 7453250302387237781643) (lf 1080971125838446656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825623077) (lf 9298140903429819285568) (lf 3825623077) (lf 3825623077)) (node (lf 51133398278219) (lf 127553281785892) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 1062952873400696880) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361555) (lf 981890277923356688) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 108864469516324) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 1098986071150985284) (lf 16577781959) (lf 16577781959)) (node (lf 3408153) (lf 7969903268128231079992) (lf 3408153) (lf 3408153))) (node (node (lf 88255274378863047984037892) (lf 1135039055815114776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 108864469598278) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 129749620228132) (lf 1957999) (lf 1957999)) (node (lf 3424585) (lf 9002983996548232970314) (lf 3424585) (lf 3424585))) (node (node (lf 59927477755949) (lf 9298023798844391161900) (lf 59927477755949) (lf 59927477755949)) (node (lf 130855776895174) (lf 6789167508031340363788) (lf 130855776895174) (lf 130855776895174)) (node (lf 16712130791) (lf 828753594659766310) (lf 16712130791) (lf 16712130791)) (lf 3473785))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 59927477723149) (lf 9150548925446248644652) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583965263) (lf 7969759128750899150860) (lf 7583965263) (lf 7583965263)) (node (lf 16577781975) (lf 7969822193439333613606) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652997285959254020) (lf 85763786211344) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4094107685) (lf 8855401038958056620110) (lf 4094107685) (lf 4094107685)) (node (lf 137453651968154) (lf 828753600833847334) (lf 137453651968154) (lf 137453651968154)) (node (lf 139104664527037) (lf 1044942872669356080) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111123) (lf 981897974504865808) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 118753631862820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8121032807) (lf 108861584015430) (lf 8121032807) (lf 8121032807)) (node (lf 3391773) (lf 1062950674377605176) (lf 3391773) (lf 3391773))) (node (node (lf 88859811120682653817520134) (lf 6715389547731715719196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1459221259480481796) (lf 1044943972181205062) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194343) (lf 97861903990820) (lf 16175194343) (lf 16175194343)) (node (lf 3293515) (lf 129749620588624) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 94568939094032) (lf 1335443) (lf 1335443)) (node (lf 96218744414351) (lf 9150422825756193669166) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 7305739392490930634764) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554777) (lf 9003074048749571244070) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11745222791) (lf 819740897712504848) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 81373256474636) (lf 135801968418983) (lf 135801968418983)) (node (lf 942187) (lf 103364025614384) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 118753430536240) (lf 2105583) (lf 2105583))) (node (node (lf 103914386137229) (lf 864776894657298456) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107757) (lf 105014769352746) (lf 8389107757) (lf 8389107757)) (node (lf 1117020816129425576) (lf 115458653782098) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309863) (lf 891816085681651772) (lf 3309863) (lf 3309863))) (node (node (lf 31339370061863) (lf 7084387479601361141788) (lf 31339370061863) (lf 31339370061863)) (node (lf 5973270597) (lf 134153237332048) (lf 5973270597) (lf 5973270597)) (node (lf 62129722499121) (lf 891816085010481188) (lf 62129722499121) (lf 62129722499121)) (lf 3473751))) (node (node (node (lf 1237127) (lf 95668450738200) (lf 1237127) (lf 1237127)) (node (lf 62126769446959) (lf 9298239972726016966702) (lf 62126769446959) (lf 62126769446959)) (node (lf 134154915709076) (lf 8707745985290935238668) (lf 134154915709076) (lf 134154915709076)) (node (lf 9187586568371679461560) (lf 8707746001783609655338) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013756563) (lf 864785690750451728) (lf 12013756563) (lf 12013756563)) (node (lf 3825541145) (lf 12819005488) (lf 3825541145) (lf 3825541145)) (node (lf 7315726437) (lf 972875385979732018) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 882803388868755506) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 837765192095219736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1135011022429847708) (lf 12818546736) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16846250155) (lf 846767993437601828) (lf 16846250155) (lf 16846250155)) (node (lf 3424565) (lf 891820483728162884) (lf 3424565) (lf 3424565))) (node (node (lf 90068884532266470469812234) (lf 9150359772062875484200) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12175328513094792527882) (lf 846758103201841164) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7718199347) (lf 972886377069330468) (lf 7718199347) (lf 7718199347)) (lf 3260771))) (node (node (node (lf 5033385995) (lf 864786796906020910) (lf 5033385995) (lf 5033385995)) (node (lf 7718002739) (lf 7896134310629814681664) (lf 7718002739) (lf 7718002739)) (node (lf 1777753) (lf 9932505124) (lf 1777753) (lf 1777753)) (node (lf 68727732084845) (lf 972878680487821360) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429905047) (lf 963870381587218448) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 134150351650911) (lf 1531963) (lf 1531963)) (node (lf 1099008067021611204) (lf 891816090245054524) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178765) (lf 8707746009480191049784) (lf 3178765) (lf 3178765))) (node (node (lf 4362346521) (lf 1080969471201902616) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268019740704) (lf 909834883244310596) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726061) (lf 1044928579017981988) (lf 15906726061) (lf 15906726061)) (node (lf 3506497) (lf 1098987168514834502) (lf 3506497) (lf 3506497))) (node (node (lf 59926672416811) (lf 8855256905078282829868) (lf 59926672416811) (lf 59926672416811)) (node (lf 129755929673868) (lf 909804095509135372) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980549875) (lf 1062964968028782628) (lf 16980549875) (lf 16980549875)) (lf 3539313)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 130304812884109) (lf 9298239971626505338924) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271052884099088) (lf 828739301008605196) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2039929) (lf 8560172046994641551398) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049477) (lf 100059182202896) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387141674337452068) (lf 9150566958536455831630) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 191321265094684) (lf 91269397970982) (lf 191321265094684) (lf 191321265094684)) (node (lf 1153060609606910140) (lf 972886377069330480) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 51129237069837) (lf 981902372551442448) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362575931) (lf 134153237332004) (lf 4362575931) (lf 4362575931)) (node (lf 8121032745) (lf 111060607172682) (lf 8121032745) (lf 8121032745)) (node (lf 3359007) (lf 8560262128882793775160) (lf 3359007) (lf 3359007))) (node (node (lf 100616656707719) (lf 7895981168451274506268) (lf 100616656707719) (lf 100616656707719)) (node (lf 5839118407) (lf 111063492853834) (lf 5839118407) (lf 5839118407)) (node (lf 16040943791) (lf 1062947375842476068) (lf 16040943791) (lf 16040943791)) (node (lf 3457359) (lf 1099008059235991632) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483134469) (lf 100066497314832) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260774) (lf 8043645202929371578414) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443400389) (lf 8560117989505461846028) (lf 16443400389) (lf 16443400389)) (node (lf 141303956283625) (lf 972870983906361386) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 44533509398541) (lf 1080949679992307728) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651826838) (lf 105012756086796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 9932767280) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 127550328897584) (lf 2056383) (lf 2056383))) (node (node (lf 846764701413228684) (lf 1080956277062172696) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557187741) (lf 105014769614890) (lf 106115557187741) (lf 106115557187741)) (node (lf 8255283307) (lf 118757188665432) (lf 8255283307) (lf 8255283307)) (node (lf 3162411) (lf 972880879511273532) (lf 3162411) (lf 3162411))) (node (node (lf 57727649128485) (lf 7896071240443822080028) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047159879) (lf 1062964968028889170) (lf 7047159879) (lf 7047159879)) (node (lf 111225898279995991730552880) (lf 1044938474622779428) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 878307490923020316) (lf 13355835527) (lf 13355835527)) (node (lf 62125695672361) (lf 8855301946572114755638) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106587159) (lf 9002902897670079692812) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615675) (lf 1044928579018293290) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 1116987273641295888) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023593) (lf 107764958527556) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852630117) (lf 846777894948012088) (lf 7852630117) (lf 7852630117)) (node (lf 2105593) (lf 9003056040948131495986) (lf 2105593) (lf 2105593))) (node (node (lf 1564833) (lf 1080959575597105176) (lf 1564833) (lf 1564833)) (node (lf 516151) (lf 882810542271004722) (lf 516151) (lf 516151)) (node (lf 68727060930667) (lf 945847186716147748) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506487) (lf 909834882237677636) (lf 3506487) (lf 3506487))) (node (node (lf 102815948431499) (lf 8855301938875533361192) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772278987) (lf 945837295004172300) (lf 15772278987) (lf 15772278987)) (node (lf 16443662515) (lf 1098987168514752548) (lf 16443662515) (lf 16443662515)) (lf 3260777))) (node (node (node (lf 11476770955) (lf 1116999921649516590) (lf 11476770955) (lf 11476770955)) (node (lf 133603213598867) (lf 9298086860234290741312) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120901657) (lf 107762072191012) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366077) (lf 1098979471933243440) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1261056277933662230) (lf 864793387331960848) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 94905178124558541550600218) (lf 105015306240036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6912794663) (lf 103364025876540) (lf 6912794663) (lf 6912794663)) (node (lf 3211535) (lf 7748524324844804292664) (lf 3211535) (lf 3211535))) (node (node (lf 1581217) (lf 981897974504865816) (lf 1581217) (lf 1581217)) (node (lf 1153027620231151800) (lf 972885278027612228) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104396091565) (lf 101158828245028) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227973) (lf 9002983994349209714758) (lf 3227973) (lf 3227973))) (node (node (lf 33538124898317) (lf 8855274919476792344620) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028331806795) (lf 1062926485121433612) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980549861) (lf 1098997064119549988) (lf 16980549861) (lf 16980549861)) (lf 3277173)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674252) (lf 7896026214343152943150) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12470512451469747699730) (lf 76971183046668) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528305946681) (lf 945847186716491814) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 774704907278172292) (lf 117653515730960) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1499191) (lf 9298276019115222040654) (lf 1499191) (lf 1499191)) (node (lf 2097368) (lf 801734202092830762) (lf 2097368) (lf 2097368)) (node (lf 1056863) (lf 1098987168514752560) (lf 1056863) (lf 1056863))) (node (node (lf 10478164998020239958042) (lf 1080983764853276688) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107771) (lf 860288695038050342) (lf 8389107771) (lf 8389107771)) (node (lf 136904835915945) (lf 1098989369685868618) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178789) (lf 9003056044246666379320) (lf 3178789) (lf 3178789))) (node (node (lf 8486322024707362447522) (lf 6715398554930970476572) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127008023109831) (lf 115461539381328) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 891813885987192868) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293521) (lf 1062977062656868444) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1220741) (lf 119857706909712) (lf 1220741) (lf 1220741)) (node (lf 26941189365801) (lf 8855364992568851546158) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564237461) (lf 7453331359479384997900) (lf 14564237461) (lf 14564237461)) (node (lf 136905641238713) (lf 8560118005998136262698) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422773267) (lf 783718697226534928) (lf 3422773267) (lf 3422773267)) (node (lf 3825655833) (lf 105012756348940) (lf 3825655833) (lf 3825655833)) (node (lf 1925351) (lf 127553281785904) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 1099005860212703280) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 819749693805658136) (lf 270359) (lf 270359)) (node (lf 139100906021021) (lf 105015977410608) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181262891) (lf 127553281785948) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 972880879779774524) (lf 3359023) (lf 3359023))) (node (node (lf 12416524455) (lf 8043708243428550230044) (lf 12416524455) (lf 12416524455)) (node (lf 7047159889) (lf 1062968266563772504) (lf 7047159889) (lf 7047159889)) (node (lf 132507124990184) (lf 107757508788260) (lf 132507124990184) (lf 132507124990184)) (lf 3277149))) (node (node (node (lf 1097860) (lf 878307491996762156) (lf 1097860) (lf 1097860)) (node (lf 35737416572945) (lf 9150666024534118629430) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311441748167) (lf 1062926485121794060) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 846774590507466800) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 864786790262095888) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184567) (lf 12819005520) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852564517) (lf 101165002522680) (lf 7852564517) (lf 7852564517)) (node (lf 2105537) (lf 846777891189915704) (lf 2105537) (lf 2105537))) (node (node (lf 1237135) (lf 981884780365135896) (lf 1237135) (lf 1237135)) (node (lf 1564855) (lf 846777891391242296) (lf 1564855) (lf 1564855)) (node (lf 13429734148749317144620) (lf 1062940778772611108) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440955) (lf 1098986069003206724) (lf 3440955) (lf 3440955))) (node (node (lf 8633913991695816810658) (lf 6715398563727063498796) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15906463941) (lf 1062930885316018188) (lf 15906463941) (lf 15906463941)) (node (lf 16846315699) (lf 115454224498724) (lf 16846315699) (lf 16846315699)) (lf 3309933))) (node (node (node (lf 11476885643) (lf 1080969471201902627) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 9298122889031309770816) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711885015) (lf 115458653700132) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 972880879511109680) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959660571) (lf 1135009369000722448) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 107764957872164) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638257831) (lf 891820488291565636) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 8707755016679445807160) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 1080981565829988376) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 1098986074036666436) (lf 581699) (lf 581699)) (node (lf 15906676909) (lf 5369102372) (lf 15906676909) (lf 15906676909)) (node (lf 3162439) (lf 9003056051943247773766) (lf 3162439) (lf 3162439))) (node (node (lf 26941055082509) (lf 7896071249239915102252) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929432590) (lf 8560036924712169029644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 1099005860212703268) (lf 8121147447) (lf 8121147447)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 2349006864) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 7084387489496965791790) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 1098955282677366796) (lf 14430134419) (lf 14430134419)) (node (lf 113643491687329514818043960) (lf 1098969576328790054) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5301985295) (lf 138546786795536) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 9150666044325327929434) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17181638816) (lf 1062942980480794666) (lf 17181638816) (lf 17181638816)) (node (lf 974943) (lf 6174670896) (lf 974943) (lf 974943))) (node (node (lf 103914386186381) (lf 1135039055815114768) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389140541) (lf 972868785353195558) (lf 8389140541) (lf 8389140541)) (node (lf 136905372803241) (lf 127553281785936) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326245) (lf 7969876248729490063420) (lf 3326245) (lf 3326245))) (node (node (lf 1384489) (lf 8855220867485170778140) (lf 1384489) (lf 1384489)) (node (lf 1035941177349128326) (lf 6376095824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856716849) (lf 1044936275599491108) (lf 62129856716849) (lf 62129856716849)) (lf 3277139))) (node (node (node (lf 13221666949) (lf 138549404860432) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622121) (lf 9298122879135705120814) (lf 35737416622121) (lf 35737416622121)) (node (lf 118761350267028) (lf 8707709956493916209164) (lf 118761350267028) (lf 118761350267028)) (node (lf 136904835801273) (lf 8560136020396645777450) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403094675) (lf 1134999473395925008) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 1098955282677751820) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990851) (lf 846774596413128754) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 9002839868166017318962) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 1080958476085461016) (lf 221199) (lf 221199)) (node (lf 864795044787617948) (lf 111063492804656) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15906726059) (lf 1099005862360285288) (lf 15906726059) (lf 15906726059)) (node (lf 3211569) (lf 1044938474623041596) (lf 3211569) (lf 3211569))) (node (node (lf 127555698237606) (lf 9298239962830412316700) (lf 127555698237606) (lf 127555698237606)) (node (lf 58829979639883) (lf 81373255991308) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 1098986069003108388) (lf 1990771) (lf 1990771)) (lf 3514795))) (node (node (node (lf 1376388) (lf 1080971124496269356) (lf 1376388) (lf 1376388)) (node (lf 91882494649641645491191848) (lf 9298023806540972556346) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 972895731106496662) (lf 8707908114877520871436) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16846250203) (lf 846777889042399280) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 1080959575597105168) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780456) (lf 127556167827560) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15638241477) (lf 1044936278552674360) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 882806687403638840) (lf 3219847) (lf 3219847))) (node (node (lf 2214830105) (lf 1080966172666970136) (lf 2214830105) (lf 2214830105)) (node (lf 96716463925156082222497824) (lf 1098983324787834936) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 139104396091627) (lf 882798990016725028) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375425) (lf 9002920943954426413126) (lf 3375425) (lf 3375425))) (node (node (lf 1417261) (lf 9150368781461153497132) (lf 1417261) (lf 1417261)) (node (lf 15839346884) (lf 828739301008506892) (lf 15839346884) (lf 15839346884)) (node (lf 8389599349) (lf 129749620490276) (lf 8389599349) (lf 8389599349)) (lf 3441009))) (node (node (node (lf 1155085) (lf 1116998271643877440) (lf 1155085) (lf 1155085)) (node (lf 7852204083) (lf 9150666030031676768320) (lf 7852204083) (lf 7852204083)) (node (lf 104576584825608357357895706) (lf 129752305074212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180221) (lf 1098981670956531760) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361547) (lf 1080969471201902608) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109995) (lf 108858027065380) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781927) (lf 909835986312708166) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 945857082321141816) (lf 3424537) (lf 3424537))) (node (node (lf 1368103) (lf 1135043453861691416) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 108858027147334) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 134148203610148) (lf 7584211023) (lf 7584211023)) (node (lf 3162443) (lf 1044946171204436042) (lf 3162443) (lf 3162443))) (node (node (lf 59926672416781) (lf 8043708252224643252268) (lf 59926672416781) (lf 59926672416781)) (node (lf 113813011087502) (lf 6936741460621285212172) (lf 113813011087502) (lf 113813011087502)) (node (lf 16712130775) (lf 1044926379994775590) (lf 16712130775) (lf 16712130775)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p25371 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7e3ae871e8ddb1d7437647b98f7a1ee23cbc7bd0f2d1bae3de86ea8fc31f8c3f0478f8fc61e3a39dc7e30e751cae3f1872a8e8f1fec3a347a58ff61e923bec7fb0ef91fbe40588088eab202c3aa474590161d123e2c8130f891b7640986dc8f47204c3d1478b90261e2a3a9c8130ea51d2640987488fb71f6c3f747b78fb61eda3dac7f30f691e0e3f987828e831fcc3a046e98fe61ba2050c80501411eb640287ac8f2b20143ca473f900a1cfa38ac8030e291b6640186d88f33200c3cc46a190321a82408c81d0d411f2e40a86a08f93206c35047c7902e1a823e2c8110d4112ae3e384aa8f871f1425547c18f8612aa38ac7c109551c4e3e584aa8e231f2425541478e26051a387c715028d1bbe38881468dbb1c3c0a340a18dde0282008c6dd00211b6636c801085e30d3417842e9869a0ba2176c34d05d90bbe1a682ee88ab124c22a445189261142229c49308a50fe624a83f887e712541f943f7892a0fda1e2c37907890f261bc83c887870de41e1441986f610621b9c16f06e540be0bb902ea06705e4819502b86aa40aa803c4df200d404e29b90129ff717647fd504982da126a7f2c04b1fc93f3e0bd8fce9fdf0d347f74ebb86b23aea117c359045d08d61ac823483ab05e40ea41d982f207620ebc17903ad0f561c083d49f5705ec7d542ab86ae0aaa157c357055d0ac61ab82b086170d54185430586aa0c12181c3550605066e0bb819a833b05dc0ce41db82f2076a138c17b04e109d60bd8274884f0e0c213419582ee06521d0c37f07410aa61ab82a8855b0d5c1564fad86aa3eb213cc17b04f109ce0bd827284ef05ec13b41dd82f207721d1c37f07450e7e1bf839e87370dfc1cd439d86fe0e721b7c35306dd40860bc9020826705ec0994fd586ae3f52823c4dd0be141167e68fd5083e107413b46ff8ff61bfa821c4b90be11ea63df87a88e9b1fec3a650418b1616d281fc16b06e113fe27f84f70c8540f605380a3005540ee126824f11fd40e626d85268e1b1dac386503789ee149a81ac5870b0a130a3fcc7fb0ff104a635286ab0d11022607f8089025140ce1c0854909850c1e1aa8306a063012402a47358eba1cd2817c049033513ee27f84fb0d6940b61248a32840f07f41038bdca0571964183502986fe13d41cf419782ee13dc0cb50278136088a184c355061140961aa86590611408e080812ea043152403d81daa03f1ae42ef867684670d64119436d86a605ac1b641c382ea018c0e1501d845e406e2c9858f0985071e0ba8063038d0dce36b8372a0331aac3518648a02f1aec33b501586aa172c2e7830aa02705d403481c6a023173421f44d189a20e1a3b9c7bd0ee5403e36b849ca01b1b5c0b78370a01716041a8824901360882804c6bd06c5401e26d8dbca00b35cc2d38db6a0073fdc36286b49ffb1b5c7fe500180d207127ffc24304b2235a7fec16f093d3fee0648426853b0d3c14e4ff980563ed413682ac8e6f204c39b470790161c1a7fbc6550ca6130a7fac5410b2d06660bb81989fe70d4c1b9469381561a4a7f8c65b084212127f7c65101f60bb27f6c3550cc2161435a4fe186aa198c35a464b82de0dca099c5d9019209d2098c131029204ca2adc4ab1fc2156a323c64b0d4a191a7f5c7d30e353fa63d188130df53f9e336855a9fcb12cc256839e9fc712ac7f0c7d110061f027efc5a30aad3f7629885569fb70be40ae4fd98e421f423e9c7f30fa53f5e09280969fab182c07382ac8eff1dfc401876c9fa7067c02c4fd1803a005402b4fcf8bae198c13b4fcd8c16039c2304fcb8c4a18bc35a4fc981ae17d47e3c0f11f8b18847e1c7030f7e1ffa7e0c5890b713ef60a6814b04661ac41574ebb8b1608ca2dec34f01aa17dc14f86210e92204c3fa455d8cae121202fc06f012d017602f801300b915662ae84a10ab102f605e80d08b6f16dc35385bc817f14c42ad40bd817e02f40ae46938b2a1002118c35904611a4634886a30d251ca60bd8eba800f001c0008fbc8dcb1b943944fbf8fd21dde401877e8db71b6c3bb47cd87ba377a397c8030e5d001600280010a6607123cfc097004a0342370c6e10f3d1b7e36f87cc8ef31b7c3bc4fbd8a620f1a7ddc7830fe61e727dcc6e30e651e1e3bf88030fa11c8e4028722845b0d6411646e38dc61e1a398c723100a1cc27dbcbe309be2fb2390c8030e411bd63f186f49f6b038c06f802a86e30d4c1b84fb3820612127d8c09b048a02ca7d7c5b909b616ea7d6c32f02d60dc21b2c34b06c93eae060827492b7256c7d582cb057225527d5c95b14a20adc4b4495b858a0ad4161895a9f53302c5fd82051c61302e0fc81f703c2302a7d3cbdd1afa07cc6ac4ec59bda35e40ff8bea9aff37e46bf81ff17e1307e10281f9183d3aee06085cf04e912ee0bb8023097606726c8c14d02a604ba150c2a105c1360e1db8f2082fb05c40be4d819b023aec6c18db304fa3b126c0cd81051209ec1438d909f473e8c14482871afd3e7e35486a302020c1a6c1c27f0516360a435c86b10fa20cc124886890d73e7c435824510753e966b882851cad3aee6c08eba9d7f030401584bf04ed360675f8283051a360275fcda305023afa7d1cd6f051a39ba75dcd931d760a1476d4fa19f42169c2d08e7a9f4339f42d48f409f3f091c12e882c9f3b091c12e88e083e307c40fe82031ab1) (q (ReplayFast.packedGroup 6 0x22040c4847f01ea054c0818233045a29ec35385950382124424d8a6d05de11cc04e875b100e29d223fc357210e40f40ae822d03963ed2111c66501fa088c23f40fd81fa033439c812d012a0d0223fca5d14a209944ad8901081a09c475e422392021034332822307a727ec1a082551ce9088e4b4890102ca103435d887f110239a41e982c713a211fc519809b0b0202cc37886f70e6e1f9411185af02fe14140df447f812a2d221e9c90108fe25a41e9805c8e7303f440643d39cd202540b28a5d0c9e1aec43f8881166a397c4018a330136160439c8a7b020604ac1e988151b1a399a39cc34d01f61ce4111817f0e7a098c7f7875b0eaa051c3e580d318591cf615482ab01a617cc7d84739869a1cf439c873b028e1d5435080d305da17cc86748038312432c0e581cd0416200c0df8e6d055e19b430486051cde13742614e69812a21fc440825b049227445198b498312432c0e58803055e0aa43588605046609dc0a9880d819a04aa401c151210e3ed223fc09512d2059452e86bb10fe22044018e791cd22d2416389d108fe28cc04d8581101a03d407d812b14f60f4c40a8ea71b1b11ac53a480d8c9e0d3440682ed0eb61d643aa81470e761f2c069822302fe30b62f982ae901b193c1a6826304fe3f5433b8a75101a201e06b814688ff0d5c86581cb08fd200e1ab8297012a21fc440810d04b609244e88a33219606240e58c2d08fe364409880cf20f511fe0e0809514ba21fc440820b08fe43d453d447f8c9e03ec177875b0ea61d74403847f202e0ef413f828b07ce363463d838b1006382608e8fc8985b077c76b8c2d1c12082c6ce8f15005e15440be87170e3a1c8437581810012021a87ac1030256033486250ef81ba43ba879c0c104e143c60738462a1df124c1a685f904ca0a743a88810a1db027404d8a38a1d7109c22250b98f161e8c85c83f685c708cc0c5819305c543a681e8232a1cf02ac11950d78bf20a72383c707201e26ca383c707201e2402383d0d7201e1c1a872c03700ae438e00f80d0a0a7029c02b470782c2127424c86a308ce11cc4b48a7501ae103407586fb0dfa1e2c38390e3091629ec86e905314d943761e690dca1c7347408b842d01ea03e42428a7aa09b413408a508da11a1e32870c70f0f25437e06e85f91f61437635186a7090e054c20050db85aa3fcc86cc6a50d4e433286bd00f14fd43560799083a10602c2869c03b012d43460e58230a19f098c15650cb831208bc11686b12195428e1fb83f509d6428c1e450cd831208cc865c157055d432620d8fcca18f140402983a0a0d30cb4834501d81564072856c3552159431601b8fc90055430e2b785b8a183042c183505f8dae417a08cc365023242fe3858766a13339d460b82011aed41a683481c906e205240a69098a12f03dc84b50bd81fa03fc01550978632425a85dc0d501e142e634e8452a16f03f4066812ca16b1b2432c868ea1671e2c1fa50b18c061ad2857c58307e942b632e83072157174c35a50a98daa0dc2110c5830441429e36f8718a14b1a9c11950a38dc61c42850c04b00ad427e32b868ea13b0c8c35e8364a13715c410c506983921a8c353830902a641a284cd0690d5a0c2284bc64f05dd4256369849ca12714fc0eb4c0583ee3012848c6d3208919e61b28679211f1fbc3b0508d8f4a114a845c6c9208942260b6900ea10f0244067812aa10b08b4119858f03b5420e37f86f2a1031b2482f507f86c641f682580f0a0f70acc4ad8189045a08cc0e586b120f33ed41575077813e0fda83ac56b098541ce1c790718bf20374229506f8ae216da836cbe9180a078460b506b8cba0414137830aa0b316041239058a0d307241185059a0b2413c2d6480f8dfe03b2386c70d101d419e07d865105dd41960ee8214833313dc0cc506389ea0ff2830c0f90916193423f505f82de127282ec3cd0d25416e0858663090d41660b190578d860d9282ac6f70ecd1f863f085aea0a70274828c57f071e0fda827c7690fcd413638386fca0971c0c3b3504582da127281dc38f0775409e75f80b2a03b1654118500988e60e82800c54d04291cb639687e69fff02cc75f85ae8e6b1b843b847138e6a1c4a7fcc0d701d93f9e04d80b29faf05ac7f94fc9808a011c0ae43d382063fc406780cd085a09dc24284830d560f4c7da82ac9f7b136c2914fb1828e1f2275fc6f90fcd015600e805486e70d4c1b9481d813a02ca40dc58b045d20663a982ec902f03242ec8276902b0d5c822481386ae3fe2405c359203920262368fc88b7b0afc2de4805899e3f9a401c17b1d7d1fee125903a840f080c10347f386a2409a3f1c25b1ffd13461a5900886eb0dd426847bf8a6e40023dec6d50b711ebe0a78fbc8c971b4c325476b806a3f5a1b3c34b06cd08861a88220838b05d40e243cb86f20f2a20bc1691f610a7e1a7829e830f05cc0c3418382e6060a0c2c173030906060b9818084470d4411143c786f20f1a14dc34f05350bae1a682ea844b0d44112436386960d8a1b0c34b06c10d7e1a5835e870f0dd41c3437b86f6105a1cac3770729104e1bd8412882b0dec20a447f892211fa1fac49507e91c3e3b5870e8ed31dac3b447518ed61d42396c76b0e591c163b587048df31dac37c41478f7e051a385c7bf0e151e463df87908ebb1efc3d746f78f7e1bda381c7bf0e05) (ReplayFast.packedGroup 6 0x1c7225dc35506ae43cc5674197840a05f20cac5331009021e032847d079101f603e8aab2232021c5a78b50817f3fac2ab408796aa0eb4555807d169e2d4a03ecafd16aa13340b88b5916be2ca403e83d9010e0ddc275819502fa1c5c38d87d3032e0eb45c78b9d0a6202fc38a866d0b8e2e9c2178b96832f2d540438b5f00fa0f745ae408796be01f41ec83dd16522d6457e8b55099a2aac88c8b8916fa2dec2d085310aae1f6438f8b7702f901f65948b5915fa2d542668aab223201f40ca817d010e1c6c59e87d3160214cc2988b2d225e2dea0cacb771555021e5aa807d16522d6457e84cd02fa1c6c3e983ad16822c042998531165e44bc5c7407d97462d7c5aa819715564464359815b0d520d641a983d7080616ec03e8ab3156e2ad455e8aaf0b520fb45358245146d01f60ad8b5f07ae2ca45ac8afd16aa1334555911906ae0d6425d817702aa06540248039033e06740be84b70e2e1c743bb86eb010e01f40158b3700c644cc59f8b7d171e2b5c29b80c3079244ac1e34b3f80c62aac88c80af167a2da459f4b3796aa2aac88c8b2d075a2cba043cb2916b22aac1aa8359222e082c0ee8061010a021c5b080af168e044c59b4b61973a044c5b04b2996be0e1457e8aab20262d8c59450139556077c88b8afd03ee07ac5934b5f96aa2aac88c8b5f16aa2aac88c83b307522df25b4c53707da0f1a594caab03be445c57e8aad03da2ca25b1c3dd07b244c45944b5f96c60eb45b44b5995fa00cc13e828515fa2aac89b8b59202610ec5af4ba395562d5488c8b8916bb0eb45d14b55832e2aac89b8b5d15fa09f45aa5145847609445184b01898e2aac2d1855703be079c0ff911715592bf60cb8b091556446457e83ad16012d2e02483d296731b9c3bb83c68e671ccc3758ac29667092412e8948832f2aac1ab83590376065a594caab03be445c5948b3916962c9c1ee81eb155d2ca655581df222e07dc0f08b29155a0f745995013a0262b2a594c1df03c2445c59451438c6a1482809c27d169e2b22389c5370e26404a5aacb4f16a9445e1aa835706b2075c88b81d4a283270412289c2a27f1b7c288513d81ae402c89dcfc301d944e625e85f0a26f06dc0ca4b77833e06525a7c35506ae0d6413982710972007c0ce4b1386aa0d5c5bb8b13169d44d603781dca267018c04251318d5e0d54359835706b2077c89884b70a96067400e81d4a2630d541ac81df03f207b40eb8b26a25f0d541ac912d8a9201ec0ee512b87da2e7423e8b96a25307dc0be5125911e0af44494abd8d661aa42dd815b08062af45598ab5155e0fb42d48908a2330d5c1ac850100a6067288bc4b7003a067288ac7170e3a1c6c3bb86eb0fa60f1c042840b0aad3f7e22b8b2580960e82591c0690a6e0f22590c773070d2c6653f82bf149d2c5e1aa835922452ba61aa835921252aae5558ae8962b131c7ef4b138b9e09ca561c063010d2aae88b819f222a2c5413e8281050a2b0c58b8b19164a2c8c89286371642133458d8127155600bc0be8b130dd31ba438d4b1b86aa0d4c88c4b1386aa0d6408681271556021c030806300ca2c4c58d854903b9449688a8b1504fa449458b4b23a22a2c541428b2505022c64561835506a6077c19f8341024e1a1c591512786ae0d4c31c82e0a24b0d5c1a982e0a24701bc0ea51218e321b7c38d87d3099a07e42d18557223f1294288511d89ea0e8288dc5c701760dea591cb23040a2aaa88bcae9222a2c541ab835304fa445a88cc5eb0685445e16e8b16a22b0d541ab90f3158506561ab835900920652889c31f09a144461a6864f0f89443e3a4875ea21b05e40bb822ea2171b3428f85b4a157175c85550d1805640f486851098bce17bc80d41cd846208cc0e6818d0985441e35284628c3317d42348618a20b160420682490b5d127e369849ea15f05342004663813e42ba085c10b0cc61212881c6cf0c8944063679048a1ff1b2424e5055a0aa0d9a87ec0f70c9e0bb287dc6c90af20cd434750f98c120ac287bc6cf093543d619c8370a1cf17e406e829ea1af0b6c86b432b86560c644f750d78da23fca867c9e7210f0afc06a85f7053d306e60d820503fe35ea60dcc1b03f22fb283dd07b181e07e45ef507b840a07fc6b75017986207dc6d0500f9bea3ad40fb8c5e9d8b081c6fa81f51d69316e7628c5b040a07e460c4c5b9d5607dc62d4f4581ce119260fcd7f183e3d140fa8eb8a01717d430e500181aa035c4f24fef8072016a02ac01500a93ebe0b3831f0d7a0b0c1b14f1586ae0b543254ed786aa04040ae4a939dae10242068a929daf2474203890a9d7b1a8c32e86611f5e130a753d0870e7200aa737c5950156100a734c1eb15d936366b88c1103d638aa616c0dd21ad2d26037852b8a7e0762294c529095a14aa0c9c0a7032608ca59ac035012d297620d8460815b03dc1a6816114ba04540568815902a1bba52ec709102b1bfc074447f88fe041c138480d89c217c2403c59521cd11fe099847f04e5200e2a381da8e7b057c08b470781e216b6381874e81fb1c1c80780fd14fd11fe2eb848487a700dc02b40fd81fa0404843835505df3f2402b4223812a0ccc81140fd8cca03f4480840d14ba25a411182e505c20f4c0b2840d0c9e1aec04a82ef1466026c124858101661bc437b87370fca402c2d681c120010bbe0b2834d10fe))) (q (q (ReplayFast.packedGroup 6 0x462481f835d03fa079c8b98daf1b26357426e806f0d1636cc0ec82291a8e069c76d916f1b5a14748c14dad83fa079c6ae84af22e601bc0ec82291a8e069c26e8db30d5a1a9c34589d50cda36b28b7c6a706de273c28e917e9db707f48c6435d8d4e0cac8c4903f06de1ab48cb89f91db60d746cf84dd0d1645bc6d14edb8d4e0dbc4fc86ad1b5e13743458a0f233e271428e8edb1419467e6c986a706de0b044fc51978d4e40fc1b786ad0b4e46348cd84dd0d16465c4fe835d1b3146660c482aea32f13742d39198a2fb0b2c49c503f8d4e465c26e8daf03fa467c8be89f9207e264419485ef141d45f626e917d1b5d467e8cf9196a343096c451519f89ba466a8cbc6ad0d4e1a2c8cb81fd00ba467c507866f037a37da8cfc05d037a466a8cec5f70c41466e2d38ddca33319bc6f05197a29236ba8cad03f1669464e0259028a323094412689cea31f095c466518d8b4e36a28c5d18b118e096445a518b84b609744e140b5816a03428c4c32b1b62462c8c48da1051237e28c5c4dd1be94626195805d037a37d28c3c5f70b5618848c2c7f90fbd46068c09183858a0b0c4bd518194fe0b2c4b3517f9502177c53f517d863e45ac507517b858624fa8bbc24513b93b6e2ef82c51db545d62d48dde93e745d418f830f13e545d64f6831713f945c64fd82c31281271e4e389c4865745c48bb832b03fa0ecc1c48da486570e242d4832b22e945e6025839ea2ef0e241d98dbc865745ac1955175876636928b9d17303fa07ec5f7517397c207fc6d849c78a12271a8b8cda922e207f46ef51718d5a1a9c3478ddf0b4636a4195c6a7141e0cac18f832913f23eb44c8432b941e27bc1958311207e27e28b7c66f141d45b611481d6a2d71ab4353868e865726441958a0ea0271034809516988f243da389c3790e2544f6236913ca1a3443486841cda036073275ec6ad1d790b8e05382e2902712fc4094b61899e2d82578c46915e144860d79120a01f306c80750bb82ca42ea82cc6c320b1452e278914a832f00bc0cb516780620e1a828c40720a1456e0f9915aa2b306ec8ac51318daa3fca87ec0e322613d163058f4486330c6487e50fb8cb243ea84ec16321391efe0ba87be8c970d4c3254b49841a2d228b2c4792201458e27584ed1c2538f60fa81e11c7945861d683b31b69457e1db83ad1b8d45761a481010615456e0318533038943c630590f0a2b3137431a9036a2af13c427986b4a1eb05ac87a51558bee0a72035c06f00d608c28a9c16d093105660ac814b02a23f248a8c03900ad0e76028839ca29f05440a5812aa29b15041ea514b8a72136c2615149837a01728a3c4f9073d44de027815ca263063c15743f9813e160c1fc512f998e0a0463c512b87520ecc6e15127a24e0ea41d28f8ca24f3ddc1d98f66a23f13b40c251199a460a146624cc399860a14686511799920a1469f5115a15609da870c16701d93d167a280e70856118a853c16302d2059c443508f8f6a1e7283ec2650525404e04e87670dee02ca7fdc58d09853fbe1e68487a1ba12740a4814d090e1ab42004ba7813a102c2bf83f6974701bc0ed4b9d8d4e1ab43444b978092015a5c7c5cf0be12e2617982ac96fb402c5bdc7a30fe92cfe01c8b3e96ef01bc0ec4b6980923fba5b1c2c320fd2d8633685e096bf08741304b5d8ada0d225acc0c101a12d5601784cd03ee06bc0be4b5394b6092450f4b51899a05f25a7c53f03b52d1e87083f48e231bec3d18452801f11f41bc80870f0a1b8c3708711001e10625a0c037167f06dc8184b3d8a7e15ea05dc47d01752cde2e78b2f818209da565c5cf15952cb61698808965314c423e83c2832b07cc0ca4b2180f615241ea4b1b8b9e09da58bc01d012d2c4e3ed85e0961f423c33a4b0985e60d02582c2f3067d28de0198a368fc30ac41704221813e08823b2c76506cd0d8636183608ecb1f843b24b01843a061257ec3831ff52bde025839c95e3035c36082d120fa0d9a33cc6bd0c9a19e2577c04303092bb63aa82ec95cb0194298911495bf0bcc0ed4ad7a14e05f2567d11f0aa92b36032808495970bcc13b43c780ca0f1a564c47b08250f1e29883c6838f14cc0f981c680231c8c0084ac78c163d12130c18504c21d043924ac5834205f2560c03309b20e1a552c6c109770d8c16fcab30c3901f65678ac10d5e12ec03e8aa48233058c08c407d85be01f456245c78ff21d5a16fc209162d01f6564807d050a2b9203ec4d900660d541a98ac9070e1dd438f807d03be07b41a0868715c102ee05d85c680fb1364019807d06ae0d4c0be827d033e069456582df0c6e2b7a2e3c5c708312b0656686af09760a045644ab38ed22002357c4bb15661abc5788aef15ea0a0c5879127160a2bdc1ab835305c218dc1da8b08957b1f6c3ea4aa98d820d9a357c4bb15520d541a986af067e049c56046af95662bc45548ac1041e0d541ab8353024e0d0c3578b1b05c11abe35786a90d112ace5778aa9158201f414c835506ae0d641a9827b04fe2bd4587812706860cfc1048aeb15da087450982c50bd6286a25dc4bb06aa0d5c8798ac095571c840c244bb84c612ec26c84d7162512ee25d8ab315562a9255bc5330aad2aae1aa835704e62b1c25e8aab158a00cc03e81a103c228de51b817c956b00941384ab386aa0d5c8794aab86aa0d6489a4a379642) (ReplayFast.packedGroup 6 0x86c0cf857d0092062411491472362401c017817d01b6036438b40db9caa391c1d48e4a81b31cbc017817d0e3a1bac1a7849502e21efc03181c31586463c0e280f702c202742548b4701b2036c36c500798be401c6234e11870e38424fac9f504ba23225d3c25d13ea2e9c4fb4ed7a32a3b5a8e1c373237724fc15982d505b6279c506846f237640328cac6a723863f448ca4ba7871e2e9a002c5330aae1f443ec872f0e3e00140be4ed7a3b6199c76b805ca3bb0acc2ef8622a3b701748ed89f9119a09144ee8ed79dae47728edc05d0d16476c8ee4aef89de2bba8eec03509621ab435891c300ae3f4400f8045031643f459a9085020209d418351db8d163b5e0db803500ae3f440228047166a42140b68ed6a3af103420388c8a363278c12e88c28f8b031c3e2473f8e7e1c640be51a182c60c8c268518f805e44cc374c6e902f9462e31f91b0a2f718fc294413788de03ce31187ff0e0603be079813701dd45b60fc81f7201e16a462b5007875231327dbc5f501ae142481d4c2383f2302c0fb8fb705e631841428c229f6f12c425781f9181607dc0ed8c61004a0a1413b8c229b4307d40fc81f7187d0a7e3ff87f50e161d2414f813723112e262398ffc9143177c67a424f9142093c8d048a1914209544c0424390ba090c4e288cd04822772197c6112316463a195c39f014e08b2148c6a70d620cac148832f00ba3edc7f9814b23862fbc6d08b89037e0abc28e9006971312bc25686b1009208a48b68b890339401e8e7825523953ede14891d7065e01745f786670b2a08a40df919322f63edc1d291aa9f6f14147db9006a3b347648c191cca3b3094c12a91d5057223928ebd1c3065547561298255120135560d981a71aa9474e36091c8a3a3291411d891ca39f473c16582b9111d473e47582b71139473653f82b9149d368683d8da0a397472c16582b912b1472e52b82b712f5199e333825304aa08f446b517f85962522197d149065d2fbe8bf8bee9f6f07fc7db51c982ce41fa8e3c21d18c94716021911e9bd737648af8dea9383291c11d891e80db01b44e0432f80ba0cac1978290a32f24741288a7e865f06dc25784ad238a0cbc8e1900f075a0ecc8bd804b00ae00e46ded1971b79470e7e880351382470a8e2cdf50cce16548e2900f23560eb48bc917aa38b0be48e1cfd10d66470601a876b05dd46fe0238464a32f07fc5f1517b97ca07fc6e6485d90ba095411e824f116d184630887fb04a6095445c432fa2f6465c8d5806f065e2cd28d5cddf03fe2fa27e2c5f71f8a42ea5f7cd6903ca2fba8cbcddf22f607fc5d18be8a323028c8d5517f83fe079c5ed510f8d82059c887517b9bbe079c6b1516f82ce45161b18ab30c414016128840914d5368e06b80d514a92bce2ef900a85f3054c17c822c81fb03f455149c3a276187242ec85d117a08dc46f485d847609344e54859913608ec4a747c585ea09da333d14511fe08e446f4611a3221fec45e45558c9e43ba283c5550a0d170613291548aab16a42d38d3c8a0f34842d18d1e85230cac4e1916f237a017418686b1200a283414881bb127e1b040b382d108de0d8c3b186ff232d0a46186805d200a28340df8049127e05fc360834b10b2217418684c5095a15f4358816705a211bc1b18da115e6367c3b1875f0a0e1bfc3a3874d0e6e03c4867814313ba0674112917f0a660a446d186110f8a199c2e08fe30aa9401635386b10a3a190c8bd90048523098c18685dd05214016802893ea37b0dcc4fc516f93860cac159805d22de0b5416d893f13ce283423791bb81aa03bc2fb86fb0e061d243ff829d04ca27bc1988a0f23731ae42ef861ca2df0c344fc916f141a24fc36082b302ce11bc8dac3630ec61bfc079516f837a0acc35686a70d620b644f3893f200a03540b3864108ce03c437f8763222645ba8d9c0af17d546c631c84e6a31f27148c789f8a35b012402382b0962f004c58b50058bba17a45078faf0ec61d1c14a49c3865640141b98df509621ac44e1851d037646e48d991ad21960abc15582f301be09da4e1d1b1138646e28d6d1ad13d20ad44fd49c3858e0b0c4e151b3a3760b2c8da519f8d16468c0c482b70586278a8bac7910ffd270608f809684872704121825b1181364e01d8d92a00b40146fa81bd0a5218fc7fe47318e6206124e0c8b504922702802cdf5037a137c8cf85290b2a18fc8ba85a7232640146ec919b874e370a8bad007236637b26fad175233637d28bac5a322e946ee49c8247126946e66d085a71b3140ee1c7903b08a646de3d1877aa36b46d44fd510fa10e443c1b151b5848e277a8c3c9fb13c61afc8c351b38762377a17cc2f900ee42128d8c92b04b224e28d7c2cb234546b615c82c513c546ae037822ca353035c06a847713c9469e2fc91a5871e114a8d1c93904ba222a8cfd19f048e09644e0519f9386090c4ed519781e2034c06a82af13cd433e0bf8189219d46360769189827a0452287c50f138945fe1568fd501a6281423680f0a2df1a245074dad859624fa19ecdad0b2a0cf281fc9fb1db709744674db39e0e18547c74dad919e27c612489de867b0d6c18688cf128227a45018dad01aa125419e8331132602b44f84dad81fa28426c9c1270f3d351e01280968d171a2c1248247118d1a2e4ed825d11810d7612e88d0865712bc35686a70656)) (q (ReplayFast.packedGroup 6 0x1d0409c80d909b6138435386b100ce09440b383930c860b6432082b308ce11dc6d180f10df61e8c1dd8595121223a48d389108777199c3a043938e8204e41c9846f232d0e4e03381670e82094409c80d909c212b43588667232e16548c1917912121f7c488839323a6034c239846287270c845fc891e816f0b4415d8a56810307d40fd8bea80cf04e406c84db09c21a9c358806708ce11bc3208a7e80cf04e43a080d909b6138425686a70d62199c47f859522f229ac03391970c860b6432084770566293c6d1871114e5019e333859514d623fc0b290050436067c2be8ba70fbe29cc626801191fe027424a816510f621dc52783bb069e035485d86fb0e021d243c586dd0dea45541fa83f7016e019c058839315de02040084ba785660afc0df8189149d27766188ddc8e8304e44fc80d909b6138425688cd048a27742ca9179127e1a9c358874108ce11bc3208a0c8e83165450086a70d621d0432182d90c8211dc15989e723522814388d0bb071e17e438847418b2a28044fc8169141a0b443a081bf05c21f7c6268a048fbf035c5618fe901e104e619780d909b6138435386b10f4e16545d3825304ba27d43ef903f0c860b643208477056646c423388cb0272468a3efcba70f4e0364361854d0afa165412991d70a1216ac3ef86ff2346312c661c46f01dd2e9e3d3859501b2136c27086a70d622e9c32182d90c8211dc15984671986095447c889311ca04e447d4cc3a34627d48d8813913ed2e9e25687a70b2a45e406c8573174e468c62fc25511252e9e2ca84db0a9a15f45d3825523aa23e448186bf0a1211bc20385ab0fbe1fe48ee81bf02fe06241c888e4974f15342be91d7118e40fc35f850908de16ac3f28791174e312c8c38c4d88e643c2625c4db0566467c0df47a78cce1a2a09cc0d5071e17e422987a70f561e3c3829051027203c2622d1271ead30c68958db6958711bc06b8ac2984703548aa4bf98d5a1a9c186868c97ef03543bd43bb91fe293c4b380d5210e05941dd4ac3871e2aae2fa84528f1b445c63e477d998631c23bdc15f209a03b23a0c18913ce433c237874f0e0642ea383c14307ed0e46284846f07211696333868b0b2f2334297d17713f113ae0b3831d236912a6063815c872b0b0c15a89368523087471a415989de0e52031c063094a071206cc29100ba3b5c25786a702b2165406c81f9181607dc33381d703b23eb400a802501a22f5a06cc0d9119a16544ee8245238627e21ddc46f0e0d0d2e2d6908682b30a4476b815903f207dc256834b09be311c62b9179074a31321a5c4ad201e45e462683ad18ad056625784ad0b2e086c148805d1dae03640cf84c50afa1ac44668a01092a027420481590a0a137426f851d141a2e7450786b9037a06ec8bc837313f20d2c0b483bb0952065c38d87d30aae14c429783f50f1e1a842fb85f513ce2814273c0e7055d12a604e8bf501621bc43c583f507ee14c45778fd90aad0eee0cf857d095200bc0be87170e3a1c843b98e1115de0eec1fb878b0ef512a66d68c3082b30a4402e8ed7095203644668a010812027425784ad0b2e086c0cf84c522f2139c0df82b30e82065c38b87190e5e1c8436f85a5098a233420491630a2215f4358893f08de13ac1d4838f238a38345028e1902b210a423244eb8812027470984eb07ed1d060df82b32376312462a89f9075e05a405886f3127e1b6637f80ee89cf12b48bc84af0b2e086c0cf84c5045206240db89e70db2065c38b871b0e321cbc39087410dbe456c2d2825f1c6a139c72446d98d4e1ac46248c5518520ea462184e50c86316430a8a0c895303644668a01081212bc25685970436067c25444eb83061e3437f90ba89cf0af42758510895313142568f8b18ae2d548bc87170e323d9439086df09d60ea48e285111eaa38742728b3f1b65036625484dd01b2308c6d044a9a2da036606c84a9037a0dca254c19f098a12a4273802f032e1c5c38e872f0e421bac2d185a71fa212bc2d2859503b2393c031915b049202122d2c4af095a165c8bc821b1ec6456c727822915de386a273c5a30b4e3152254cfd1033e12bc26284a918be00bc0be871d0dd63e2c8eb80af0b2a44cc0ec8e5489530364284900d06e605bc15982d505b60cf21c8c6bf0b79036606c86670b2a094c12a88f903ee07e42569179189a0e3c47d8391201e13740de8c61051630c21c8c509075e475423b8c5a81b3036426f83e881b30e2406c418580722e5a06cc0d90b4612b4345859522f227d410d819f098a12a438b871d0e421dcc1c886d9005e06fc15984e70bba168c2d2868b0436067c3be81851c1e0e9c710918b234603cc81f477d8b460dd47a546d997ee06146254391898a067c2d184a90e2e06dc1c844a982fa065c0198c448723168c254868b04361cbc8ad839089531a2c114919f1c6d0e462d1919f185d0366256868b0b2a45e48eb819f098a15f406c850509ba137c0de851d037640fc35f85ab0fbe1df41dd83910e421c5c0be91af005e30c21c8c68b0b2a27d410d8391005e05f438e8773030a38421ddcef71ef2185c1dd439197f2061462640d9871203620e1caab0e2d036e00f805681b312b4345859522f2475c4fa821b033e13142738c57005e05f438b80d90e42036c7ba8e25030b0e4c1c8818481b714242f6903e81b31a2c2ca91d713ea) (ReplayFast.packedGroup 6 0x40147c5801114e6062407389f505620e7c1358861803a029c842485780ce162c37e905f0b26165412186b1232e0fe422e901b10ae09440b38909123e0c843b187a51586107448848578d62090c2c5905f0dfa465c033845d07f2406c16585930b2a29ac47f841d1f1629ca37ec24304aa094c82f858b0b26165403386b123aa0fe422e88f90d7e406c165841d08de142441488fa827f368c09f86fd02ca23cc48f89110c9e1ae487746fd81da41fc37e86b90e8a41f4532413f91d2296452a81650d7244f2041c083027d21160fc81f717ad210e64081f91a811086210810a9077057c89d40f38bbe03ca41cc1e71ab9209e83d9016901f1ab4353868c8f4f07e40f08c9e8c470354407445d88ba20e4128887888bb094c12a883087f30fe443e825110750fe612982551065093e127898284870fe4121805d1196147c35386b10c461172232c6b121fa3f5407391471dae1192297c2b713c5117612185870b0a019c413845c867b13c429242438f4e0fe419e8243119a232c297459782c60c741b14451981631121fcc33d07f2250445a87a7127e162449d8067108a210c81a8587067a15f4358841d127a11a449a809f111624ac2048f15072624da1fcc33d0b2e393c19e89df0f4e28342c48a0300ce218c43090350b0e1ab43588373083a281c42b838f08d6035c159815f07f21bec07643f9813e12541a8878b0f461b741fc845101ea03e41de84111415215e84889928b2f165c42ac6a72089214e3f7901e8b2f417c7108597067a413403386a710a62154360849708ce13aa42ac85510ae230681d903490a70cf403388c110a611bc0af91130ec21fbc3b187f90bbe0c8c35c86990c3e153486ac5050b6d214e35c815f0b0e1624358885510ae40d42ef913d083a27da428c0d708de38da413c5870b0a0cf4033882710a6091442848538b0e161419e8067104e40d41228852a09b413445150cf82961272846c1b70561230646088d08b2f1e9c19e85968e1b045c386901ea0ff03542fb89c293130c741878988a0a30c8c32780f7212e19d408a84d3231d40ee2f38da18d5a1a9c6d04ff58d5a1ac4135903b05612b1e356841b158e120427c83cd1fe90b7e1688faf0bbe0b7a45ac8b51115393e72789faa09b262c1228984a07f0c540564da18ada1a22495cda1125540ee0a8830aa00f179c344500184ca03b42d691549ff714243104fe9807603427ecc5390af53f0e0bb817b05553dd62a18b769edf13c42904b7b8ff2217e284861e8f4f0cf42cc905f0f4d216e2c88ffa867b162c19e806700ba24fc2c588cd10b6217c80d85951402164c35386b116f6283423c85e51ede440c3208a0505b2141406b89e70bf21024235903a96f7162c46685951402216c42f901b16f63dd45028f8b88da05943ef4f758b2a164c358841d88e610727b7c6b11ee93d864c88323141d03ae37f80ea9e9b10241c94b7b85660b448de49f581ce3e2c563433d867a11e402e88cb0b1e164c2ca80670d6227d47a685e522060acc16c8f75234646c4800839b1ec217e4235838f234a371c7b787ab050a1d4461649e18652262a465c16f21ad0fd67e190e0867b0cf48d1833d07ea40fa19ec33d1193119c7fe43f588de0cf619e91a3067a40fc35f850900ce164c2c78f4d0b2a27d42c5852100ba1ac4710882907ea232446543f588e60fd41708f0e905320a456148c984ba05944f043f588e63f6219ec58b0b2a475c02e857d0f5e0dcc0b7900d05660cf428486bf07ea24ec4458937013a0e4c5c4893c87eb0dcc1598ffd08e60fd446488cb11862b0c5bd919c87eb40040b280f110121c0c1fa89e49ecb059c7b24fd98312039c7e68f8b8bb20ac27bac47508393d9618e907e9ec327dc7a8c25d11953d36413825d08bb215442b84c2883b1074072c46108ba03941cf4f0587060dfc22e4ed782f60e0c2ec84c29417122450547af85aa436c0c487ae9cab0af48ce48298bea1e8c3fa86208a1f1424287462388f21794320461f8c461a5430f48279052209c2614e4f919e09144ef4e4b80e60762724cf831ea20ea47b0439381ba0e4a33bc64d01f219dc386811686430c8416884d09c8f1fe43f786998bbe1a621c9c38f0bf20e4a14ec74d053938de19191d29c4b3c1477683a91dbd3886162917c9817449c7ad83ad1e99019e033805d05d7146c1754bef98162fba709c0d701d538462f78b9c9c1f223411c889293c31f7c4fb48c193c209144fe48b5926a091449c464b85e6075a30ec2b305aa18742fb888e827f192c192813f02861dea325c16501064352175c5690b6d09363a4875305360874175424b85b6192a11bc24d116a2304125823711ad2306463823f118122d612688b5116e08e445c424d9c1e093412b824113b5383e8a08251047627226d9c0e70561368644582411269260e6d089829b5b035c0564d6b831206fa5f8cd6b03ca2fc26d0c991049a22ba6adc0f70ef5313688c8c748b8323a447980d50b812ff62ef86b90dfa1c0c3f787ff0d3319d434c861c97bf31345ef81e117f931360fb81e51ab5312e0f28be297ef16ac8c28622974f012c1ff487b847a09544704877874a36ea033d05f00cd1d0611e825511a51c4638183f58ffe46721ddc0f717ed019e033832e8273052424240678e82019c09c80d981b2259a1c9d08d07ed0366128889a80cf)))) (q (q (ReplayFast.packedGroup 6 0xb0c162889c853f28f452740b78d4e02dc148c467092d02de05b85890b62004435686a70522125c24e86890292023421a83df229a10ac2ae4291907613c40de895b016e146c41783930a0a004484888790b1201fc333894912d625844938c4512aa1ae420485f7233a3b5414f8209052120ee27880b70a3620bc1c980b710f2424428d84f10a0a219440443938b1215f4358884b10da469c1c9482f92b60044353883b105e2394449890310fa4114455482f802202dc41d851b09e2141443c909110fe429c41788509077256c480889d11d6248406a86bd1eca025445840b792b614140088b331c1e28545ce918f205a02dc46988ff11ca235c2fb80d5012a20ea469ce5511a5266e4d888b58492266a440ca81049228d2404c4f10a0a09140b48847124a25144a983230bee0af458c466782ca162435888810d7220247e28667234e292a440c16514a628d44408a6e90cb11bc12282d10b121ac472a88b510ca469a428c8931e9a449c447482fa10611bc2c486b11caa20bc47688a7206a214420e88e69cab059c36080d52276395243cc023231902de05b871188de465443c82490e214656237825d048a1b047e28a18816f0b4415f8a3d016d05660218158a31b00d402b446589e2146c2c2858908c9449647288d391a623a27a6cf4d224a420e16882bf11c93d36480889d057623aa51ec2491425220685d809b0812420a43fc31f063a22ca437c24502d241ec492832312a521b6440824510dd0e4e876886d048a0e4c2048a6c90db43b450d8a391e9a28f2425c87f048a21b2424c84b048a21228c5c35b05660c34196833b06d2462a6d1c6c10d7e23fa4cec2451431234e12388d2903324a44ac897d12be1dee2fb91b901ee193c13288190fe904fe6d1877b027e03dc2ef8a648aab267c50c887d148d0fe64cb8999134615544ce43bb8776177c43e83f8877728741dd8a28a31725ec07e82491342286c1dd8a26a2c7097412486bf01e628d2388ca810e22293a85fd19522c6226c44b889f11221afc85f5163a1c21afc8b187ff0e161c0c8c588b3115a22a485fc493217d462e0af918c90f3462c518486790f2092443351af91c6091c48f494d883a258a423c5890d622124423903508d210744a651a98b121ac4436886f147a469e20e9034a33f11a48cbc41d112d1c4685d86b90e2146566ad897aa31f40b42378b32a317097435f8fc5142545060b19140a30f235c46f88a50d86282e7b2813d1415461641d88ff115e1b047b2483b848e1afc455883b0c41460e46b88df114a236c3618c0aa2fb16c450a4d5b91d622c447a80d5062a356a8bbca7322df45bc46d4a73a2ee09241228a72a2ef28b412e8a3aa2df23ec1238910a25725a41228950a05b44ac8168a7f048a2912816cf9d205944ae895891ca28b2564124894492f725ec4a8824911392cce8a28b331126091c446516d91fe165c45751638c4246742fa88e6a28b259c44d8245129d450618e8b18a2573e7448051278bee2c6221fc817166e10fa88ccff3222f052c15750e1a1c22472803c6ad0d4e401a870c8af123e21f447450db8a3615ac2db44a98c9e09343fa40c5818a12a285fc5f50bbe44443fa8618a11b4234156508580ee38f283dc6c106c52fde28486bf17ed0a6e06a829a874713e41d150659e66168c798504d8b9e09d276bc9831dad278e4f18a5b062a26c281dc28519952c663609144816f02dc58c50178d8245ba20fc41f08c14016277800e8fc306e43f04ed795020ca44d84e3d8a860772707c4dd1edd368626f8f6e98bf00548324c45924e0ca44b54813a1fa204a4d5c30f063a0c7c4d54c0b81ae3d925fcc1790429285626d8f6e9417058c18e8597217e04524f1c31d061e26a24c1c941048e260a1c9ca7514da0e4c5284983863a0c7c4d14941863a0c7c4df493d8d661ab4353887492770c2c1a14937809e0e7a383c5f5071e1c1c22949358a860762460c07702b921d627d819c90d305fc112482d8052009c8359034905738f46d481e31ac5199e7e1887486431b64384408385a22142008c0110106090c82f82399c1e08ec128894881070044041905f0486019c333892b0b12161c1908351047608e447c88331062027c81a90911156057c47c84950d4e1ac420e849d11f6052456180d71fe21eac38780f911f90c8612186671256019c434882d11ae20ac471903502ce0c843b187a50cce162446c85870d62107456188da90d3090c33385870b1224ac03386a70d6209440b28a2b10ce21a481a841d092e28b423382cb0fbd020e00882432102199c49588c1126a09442c48a2b0d4e0b2c848899b092e119c04149359182090c00890811256199c46b82d102ce1b0418d83630ec61fe42b68da10b6e177423785050c3d230612180112102199c033823b047220c441988c0925724ac4708251146524ae11d8239120122d64698a151f16285a43ec15f0d72218e2ef907e81071024041485785aa0172386c64d091603e438647fb82960ab237ecc6503ce31fa22ec46f13850fe689e8a168023090c2c5905f00220364008905f0486094c62f401190ae1bf482f858b0b26165412180670d62465c1fc845d20360b2c008825102ce1b044849109083a2fe4488836315861ea43b340118b16090c23786b1065e019c22e83f920360b2c3fd85930b2a086c2be8a6b11fe) (q (ReplayFast.packedGroup 6 0xe4c1dd89010d7a1a9c2e0821f1225170606b82911ec912a64858a39048a29b21ddc8d312410a7632786b90bee09943e58755063109368ba90768283010c0c340ad90aa02b207ec16d204502b607e80ad05aa0dca056c29d002203f40a08b330b8e266c2e0902d05960eec34b84a921f6296c12680ad01ae45da254d0fb13c50eee5998867205a0b2c435801107760934186833522ee12a452d45c78b822ccc816829d05961b04122899f07f2093453945c1a05a0a7407e814104ba1afc124899b1666219c81682cb10d600441dd830d066a093450f91770953124c6d6414196660a740b2902d01fa0b2c25487111dae1ae42ef85c113361c3489e8a79028229ca2e0c6b905960594122899f07f21c345398141148112a6599902d0596059412e86bf049222044cd85df065244f43868a73028228ba22ec40d1f6d0a7614e88af205a2ccc6d1839311fe0fe4126916e87f311b4605429d96660e4c816824d0a1220ba126c6a7043f11cc24b414188e6432207ec0110afa087c186845d065a0cec25480fd028245141a785f705720934494895f12fa099432786b90b8d093615c8249119209320a0c16502820a748e58a590d72177c89e8b8914a90a760b286bf0492287416585df227a2e2450b41418afa0d3c15f85f7053a0fe44df89a90d7209943278c230e961d343aa87c702820bb21fcc2bf02ca03dc53286b90bbe44f45c48a6281ef035415f80f6853b0afc2be86bf04920a745c483f8853b092415f829d119221f214ec0d5057e28a407bc26501ee40fc611869b15da1d2a07ec97b01fa21e452b40fd86b60a74124816f01f90a7606a82b7144e26845248265063240fc3ab869f053912a62be91cf0b8212a444d888f110e224444f86bf069e17dc132864f0b8f0c643ab87550e9a1f2c0a29154895315f42e091cf095223a445388ed0d7e057c2ef913d1712239a254c57d0b8211bc06a85c10bee473c2e388a5116622a48dc82650951171e43e815f01aa400447b45c1a39e247447588f51242193c35d90ef1712244a22ec21f061a00448168b33053e11742e0833508de059406a82bf0b8e03b437d8749184609945a945c188ba2ccc816829f043e0c3423785c10b8e220222ecb33053e40b410f830d0022117419a846f027e035415f85c7200223ba22ec29f1b46282c23785f7057e0b7c43e88aa843f004410f86ad0d4e21b210fd00d205a2ccc14f82e1043e1174388846f0b831ae42fb82bf05be21f44cd445d82ca03542fb82bf201a1ab4353825d0d7e266c2e088810d1a177422e45c1857e11bc43e421fa01a0a7c06a902d057e0d3c3568da3027e188c8b688ff115e237c3b1875f063a1d348878b571846170410f86dd04c603d41834623a01a40b414f846f201a04fc15f8da30d5a1a9c311876310a222ac43e907f14161dee2ee868c8b8f035415f91d2853f0a7c8924575991a087464e4555862a0c5c4da432192a609144b5411586521c3205bce11200e40d2058c0b1016e41bc00840b18022025482f86a70022311403f86ad166602c408a80110d4e3114058807f0d5a0e4c87d8579092e1a3c5ce8467061a17742aa40b196661a9c0088c45016201fc72a840d05221c442ef86b91dae0b2c0b28575133621f489e870d158e0a7a058c011012a00440588d5b00221a9c62280b100fe1ab459985c7022b43ec2bc868f061a11bc16581650aea266c190811514b50c860b28249143e045607b832102291c26170893c8aeb0b2c360899c8777059435686a70d1e1a342ee85e7227a15d41dd8a728b8f2ccc00886a7188a02c403f86ad072643ec2bc868f173a0c342ee846f0aab2ccc09f8da3230e292c47f88ab11de03dc08a8b7b0e110eee27c8f44827f059c0af88aa8163004462285c7016204fc1b9900d05660b54186832d1ffa119c1268249103109364928953128e1dec4a2413f8162004462285c700fe18741b9900d1ffa0b54186832d08ce0eec2aa813f137e26a44d282650c9e17dc06a824d10c71fd48dc413f86e60b54008900d065a0eec233857d061a11cc09f43bb88ce403418681650d7e09241dd89a310c6265a1ddc6bf08ce11cc1dd461d85660dca058c011188a171c03f8b3308de0b2c0b280b10c3a3b5c38886b90bbe26744cd913d0e1a2b1e5398ac714f11876165861c8e2322041228a468c3b14248b140b1853e03540b287112176142438086f50162026c518899f1c6e291a2e3c011188a01fc72a8373201a0b541968ffd08ce3fa444d8887111e227c44886bf0bbe099418c85c70c393fa6008900d065a15f4806830d06e60acc87085091ffa11cc85f4e558022311403f8b33072611bc50585df1666368c8c38a4b1156057c194870d227a23f48b78473219221f48924a4ba14e292a6adc33b20193116816897b00fe31141b9900d05aa23248c54c4586e6403415982d5065a23246ad4b19859625aa505d1af120515d629c8575098524f60df80491279267612e82451416267a14fc29f04ba2672525c24722da22bc3b38f65063a1c2c8c4486d8af21a3a41ec86d107928f60df8a15806a2e5a4d9c9b3048a2682469ca49048a2a0a05bc1bd06e602da43cc249143521960608fe890a3165c41dc247114920be8bb846d0bea035c8c29182816f06f435880b721fa4632333c6b10d4e433c15643938726240416588928727) (ReplayFast.packedGroup 6 0x2ca43cc0cd019e40f2439c4db0a4121c62fe85fb0985105e20686c3082e3afc882486f86ce050c3b186ff01e121b61c6845290a305a4428486b82d20274361857f08163ffa434c5f508da1882433c5ff08ea1902428d0550165213e12e829490971624424c6d30b7520d606b846d155503c60b280f08ccf1a742d746238bfe118a0d8c835139622f412289ce8357188c33381b10356350a423c53d07a9210627e86b4907f455c290483d8dae43d241ac83504ba091c45b48359392092445c4833a21a00ac81e8049046520c60d081ad1c1520be0b48364904b05a4361901306c90a7635f829c8e231c4468f4821923a0944506481993f6475453f4815897224da404c4ad096e15ea02cc059008a012c20146239cd6188c6b747e18736013e1d0804f08011f2e29d857a8f8f0254098476f9f4239d23acc6ad0d4616e23abc5150a363fda3a6c51f0d9a16ea3a3c4f50a491cee0898ca68e2333e41d48d008e1b35ec6bb83ad1ae90c8671283211dca0e9477a44bf97de12fa09fc165027d1c2615f8c228b07160c83b419789a6065a273c60b09cd1b7624a8b468db330bc61383a918491a6602591be8ccf37fc0d18d7a877716c41dd4623834a37f225fcfa7097e3ea40f58c1c80b7012c02d45c78b8e3d1c1d78f528b8f0ed41d38f628b833ce41d98f1e8b0f012c8a3456f874e0ed41d88f628ad740841f044f1874a0ecc794435fa0960d7a275c48d0f6a1dba25fcfa703da3ea2254c16715e1119626a8df6883b13347cd43bb89e2136c2924383a35607e462b81f723550d466bb8205182d07c60f8835085270e0c1498e87074a3a4a1c1ce831d1a0ea475041f183e238c40f48d7c86a338ac73e81ed1ae10c8671283b3075a3b72176cc3d040a36ba175c2bd05a2256214ec5090b5d0a56361836685270eb41d98e808523413c82b424d839204041998308844b13845c74217815a260c194899a827b1acc2a181dd210a01cc0ae40b7a2aa04f417640ad8e2209744404029815a424401440b18bbe0eec7d74029816202b401480110ade161410b8c5f17f202dc0118056842f004405680290ade0cd41494029a0be0a4401480ad0b12161c2c280b1002244ac424824d06860a541c184c3044a15c410b422586420a74327834d05d6027424a86b906a215f435881c11c7a425c00e87590ea61d548a3873b0ebe1f2c2fa85f7083a25244b18955044a05fc4fa441d858a21ba1c1c56b0431093605680110ae2171c014829122560c8435c8849015a162417585870b0a02c4008857d17f2130c2db8505070609ac20e82450812177c2328963071e093430c44658d62119407387e0883b0c842c38949108e0b1443785df07772acc30f4383a2560c8435c858905d6161c2be86b112b620241c184090bbe25341c78469049a402a1c1c3210b0e25244a2884710de17dc1becab323710d46493824512490bae4a5824512c10a764ae8245128d0a4601480ad0b1200442be8887111a227444f889506a212541488f15201a223c196829d11210a46014889f1126429c44e86b91042209405685890b0e161435883932226177c3b187f90b8e130c8cf900b232d03ce23790ba805302b40088571002200a4806832d016208547e88e3c805302b40088571005202b407989b30b12161c2c280b100221ac45fc8291109e26b41658f8b135e171c2e0429185a209144d18faf01eb11bc36c876281e71a9c45588b111660e4c43f8faf0d821d8c3b087f90fde03cc2a682910d3103ce7d787630ff2177c23790d50c3d00a607a82cb015a03d4237801100521ae4837850501e50a4e00880b10431098e168846f09d500a605680f50052098c44288830b0e16142c482eb09862c6453786b11f16107453b42638b12161c2c286b105a20914360887110e60fe451f82eb0b8100a607a815f015a16242c385850162067c358839309521ae42e38029106220cc26185df227a107447d40298d720eec1c9801104c60d0c01482930ae22fe2014c38300360df401484bf01a217c41fc844308e620d2149c15f0d7216242c385850d62130c1fc870d083a108448742638022077c1498263052b05e41084293803600a425f80d10be22282131c6b10b0a161c2c486b902be13443b087ef0ebe1d4c3b3870b0ec61d1c26182630bbe0fe414a841d20a223c2131c5870b0a130c0af84d10ec61d1c35c85890d5a1ac42ef83f905261c3420e82632182243a2e3c2eb015912a61dd839301ea057c05685890b0e1614358883f12062104471890d0d8241ec04f83f90ebe245439b84a90b83107426144a9815a02c4008857d0d62146c2b5870904320854073834303820bcc43482b0877721fc156c329120503d60568011107a170442580f50566256c156834321b640d41358666855b171c05640f5802202b42c484a90b821024876884b092a0eec41e815f0b8e0d0c86d9035055a1af407a42ad8b82212c41e80ad00221624254840921b640d42e3834321da12540af862301eb28cc36e826b055a09ac1a884950d5a15f4358881501d203d437d830b0e6e1e2c0e083f7044a0e341c7817f13ea29d2156c0110d62034c15687e120dd1b76519835102be294406a881501f2108453d46238b8202b40088589077612a4204832921b643b40af857d048a0d8c3b3879107ee161c1c791a88b8f02c484d80108b83))) (q (q (ReplayFast.packedGroup 6 0x14a2301c47312bd0f3610f849109261b4c48783cd043e1b4c25d860f0d4a016c30184730cbe23ac24383970a41197e239842f0cbd180e02d85dd0d3e124409d81450d2e180c23389c312f10f3623983cc906f016c2ee869f02761a5c2d085a712490f3610f86a51e0a0f3435384910c0610344738499079e053448e8837098512ee10f86cf09221b4c4b043fb87f60b4415e895687f7259415f8a4c879b087c36486cf00b60fec2ee85cf079a1b5c23384730d3e124409d869709262a745388a9b12ea257c25d43fb843e1b4c36783cd07f6258a4bac49109260c341918311137a3e7c53049638926124425884b912ea124c2488a9915361484237850917690fee10f805b0b9a1a9432f43cd80b6173410f86a70d460f341fe83fb0801087e10f849708ce417c02d85dd0d3e124409d81450d2e124c7f78a7112ea11e44898a9a92bf12442498a7105a225d24a6c4f5164924961b38ab30c3524762c8839708050e061c084e11299180e02d84e509ba121e2438b6f076e2dca243c3b307622ed202dc487092e121c02d8603120b1a942318a5c8c07121c24a84930c06125c3698a87081a2412301cfef00b51096353849681cb109430180e491d723ac5b783a5170523ae1d583b116c912263538589067a3dbc0de864487f7054c1fd84888f670afc475465f88c2118e0a5849881871b2424b405b890e030c24a84910926197c24b84990d4e1b3c369814b00b6148427a84631249016e243805b176a1ecc1d5838b21422e1a3d9c48700b62ed41d88b728cbf121c0a68498890f11e4239891d12be121c82f847308ce016c24a849315121ecc533465b8cb6197c261495f892a124c4af83cd08e6258c23c8a8892c7016c4af83cd092611cc24a905f14ce119c3d9c7b312d9258654f840d1231257e239891c927b13548b3491d80b61244249905f14e225d448e84791535247623387b385a21eca487ca99081a243a432cf6f0a4213d420147b38d3e04ec0a286971f8d016e02d891d078700e4850405b923a1ecc02d8865076616842648b71126e19b45b683c3127a2d9a48ec7b300b621941d983ad16ca2e1449b891c8f670edc3d98abb1766016c43283b316de1684264866d07860f645c947b380b621942d08495176612cc3d9879512c6103a432c95f10ca0ecc1d6890b16c921964af896107662ac45b384c510ca1e224b0c3b300b6257c4b08ab1075a2d9449e8b6d06ea1e84432c71f10ca2be249ec04b08ae3f7c57b84b9079a24f4213497b806e42824b0c95f076e25824b1c0af168925861d98b6e92bf016c1db895f07ba0f5c4b08abb172613143c286e106ea2eac2188adc92c3016c21b842912c21e741ba8ada92c32a9c3c184c515a9257e1db8bb7086e2b8a4aec6cf092d255629d853d0901253629e84c28797125424880690a6e0f2a49ec01700ad030e1c480c2878714c41e187870aa502d61e180b5096524762148b8090cb2d5459d47b1824e2192061c0c300b5131624a84910f610dd624884930b86104a061c4c5095a124424980c306ea0ecc1d883a5176a2e1c0258b2508ae24745d6437581862dcc1d68b650096015c01b8ad081870dd40618b65075624f45b7494b833e017249ec4db16ea2b445b88937085a2db249bc4910926170c259908f082512ce248893c81870dd4568837501862db426d8b7515f2012c259918d1561242e025918c896b01c401544b38b861244249890b0e2e1e6420940c389b60dd45ba8af9096a12cc262804b15a200dc061802b00c246345588205005e242c572871d0e362d9c37587d300f60214595840d156d242e01b8fd3032d1cd6037802a86eb13141d883a512161cd45c18b07232600cc1ba8bab070e012c25a84b30eda1ddc1e18b9315ba00dc06183d100550dd6248849306e91cd62488493126e2bfc019894b17020dd62e1873506e9252e2168ad2927b19b42464937895a2c940258457126e0f4c56d4937809613142488493123b170c20986e10ee20e1c01680569217136c26284ad0922124c5c58b0d176e2c940198457175e170c1c387358e6a104a1e1c495092214c41e147b180ca0f1202dc05b15cd02d63bb87b080b7242c5bc805b172a247437380b5177a0f7455f8065169a2c440fb80af005e021205ac90b16f2016c5ca8495092214c41e187850dc224743d8803f092610c45dd8bb1091e105408680b4923b1254248877707860f142988065177a0f7455f491385a2270a02dc913177a247402d492588062a1202dc90b16f210dc5dc8913177a0f6455f805b124924a6369849680b7242c5bc803f092a016c0cf8b11169a065c05787978e3a1e5c207492587562e3248ec5a71699244e48583d716f1242e01b83a521422e3247ac6cb06dd0f2629883c891e3136456248ef8bc617a442d48ed86ae180435a45638ac641d2475c46f1f890e7e0b28b2c80a7014c1cf48e7a15e126228cc5190a26130a469c6d30b1212740a6840291932fc40fb81e1181922f6637828519810e7e280839e8c0f1e341d7877c88c7181c231480385f6200a45cc58b1d7622a6454822e916f42ac13945d5845e08c4053819a8ba317542e886b4914f162c36a88a70b7522a605181da914f45241b9473fa05213d449b80531d75097e39f825e8b93172c2e486b4914306dc02e4885837240da441c6590615220612b81690812) (ReplayFast.packedGroup 6 0x41e2477c01b11dd158e00d856290b7006c42d4b478036452a5a2c01b22112d0e00d90d0839b006c0e64b3b80363a9a598c01b20352cb600d8ebc9657006c8624b1d803640d2405c01b10152c6600d90029623006c7fb4b0f80363ed2015c01b0055130e00d84c28c33142430c487b90f64742586cb0d03c23012586cd6303ca2fa257fcaff1afd2c1e3368558960707dc0fc8c4695ff07dc0fc8c60832b065455e8b60890b12143a14a4b82aa1ad2011c25d0045209612e882486231af418845af8b0216ba4b6c30d14950466191811891e31afc4b640e58972039232bc6570d11220601988f090d709744354813813a22021fcc6c107f113062608812905f1b3c417441f88ea107a56cc58b12e9119626c8464909f05a44274a7b80de29ea02dc05b15b12be602d8b4295e3016c5b54aed80b62e82573c05b173d2b9602d8b1c95c7016c5ad4add80b62cc256dc05b16052ae602d8ab895ab016c5d24ad380b62e42568c05b17312b1e02d8ba8958b016c5bf4abf80b62e6a55dc01b003240f207bc31501ed1c1e23487068cef122c33b482988d620a23efc46b0fbd0fe616883f8956f0b4480b487d858a4502409c60510251c4e15c887c85bf1af416f4555a2c230c20bac1750e250c3e187855481e70afc0794ab18576443a0f4cbfb03d22f72555c6c9213d1cf6245873c9107220c19f402382d2008a22ec46f08b920be23c849686230c444174aa7829a1a9c24e4839907236c254fcbe103ca357254dc1e103ee2ffa54cc6570d1900861c790b880330064010805695230b6c02e4a8f89ee06ec8174303860e0c0c2a38b76951b189c31886b49513079c5af4a858d621a9c320492f829a054c095812d011e0d0234dcfa51cfd146600d865d0cc2146211fc69b196906c611f81b08ecb1b0c3b2425984b224ba2f6c01b0bca17b40e64023a026213a00dc0230036015a53dc209100529d60dd852494e718041574a718d561a323d9c6bf0a121eca536cc65192e0a146504a6997be38a46b781eb181d299e36985b894c70edc7a54583871e160a530c219042a0cb40ee45af8d86091c2d74a5b94b6301c0fb8e2e94b707840f58c18946f39241d283b31ed9260e26c8a3690631ddc04344819f9e12020a0c4ef028106ae41881aa8997132c3be83a90f1925e64c189788ed31ac4117439f8d7e142c1cf461f9636205c063855c89a314240b382d10c3e2fdc40086730ed2134252cc5df1191295e0408daa84af262c12b88a2859f0b4c167896a94ab3c246f082871e692946863880715ed2936626878d0766132a525ca4b051a25e2525cc81050631a2520c20b0691278e27089e2935f13f43058b2480f301e41ea4831906235544d74889894e104a12dc5390a761ad212cc88904b609644494a3f9a6a31e41428cc68aef15dc2b384c2945f46cc6ec4a1d923e095c54049e3a036130c29f8230925f278c4974a1b9b5607dc61d4a17895e44e24fac80306d61ad24e7c8af048a267a1bfc37f056e273a4f1c89b04ae259a444c889125a0974497446181c2118220fc5ff083d17a62f185e90985243e368890e939f0ad44b34821856e286a40cc8191042475476d49598652297a39acfa120c90dfe4ac82c3149d00260f38008838b05e4025837f006a1cd2004c21d0a66447c00481c48d2f1a5c59949cb896e0f524e4c7d30ab111862ff8460937b08cc75d89b780ce3f624d2c53f1349237e05791328fc7082c295423f8fc608fc46f49b3829a08ca11fc241047e23fa46fc8df04ae28c24d7c8311a8a06a46cf4831835e20c24d6c58b005126a610c806f042526965a781d700e608ca1d1c5890745268e29f820d174526762b686c72081081e186820703ea45ca103c2071afa080460e4243848616d2399c60b1b65071e39981c693371b2424d4997897212c42904983850a0a3465f497999ea0a046664975831208ca4b7c787079125b62fa84691ff525967c181bd1e0122fe4b288bf04ba274a4b2c25904b6240a4b1d0110be100160f684d3034208742d3800492c31aa40a7849a92bf08748ad4957935615544d349258c0a1ad2211c0e70c163f54158818905c9041e083842309051c3e0dd917d0465199e3338620869f0d3c06a870e82331af407c848b02311b5636a836e923b014c878431790123ef205bc317016d244e0ea88c180e62302487c2d711d7180432448bd8a1606d2434cf211e3a0eb478d48378a2e1474261474387c2211c1f444cb917a33f2232c4cb08c91cee25b84af0a410fd636080d707ea21a205fc4d3017e065a398c025002a034234fc20b15d11a6e39d8bc08d2f0adc14f465f83762da2301c6bd058a13443b18e470ec112ee2e18418896b1cc40e241c3838605f205bc2b904ca193c2ef80b70e8641f205bc7490ea602da1e6c5ed0bca130a10fc3590b261ad20a2d0350b7504ee20689b880b7417c1e68467043e016c2ee869f092a04ec0a28697092611cc23c8a8914ce244c4b6448789ea0e6a1e6c05b079a12d424c8149085e121a25ac495043e12447fe8a6900b6177434d813b0d2e454c24b896f136e1b3c36986c9120e2a3c5468a9104ba0b441918367106e2c3a243c4850d46125a1fdc03509690f3610f8487232623aa10fc3cd21ba087a1e6c21f0d4a016c24884bb0c1e0f3415986d30dae180c4af865f07f6121c27388e78376)) (q (ReplayFast.packedGroup 6 0x14fc05c80bb1b0a2e541448da6817314fc3ce87b504fe12346c28671172a369a005c47d0c2e2bec00587a10f361e7437287ad0f061ed4043848d091e129429a866b0222043c0c190df056e11c2005c5c308fa2bec05d841309763614227844d0172002c3c487bb010e123424785350cd604447d8400b80161b94376818117220a5c0fd81e51b4e35841e2c2f321e502862e1847d015e01941e287890f0a1e0437686e10f6e1e5420984bb091a123c207844f089a002c5c880b90cd619a4088859f047a02847d84299975a0a646a683ab1aa10a6623e804309de129c2508bf1010e112c3c48785145e1b9437686e1030e2bbc25d8299043608745c88d6517ee295a253c4ef0086019423e85c3001e14b429b84a71bb228bc6b283ed078a1e243c286e50dda1b840c38aef09760a6410d8b91172a295a253c5c30c2e112c13f84130f421e6437287e915de178410d83ab0ce2358c6c38b951b510bae21d84372326047e6e78def07563782084c24917210186175843508520184696828b18ed02160fb86e880c3464c02e819f03762e2c1758435085225dc4178061003200e40428c7b18e2318c6408c7307da05cc277847d0f8631fc1ee917d177e02bc03289070dc6041c241905b12aa1c9c5ab810903ba471c5774085a32601740cf81bb17160bac21a842912ee018401c811f07ba129c0fb8084894f129c1458d16894f0a2c6868bd907da0dde37484a11671047e0b883e506ee047c69d8d39191e344c2d381f91765047e25381df03f207d43d3805f15c233cc08f812505dd129e5e584a705163502253c5a70516345c1f68fdd0f0e2ca2030c3d907ae0184605437785163432030c37700c231ec6318c8118ee31fc5df8173008613bc2e185a7099e19b405781ff160e156c54487d10fae319420cc7990dd601ec5c8841880c30ddc03084ef0516324a030cbcb108a129c6938bd3005e0182253c845094e34b46958bcf181f169c602c19717f73fac58344a79796021401784a69797134c26b8d40894f2114030808585162f62030c17d0e3a1bac38b879902e202bc0428b9100c2106438a85c31a82169c05f4419894e14b420c847b07a925de1758c0518e90bae5c5805d0376067c5fd897705d6322c63a8d1b1a32010c277844b1a3a2f2c1ee83d7179a343c01781f708fa22265f8817d0e2e1ddc3cc8889010d2fc623e84a10946021c7dd84129797347468c8d2103f2134c5e583d91a1e11f4006871702fa000400183c91f761052006c7770f320f2400684149797348426981f907ca2f3401781c3043608745de8c9a85d7017441781bd00720dcc24b80570d4a1b4c87e82ea8dd302bc01786e915992ce6057806516722b324bbcbfb171601740cf91931a02340c6388d0712ee0f741eb8bcb19fe02bc01781f7159a1b9c37587770e3a2fc40434977a3263404682882f1a16169c607846908de125c5d186d312ed303e5498c0d935a299a5fdd193085e2fec605cd0d051631c25fdc42f17f634d41458c78980f0bcc8964bfb97f60eac63a4bfb885e10441d58bfa980b10d45ffc28b1a452fee1458b0c97f3169c5834bf78a7e2e52371c3ed0dc60f141d5847d18f210a463b4acd805e2b325f8c4a102f92f7e633828b19752e2e02e81bd171635dc7328caf08760a2c7524b93879a2e4a5c5cb8b00ba06f48c980391ffa20bc24b80570d4a1b4c87e82eb1cce0eac73142eb95263d3420682eb23992e2e00c805d037a137c01c8437194a417c41780571fa22e2c29084f321fa256a5c5c82f20be329428a86d31716130c260895a971716145c54bdd9fe20f52586cf810862348a0f5d06d00fe2c346bb81eb1c592ef68968bbb82162c825dccc5d0756313a5dbd0ab04e92ece2778b1c82eb170c0ba4bb18a8a0f525d7c6730ab12c762988379099e170c7f18fdc8a330d5428c86b495fb205c82d8afc8f87133c298837908fa170c3e184ab0f061b8458e4bad9bae0eac6f14bab9ba637441d58dc097530a3465d4ba599ae09f4662433d850e09f472b405989be0cf401c8058867b162419e43b9871e41cc8db83b89747126424b814b220d171e2e38e489743161c1494305a2ba0c124bcc97918d92e7e819853f07c51d1e26d8746965b0bcc40b4a8f82360572492c4f7151e16cc596892509852e6e0b18b99858603a25cac20b0c952e4e43886448533362c14c8d50817b046c05e4b91801a000c042417782ee19ec340856509f6130a0ccc049037606625c6cfeb1fb9149625c84b10a492e2e2b085b896ff13845bf4b878026438a15ac88f056a224a5c2c03701a12e0e27b852497030a5c13a4b7f8a7e1a1c105857a963b0f2400684ba8ac70d543648659108102c616580b0828b436c58e81450b7214542b14b7b8d8e430a5bcd03b18fd2dd62b0856909852dce0df805c96e317fc322473d81f21cf25b7c14b21ed2db623685f5059646e25b5ccbb19460a146334b6989b615ea028c051226d2d9e595812a96cb2d4c0954b5f80f615240ec4b5b815200aa52ec4730936052c52e4a7582ca409c14e49e389ee29d2420c4f910810df6162837d2225006e00d89e28bd3006c2f44577803615da5abc01b21d120de00d8836879b006c1e643fb80360fea32dc01b0cb5051600d81449067006c4194879803621e25a9c01b21791d5e00d875690e3006c4384b4d8036) (ReplayFast.packedGroup 6 0x77c2d285b716920fba040c1f503ee30f461c81f503ee0ecc1db8c33010210dc5e3436d8daa0dbc36885208607077c207830300de2cd41b690910b490c0e0ef8303081e0f248b9436d8606103c0ef836d1fa214ac59a917286070ddc0ef840f16be0de42258b491eea0c0c0df81f91e66242c1fe8f2b00160e947914303806a0124181444b83be0de420781f903ee0f2461f4419986e30d41f68c3886072ddc03784b706060752207c40f06f235740f28be103ce36c41ee8da51b52242c1d28da6881f07e41bc81e11c820fc654d83dd1c7220ac48583a51c750fbe71f83dd1c720ecc415437983f6078c0fa837917b607f46b48d6307ba357c1d2890b1ac10de60ef837907933f4429543c58032145426d85b3215a130a181c01900560674082826906050de60ef820700de0de42d2837ba1222cd21bcc1df040e01bc0fe81f506da434c63f437783be08dc36a885c8103020450d4351818200aa175c66d0ce639fa14cc045174d037e58d827301be02ea130cb110d11065632d8bb083071b548988fd10ed5060625e827282830e0c1a88ea2823f19fc8ab408d8a2a2dd203dc08d07ca01ec10a41118176043e0238056821340b42349176817729cc15784f30a41028633986711f1d021e2398ba280c305e459085492066042c1e68ff1225a14840a98eba8017464c02e81bd0016018404380a1086e10ec78983ab1df102866698ce3086a0eac66d408799ae10ec784406180162e2c02e81bb037a067c8c9850500c2021c77d8cd71c0a3bb46cc8437086205cc27784d712ca3c0c77f844b0b8611f43e184131e0e1e841ee871f185200bc8944087833e0f641eb8c2919ae38147768d9907063c1c0178197086e10c402184ef09ae070c38b89651dfe08743cc844b0b8638d4209847b164101860058b8b00ba06f40cf919300c2021c0508cd518d60f641eb8845178a303c67040a1886e10c405d810907563bac1ec83d70142309c6078ef682133bf41ec83d7014230ac6078f10817702ec6cb4061801601740de919300c2365c635843701770eac6cd4061801601740de919300c2021e66e84371de60eac7864061801601740de919300c2019404284311dde0eac785408599b60eac6694065886e10a466c406180ba067c5c584d7010a05c400581bb037a464c0308437190e334c5e284ef07ba1f0c670406180ba067c5c584d7010a002c0dd81bd232601841ee8c27075630aa030c47d02e201841d58e07010e3c42030c4d71dee169c0fc866d1fba003624687b90fad002e5c5805d00c210dc21d84310016019405d800d0516464c0848f7307563e4a084c19f02123da41d58f90821311f408485a703f2134c7ee87d10fb21ddc38f83c9000205f2084cf7907563e52006c0bb00ca002c030843b171601740cf919302123e3c21d8f67087610dc006800100063e24087847d07921e14370841508963e12087c43b1619003626981f902fa1c5c7c48b0d1f0a112c23e800c82130a2c00540bb80ca002c0308431087610dc5c5805d033e464c1ee80bb05162c347c48f8518b23d9c23e844b005e07dc44440bb85162ee40fb8085015e02e42508acd07da1b9c7b488311ee502e60fb837680cb002c14580648143077c25f8bbb204101960058061086210ec5c5805d0376067c8c980651ed238547af83d907ae2bfc6278f671ef202bc0cb80050b4e1c5c38e80a11c9901960308431087610dc0328f9107562c32032c00b00c210ec21b8b8b00ba06ec0cf80651efa388c1ec83d715fe31747c28f95015e065c00285a70e2e1c7472980a1883202fa032c00b00c210c421d8b8b00ba06ec0cf83ab00ca3e3c0fc84d31ef60f6462c8e1f005e010c27781c3043608745de8e5080cb0f5c7bd400b80c210ec21b9193023e464c03084370142464c03084370862002c0328b8b0172371c5f28dc51b82185c2e183d71b8637342d381ff16c22af458340b980c210dc2188bad232601740308437001601945c581bb033e02e46a88dd3008613bc1eb8dd9145e37b462d85a704c22a24144827f043635946d58c071b1502e62e1919300ba018421b800b00ca2e2c0dd819f0c2e112c1d580b901762fa46ef819516c2358c3f48b210f322b2205dc5c31a962f9c6ea81ff16c21fa43f887ed0e421e6437587d315de0dec0848b0681730f5c6e8406587b22eaa005c061086210ec21b8b8b00ba06ec8c9800b023e02841ee80651b8e37346e18dc50c2e169c29884cf0cda170c5b08abd0aa501961ee8bad00ca37b46a88173010f13bc3e140658b8611f430b844b08261e643f48b6107561f32005c061086e464c0058beb17ca0eac5f4400b80c20bac2188437171601740dd819f2326002c05c80651b8e37346e286170a62170c5b08fbf010d01961bc80651bce353c29881ff099e19b40b984ef100a156c3e885bf0b8a1c846c4814101822e02032c5c300ca37b46a88531099e4012032c5c308fa019430b844b17e2104c13f87a10f3a1e6437287830fd22c8c1e485e11ad2355c6c78671028236c414b83c481730de46f48dc91bca354c6f9844b0b8605cc277853103fe133c38a87c109562c7437387230dc22bbc084837a801701841758431086e2e2c02e81bb033e464c00580a19bb637a41d58dc880172b6c14c8dc71a922bec6e18dc5015e11f405083f107de002c10d821d1ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x15a45a4808b105a00aa040c239010224aa2b1c5030985156e2708a170af515162b9856500cd14e62e4880c8a6b1b4c2da44fb91920fbc30a8a68891b12340f081f718010bee17d81d687df0fbc0f081f7181109561858344847b08f4479823b144908f612a823d11a90ba60f082e889571d0425544f19382095411e88e28977216412a823d111912ae474823b1431014602883a08337019c35a404d80aa077c25586cb0cfe0d641178231009a066a255c809136e1752253c5df15fd128600e81fa8037006c02e4227844e0ac2247c58b00320d6436688710d69066e27d819a891b312c6af447597ca07946b0444d8a760e4632e84c28037006c4ce839083f7004c0fd43918036229c00d805503be42441a44383897a076a17cc2fb06810b8e2e8844484f341ac18586610985094625b825080cf182430284c28037019c1b980670036077c16d801105c6463402b80390706403a0fcc7a70df9019e00d839100ce06fc413818903f101ae25e827880cf006c1c88bef00d606dc16c806708ea26cc8b4406780aa077c7e88803100e00641ac862d0c7a18e41bb80670b1e161c59881db05e6176c246842900aa077c17c8359089a132c0918fc8891b2e741a444758032164c2c783cd15090e461c881bf03164632225c5450d690e460ef8055006a01b41ac81b723224702035c01b00d60e440df8827031247621c8c01b00d6403c0ef8011036e08cc053839081b3316c23780d88723015c01c838387220ecc1c1406b83be0044035803501b620ca1c8cb031b79094625e860c83ff21145df81ff18fd068631486330d69006e82f8251037e062c8a881a104a206fc0c58189031a006c0e9d18d0895006e0ef801903a614fc1138a150036191c0fc839108e311d45284391872207dc36c43919b2a367c1d48d96834309440df818902fe077c40c80d923b20682128c1df04a20e44227c82f00210e4601c81b7066f414c1194251836e01540ef825105b20e4433f86850d0e1134022804b10c208b419b82f3170e132a226c80700ae00dc2268587099604cc222444d86b208cc1bb814d09350e467e8805503be0be400c8359137a0d240a680a700ae463400b8b6684a306dc0ef8011045e015420c82f305f608cc053835900ae00dc12886850d0e1ad417089af099509460db81df002208cc053918d0146053402a82f900322cec1a441a188de06841288391210e035447f874f0e0603c2225c1f914d110664d2822e881f15743a143ef9ace07945f6425394b62fac0f28d6484a3239412a8a4e83430154186825104a60682065c0cb15750dfe33f86850d690de617083778c5a18f435a436f8d521acc2da42bf90d213c479883a91e4d09be0a690a483a7164c0e9422986ee15ea0fcc37f01b2094c12a816b856e239206cc16b04a603620b5c89304aa259a040cf4d05a20afc11d8a1280ab01540fc816b00de02040ef8b35006a4114353918d03f7007c41941f980aa02040ef81f9081d04b60a9814d025907e6024918d00a907d635586a30c8505ae0b583ef1071074e35886a700ce004429c8fd90bd2190a02ac1f503a607ec0b5808100aa2f8c0f3c00b0cbe201a02ac16b03a607ec5f481f522e60de404083590032077c0f3858b00aa07e20f3c01903ce07e64039193074a2f9200dc359003507d60b581d303f62fb45f483b3075a2f8c1e18be48037138400d81e30af5074e0b581f50102074c4038da92326002c6d383a51b4907d60b5836f1b5d074e0b5837922e602041ac801903be08a40e9805503cf136c29f826e83a705ac6d7816b1b520ecc02491511b49016602c800a82d7074c0fc81f502d607dc61f808103ce201c20c800b1e45106640391931e560e9479941e7806a06ec81841d383ea05ac0fc81f7187e3d0479983ad12163caa0d0cab111d105ae040816b03ce068422585b303a63aec1e2c14d0939074e2d984db1346162c29f801909ee130c85681490939068604081e70b1605ac29f81f703ea00640ef844d11723aec4038bf303a6054c0a681a12152112c26d85b3078a42b426184f309ea3f844238419117609444e6444d8102079c0b5844b0b160d6400c81df00ab136c29f81bb124a01540ed444b8102079c1f8c58b109109be2bd8359045213dc1f841fd84de130a0f3c08103be079c0fe840f8032103c4de82330ae6004459885e3101d103e053918c87e314841bbc871163107f650a81e783ee07d404081e7100e07f41bb800b18650dde0fa81f717e6068404088070436464c61a8aef0e4e0c0e3b98ac083fb02040f3880702d614fc0fb81f503be30f40fe8c3309c615ec61c90ff029a0eb41198587186907f60fa81f7187a02040f3880702d614fc0ef83a91fa230d45a78fe522f2158c2bd41e783ee07d45a58bc683c71a042e4416b83ea07841f8408181024524181408181020ddc8b981df03ce078c0fe8d69161601bc0ea816b081d079e040837722e6077c57a8db103ce357403781d5089605ae01a81df166a05ac08082ee88970ddc207c1df0b6e16921f7c1e303fa35a21bcca9f03c607ec5ed437781020ddc5a483dd10560de41d98daf03c6359a1bccda503c6357a1bbc08106ee36bc0fd8bec86ef02040ef837703c607ec1e48bda86ef02041b7cda907660eb46d283c31b4d020680680810606077c0de82368103403404081e103ea) (q (ReplayFast.packedGroup 6 0xe9476942c19cd60ecc73041fd8c0e28fa0e8c1d103fa0c1a12ac30f12b1094e03b81dc84a338848b84239847227844fe4201863e180a0fdc2f704e5015610081fb00a908ee5ee84c284730c7c18e8994846f220c1a4421f8b8e087c51b8f49075a3d6210fc56f0756298a103c2c705820b244b442019d1a3a0c1d38e9c83ff35cc74582851cb107ee1d883ab1d0106760ce83ab076236d20fcd19b1b6d07de48e873283df24b4162893083d30ea460a41d99cf60eb473941d39af635d41d48d7283730c6c19283271369060e0089098810300440408183040207bc6ac4183802207a208fcea907663a12026c1df15d20132040c0111b1901f600882071ae230441028e7c80ab3a141d28e8e809b00445938e69155d006e1db8e868023077c02a801b002201f4040885d0c22047c0c181b905ae0eec02641b98306020403e81df00aa006c008811f0c2221743688ff3029a0eec1184183810201f40ef80550036004408f86110da221741ac84db003214fc59e8871095503665ff8c748103006c0ef8055002201f404080d9037606f40c190cb045a029c46581d28307077c02a808106b2006c008807d01b207dc7e885170376201c0f384db003214fc5a784c308421d0a040c01b037a077c03e85a506a6015400884db010206ec25d818321ae07dc0a58a69017609420c1c07d0036077c2d2835300aa0bec00840d986b20bea040cb3d21260cc42d2407da0be006c008808100fa16c425083d280fb020400d81e7010201f4008801b00aa077c06c81830a7e06e433f82f883730d642d984db091e455c81c40d9810201f400d80d90307407439f818281b3006c28a808106b200442d885b309b6006429f82e30985020600d81df046e147c495807d0022006402a823908de0364040843703b2049428a85b10b6615b45ba90ab093a42440a4832f04a904965af83e08103077c03e801100aa02040aa814f06aa04ac0dc40818102077c11b801b002216c42d9801900aa04948559091093a0cbc0a4830b037315b41a2412583be06e411b408183be08dc00d82390a3e24ac2378515002216c42d984db0032141402a830d15d214fc8498e4b05de2d7c26181eb080217242e890b10be6181455b8081088a0e142b681250476284c51583b91459049647d88f912061ae441440d980fa00440ef83c904a501f682f812500fa006c00885b309b601540fc9039206e13cc06c821e83f3077c00d80110b6201f41ac892900aa16cc26d80190c56424423a412583be0154008801b00fa0d642d99091093a04942b68a408373004400d808d8032023203ed05f0022077c1ee805500fe06e46c9807c8373077c00d8237002216cc02a8b49093a049628a85b10b6600640a48125065e15b45ba834521560c2a06cca7b1035004602e801b037a004423c84f10036004428e851703f200640ff86cf1fa200dc5c980570b1e07ea008c4ff0dae006c0fc835900aa077c2788bef00220dcc0dc82330146200c8ab89f50f5e036418b883f096211cc30644ff803606f42788bef03be00440fc83170036015441391d9031208cc7e881570e762b7c15440d99ffa13c40ef831701b22062278c1df00aa13fc0fc44a780ce0ac20fcc317003601540ef85a506a6232c36b81f917de129c17783910d1107e602a81df1b26144c0fc44a790f6077c00885a506a6006c278836f094d144e02a81df1b2621ec2d28b77224612bc25e83310be213c42ef884289ff0d640fb42e38b920b8a27dc10106810ae615c82cb10410ae615c8950865f146c28a86ab0eae07ac1a243178036147c0ef801114cd047e18b8685065e0d4c08f8316895719fc1dd86b4891b136c0ea411f823e3ef223ac5130a322c641a243ef8d7e18821c8c4dd0cfa20fa1b7c4dd0b9217c217dc4db10e62024342867f107d0ba635886a70c890a3e32e8661106d07ae1aa86b51fda0e420cecdb9074a371a0c1c28f091a0e940f5401b8036017209acfdb1225006e02a81df026a067400d836f03ed006e09a856d03be067402a81350036060c00885bb0d5207de01a806d1fa247020c1c03500da006436685bb03ee2a440c141f78d6600d41a08349024a3f242b4419d826a006c0ef819d17de14d40f0cfd11269067600d81df079207ac1f7819d0766012c8a8848c83b3077c57481d903c2079435741d995d607dc556419d87de0a3c1d681ea826b04d400d81df0b4a2a441a986d1033a243c80c81bf009221d20cec13503be006c2d286d106a62a441748055037e01240ce80570c4e00dc0ec81fe84a30adc25541d98d0e13840eac25b0af5067627f86430c02067209ac2e9026a077c008801b00aa16947e8835306e60b540ea8bef13ea09440ec41d583be006c2d283531fa221ec1748135002201541b58bef05de07640ea90b1095e0cc42f884a709e10ae615c894485df151c17d42e9806a006c02a81df0b4a01b47e8918d06a61dac7e44135803601540ef85a510f60ba417786870662424c25d82cb09f60b5409a42ef83be006c02a8fd10fc60bbc174887b0ab613ea177c01b09e20ba40ef85a506a621ec008805506d614e452c42e983be006c02a85a5006a01b451e835306d20bba147c47503c207dc601423d8aaa277443b8dca826b006c02a830d097621ec25580d5047a0994384874f0e961c0c3a2875501d20a3c09a82e88ad3) (ReplayFast.packedGroup 6 0x15c13682990d32463c0568b33205a1b9c8bb86b917fa0ce406b838f01e21cfa1dcc2e109c60d0c0de801900ce00e402b91ad04da012c13580290ac5085e2bc815107ba0f5c13787c7007206f402b82110532012c10b850b15260ee42ef8453015e2f1a1dccf43075a3cb209dc23f0dc614d41dc80870ee6102409d4453921a101c48f43b99d4a19c474f433988da17d406b8b7d08a50c2e39d8cea85eb22fc50e89d484df054421b915321c908b60c58b428397125c137849882a3452402e905f039613840db87450af200641168fd1043e18e41708a17171e019c8d6918d09c20b8450b86e500ce46b40a8814b167508b600c81cb09c206dc3a28579043e18e41708a17171e1b94406860500ce05442e582f5060e1e0a10bc2550392085a0e5c1cb05aa036c116832d067209c48728a4c845b40340e5c1cb0e8a15e411682d905261b9c228422d83961d142bc82b3043e0a4c11e845108ce0a7c59986e7050a03bc31e86fb10ce1d24616917683cb048c70441cb836e1d140e5820b045a01141e981e505aa41a406d8271099507960db81cb041608b402283d3029a054c107812b036e072c105822d008a0f4c0518153045e164c356820f100e006410d8465033e1d142bc81df06860c2c2bb82d90266036c02b8275005a12c41dc8293047a05f438b871d0dd61acc3c08c411e9e07947224577836e072c105822f0af20d0c2c9801905c23fd42bb41cb836e072c01a820d01b61bf20e5c7450af208440e581c90f0e087c0db880702623644119842d0d5a3ecc3a14787a01a1e0e12a82be8d671c440f7c3b303dd036e00b80da88cb1acc2328dbf099236ea3c0c72f0e421efc7218aef1bf50bd610582f506851da636c84028e8b1d1402e87690c720b6423b804b00ae00dc00b8b25097209d452647698e8a012c2bc87690c0a40223b9c8ad1156221c25488b08ed31d140258057002e00dc2398af7164a3fbc25c90ea8eab02e468b435586aa09c23a5c1cb0df91d16417804b0af21d142708057006e258a3a2c04b00ae00dc22344f989f22c921a5c34b01e51b9e81685df01591b8e37188b2815b02b4505432ba03a0caa210c42120d61bf2195c6e700a612b4195474188460b8239fc8d91212091c47c444d88e643aa17ac44d05ea09ac185413da25a04f239dc11317991cae33d8681107d1c9e73a8ea5051a35da391cceb0502331238ac11319e11bf655d822c8ddb2a8c541825d1241088e0b68222842f085c156425382da04bc81182528dd3023c01546e7a03a014c210881504591b9611284a7942e129c17040cb845a054c0ab80ca84db1da413642f582a20bd4158426d884208b40ab826d15750c062378469112d0a8e15182a50602292c0ae46e3937e26d401189ba84ab255c4d582548db302945ad46d58d4a29c2368c4ed03851b36588868c8603057418086288d972c3c15846b388ca135c2668f5a8d5f040c241468b8262408c597403180622fa2342c8410985142e675850b18e919de8bf8a328cd7007c88e42bd93b60af44eb4669802e351a09ace4b0269196e06091148bff196c2dc45fd8bfa17fa32fce7f1cfa19b473c465b9f824532156c87f055a22aa323c14d10f204aa1e4c659067d034e06983c88c5b179c2f784c2890f134c5fd817c809f013c243450d8a1a2832310d15306910abe02982ae87cf10ec1f344fd9f4618843168e7e873b455c26142af89ce0e6c1ce84fd055d08d62ca82348bff17fc1d04235815608d2322c0670555148e26e85228c87150c2a38fca852b059c14a4633851a3b52219c4331f9918b61458d708c53031413b46219f46397a30cc2750266118230bc85b07f9174608585d085db0bb47a04519897a14622e0c5c10762360a285c28d1a450fbe45e850b0e561ff41f7461585460bd40ae461192da25e213cc6810cf6066a082c10504f118362d08cb88c0f35d41d78d7a8c0b12b4821407987be100c03c46038d9e23aa2f6c4e104b619ec2bd45e3a0b6205a2edcbdf1949175625f82f300f917467d983428b8f04fc33b45c58d0e23d22dfcb5f065a44b2225c541089509b613682b08b6b2ec48a688ec840f32a41d98cb683df0e94684411f840e07bc16182cb13a1006e08f85b500363a0a2dac3b1076a3a8208fc11f1d3904f61ff83fd1cde05340ab813c85af1b4430082d68b3f0bbc13b458f85de2c6a2aac0330aa915be362868c83370d5c0cd42f9896e12bc17c456980622efa2aac02f179114d60ec8e7486ff1aac3518640809b01341bf80808a3312c42bd438187020f82289c85b080513fe598823289e3019c16444d199e20a0466444bb8f7e3ee459142d785ae44620bbc57302ed12ae00c85ec84730c6c4c441b9837208e2250c6bf0c31123e8868b568487004412143bb85a20eea0f8c01103e11226008868a88eb004458a41cd80320732210c019101507ee2eb81fa883f004444040e181c2107a1fac46f09a10f260b38b6284bf1ac424441f38022097a0f2c1e511bd071e0f981c6817f081405f43bb88da0fd21dcc19509090cbe1468ce2862f35cc744820518250c3e0088c67197208145e0430980de082489a802b03a304140e842f9897a2e7a06cc0d919ad07e60fc8dd8822b057c08a42f7842a0774177c21505e60862171c2a9055e05ec03342c99f862d320e8c01903a20c22163ced11daa))) (q (q (ReplayFast.packedGroup 6 0xa0e0dd805c84af0af4359424f9d9e3b341d683b31d960f0c76440bd970e011400980bd02423f2205fc197017e1c64252913e8497205c3994249994e2ea463342458cee0b14161895084871b0430d42419006142c35a4081810208fc0114235806e01745cb81be83c71b1c26e867b0abe16c40f1839c83f304cc085847e83ef09742068416836b113c88585a4813706ec403409982fe201a011c023124501de06b846b01e1008e011898500ee263c06b846b1146059404d81b5132611e404c81f7016603ac37941f7930a15dc12282410496262a0dac8a3004626140fb8245036907de03b898f095206d682f898a81e7026c2c0824903f1008e079898b058601dc4c7846b036a228c079898b01ae008c07886fb0dfe1e8c3b1884f132229443a68e6f13262b0c4c641b5914603cc4c5816700ee263c06b898104ae0b3423580f10df61c0437f87a30dea1d8c4098367131a1a544368e6e81e7228c45389910156264c03b898f073e26043d787b3130d02ae0b790d700b901de03b899308ee257203bc02300ee11cc4b080f30da6228c5c4898b04ae09144c281b5014e02ac11a89870c1607dc87881890d6a40a419582ff134a090a11ac2d10d82228c0b2846f01aa17dc2d691c90506270a0dac8a300462b64119898702fe0d2a079c077036a05bc36b80f31fe506d64c8898b04ba228a079c9911146093c3d982d5130d01de03b84730133160c494899080ef02644518417131605bc14e835311461a7423787b30b0215fc4c38985131a1ebc055898105a60fbc0bf8077046902664518165082e262c04c89870f6603cc4c88701114e1bd47f389848133105c4c586d702de008c1ab81b502fe139c39990ab054602640fc829d932211cc24f41b5882e262c30785690136261445387af13222604286829d05a61cb40da4569882e262c0b281f90166264437888a70e6e16ba20bc16508de1b04168886f10a1008e2be844f0046264c20b8569132216242c588a3131a26144918165103a1bcc37886ff0f4a1cdc0798ac30fe6261c4c7817f09ce0acc66145699246228c20b844f0046264c2be829d0fca1bdc0b281f9103a026c2b440238046105e20b898d0b1226442c1c40d1145105e20488a28047248c3208477131e035c233844f11460594011898d0043027440e80210de1008e4518641004618fc2828583132216544c2841706e6262a320c0230a0a160c4c888a30d6216544c284170c811ac64518991131a21ac320cffd1315008e2c189910d4e1ac4320858d131a11e4011464188f219042c8898d0b06264435386b1004719241598ffd0045190623c86a70d6221341e686408b07113c2be85890b16228c4c68985013a248c0b2881d0de21e2c2c183f7131e0e3423b8b6f0c4516be3f989848ad326142ca898c852315542b44247848e0a442d7474589ae1364774473f9306366a39dcd9d13063b8a25ace61130635ba20dc4ef0969006e8a4801a8273106c52e849b0d5604e2152c6b5054a22da384c02f02f91b362278ba08047262c01188a28b5b03cc2d6870884af004412b8980862b1b242b986cc81cf1ecc4f540778e66039c03b815c86273d844fc423984720c4c18a42eb8ce20bac75c47359d6219bc75944b5843a010c25a418789da061a375c65717621a22372c7350edd192e42083a08adf2de46a043c98d120f2434843838c6a14a217ec019162215ba03bc07705fa0e0c31440c78b9e031a2f6c9cb0735143e5d28c748a1b271c287850c862b27b418a898a8bc31aac35185ec80d70bcc035864a899313242f044c7899a13242638df883030bbc0c082f68bc3184c2f046e38e4631d2359c0111c9d18860618ffd0c411a6622789750b491a160c4880686b3113c2d283590d6918f600889f114190d561aa8bb68c67096c342424180222614120898087470e8c2dd4593a14e249a2a1c57102a10c5e1d78e7283a300940e881dc85630ac448a41a98ae2085a0aac011062d02f60aa80bc801306a400444ff8d921a32082c01909fd009e0138104864f0c9c4f9450b8a86142a1a8c17b06a1018626e8060861305e418440df8b9e037a1c8c683072102f60a480bc83f3103453a419d833a07e21aec9fd06ba283a20cc80f1fb10c96119841902a640aa097cb53025d0c4e19282390626269a07fc0ff025d0c9e18d8313064e297a2bbc011130a09244c8430b861634722b3c2b9239609248e74563889e08bc2d240c784ea09cc06390248a6b1b2454c450b8456392a258c2831ad90ffe0c484e6865f0cbc144c3ff18da0a24640432f999e0cbc635446588ca2954144828b1b51119652a86331b310ffe143828b19e90ee681682cb166503160628270856322cc481889f07f22482137c3fd154e0ffa10bc82f027505d612e88b482770b942b3815107ba09bc00c84e3036e0b840338217027605d48a782b108ca00e402b804b04db09b465741758276082c10b815109c6159c170857907ae09bc0ef8343037a0b9c00c80670072015c8d6804b04d6130c04384e915fa1c340ba826d996e0eb465541759d423a9474c8e2d1d3613340ba413b842e054413782b3037a0f743e3857907ae00e402b8299009604ea10bc15109c6159c00c82e100ce06dc2bc83dd07ae09bc2a682b3042e0c3410583b90666453c158881704d9119629084b902da1f14095426d8072) (ReplayFast.packedGroup 6 0xa7c2b44129803215ac1c581290d921a2432c838904c22e7432a805d0322129c8a48b9d0d920e2400c8261025201740c883c30a05129e27882ab004a129a2b5c82f21020b841c5838900ae01741e18045009206fc2b4c00b11a621922acc77d075a31321abc96f0ab1056e1ab815a84830d5c12041e386ae078a0f2c35703c9159e1ab88c083430d5c0d042a586ae0a922b0c3570c95157e1ab8614818b0d5c062455786ae18ca29cc3570cb514de1ab86288a3f0d5c32141d586ae0752286c3570bc1112e1ab844a87230d5c1c8405186ae0142285c3570a710bee1ab82fa86ef0d5c1bb422986ae08a2280c357108113f61ab8a8c897f0d5c45b425b86ae096a253c357222912961ab85c8893f0d5c8ab448d86ae3f2223fc3571631107e1ab8fca878f0d5c35a415d86ae05721b6c27d19910ae61458058816705940594105915204120bbc35702ed0a76873874f0e063fe2124cad70a21005600a82488513133436842578c9214745c9408982da022485b86e902610926012874a845b08b4247423f80fa08fc23f41e786ae136c31786250a2e096c2f481d483bb329c0ee8cf1038a33940f38ceb049233cc2d3801118da134c005914907d60f646678cef19d23f7414487d1085e1ddc5948cec83cf07746788c6d038a33941248cf3178e002c02e83eb194e08640cf81bb03ce065c64487170e5e1ddc4af83c70919077667581c519ca0eb41e18ce6838b077414181c503bb33c41d98cea80131cbc3908008838b45240e28ce7074a33aa0e2cc89194e333c0d38c6d083e1c5c390849f049233cc4a6805d09ea139c0ee821d1932095c1b681c509122d7c14e8ce884af146c28e856683bb017466781dd0a3a0ae20eec4f5199e0db4653805d002209240e281b504ad07166538c6d049233cc1098219135207140ee854919d20a742d38cea83bb006426181dd0cba074224fcc890436201c577919319cd123664c8b5f19d1092612483d719d64544025829919ce002c1d68cf081730fac05c429f905e11cc8be804e849309242b882490da6329c22783a100b909266758ce5194e004414f83a519ce1d1c0cf824918d90e3601f8b5884f70a1c13d8c6886ff122c32688530ec10cf61658af28657062c37e413f871a04fc2c941138226008a17ec32b0a3a145c17e432b8d8a1a3423c837e8493260c672411399e62f5c0898d3884173cfc7cc866f1f2d07ee5ea8cb71a6e004438a802282e3397c27e8d71067a2cdc653415b85b207ec1bb400f98ce05c465a8429196210d402c8b6b0492176c8a48b3f196e320c4a584ed001e2f041ec83dd195a1f0c65c400f990613b426b85c30072056c65c83d7195a003c29b8c9505e62fdc105886100ad056e3368197040a1c6c3e9832b195d01ce0ad8072817b0d5c05e44598da63f02148c2d900b904e6239813882430e1414840978076025c0908357151d0f465c784a680f3054c03c43a38652171a184c30916ed037e26e80de809b013425f412f803204ba027c4f5009d09e62708278874316ec04685b8872f19a43a1438d82be05840b1889286f31164528436f934615aa185c28b1cc9060e1858183004504d629f820b0d3e04d2029c053037d0d7e39883508607059c18e835f17350a7e67283b319e103be6cc89831dbd029634980a501de04ee82f85a481df16441fe84f5072e0e6436983a2814b01742c883fd09ea41bc2c88401014a0ff41cb83990d2603bc181829f029a25ec25c84ad0276266c2f8413b896e0dbc084813b147e463417b436fa31a015c530803902a10c0e2c883fd0a0213d45b9429f829a43da077c591080205341fe839709ea14041c6869308ce417c8bb830316662dcc15982d9053e41c43d5870501dd0c0e1c683b922ee40b42fa8467166620d487f87a310c602b202ccd2300b20c0c67e405980b2348c69f83ad078634321a2c7d10fb21ddc38f800716a10c0e1d98d3f00b3320402e81bb00b233f465d8c93083e0c0c38e40599a46002c02c83eb033e06ec0de8c811976201c6498ce300220dbc6a08bcb000a0d146508709065e09f45ec824f04120bcc891436f87ba0f5c3aa8bd8868b1c6c3e98cbb002232042a684d30b4e00147ee85571942345c29683d116be0f6417b827d049d07ae23b8622832b1f3c3ed84c8810304c4040414f82a60534095408d8b6612740a7851f0b6200640ca86ab03d60d141b780190b6612740a781950d5607ac494905f09b616c42b0808d00ce42ac1bc8d80868b078c27f41eba0be42442b88b5c832b16cc24e814f20be424428a84db0b62006412d81eb0d6a130c3ab8195068a16cc24e814f0b6217242eb8610832b136c00c85150b6612740a785b10d6a24a42399091086e2e1c39883a111a606542b8841707c10d162b8834488ff04c401144178076022c3cf411b8d5a3ecc8a6408b86ae048408d80190116049c85b8b2a85d7197c175873481c7038c15443ef812a09521cfc6d320910e764d8817511550d5e354814f09390d2e8c6804916e5078e27081e30e55090626d880906961482039c07304810d4e5288e6e869718ec315848c865716842ac42d389ea13748a142a38d0e156a0d0c4e10f963f640d0855a849f093c666803705463b2426f8437059b002c12f90a1057b006401b80db0ed10a8e66680371d9a0e948508eca853b134c0088b8d083d)) (q (ReplayFast.packedGroup 6 0xe402e800b009e065c0f3825e861724a4271905f0186126459e83c3029a08c418b41838262060a176c011007d009e0138382859b13740a941079d8a0bb2068c107090101560dd83cc807f32bc0688e9d007e3a841fd83af07863a3201fd1491cca0b3401f84011aee034413e8e5b0e523f344a68054859b35dc7529149061500fe01f843b1d4900fe06885dd09be00fc166440188620fee068897b00a90346657803700ae10e400f803701a21c9a1f5c4db02a50e8614c915085d30e841748ee0879b07445c142e99e020ba478783ad07863bc2174cf0100320e84770805d001600e40cf808d1cce366c00882e907ae0f647888c2b1e1a169c01784871e2610ec03242e9809e02940cb858d079a0ba21d0ce6700ba067c008873e809f013c0cb412389ee054a08ec11d024605721c5c4b7095e054a1c3c49f02a50dee36086bd15450d5e23c910285ff141c65742498abe14da10ec28d00b1076e53484b482a7149c0468520827b006401c80db02a50386737813c809f0ff4200804f01c21b620cbc4df1b42418c290417392e629bc54b84a91515054e26f805d0016023436c8864817306bc2668248815f054c323408585fe076a032ccd706f633440578bc500ca0f6466a406586f63344042806519b60eac10e408586f6334405c817300b210d426f8197010a13d44ae8520832f074405c417399ba10441bd8cd10172137c0578bc50bba170c22083dd19c214c4267866d02e6065c2cc808d0aa6149c3ea860f1625065e23c852082e702e40578bc506f6334427484f7070e05cc64340b986f60d5c66840af86f633441ab80b919c20dec668805d001631ac652819f07d602bc2d38797032d0dee6528011070a0dea1c3c3d919ba1f0c66a40b9994a02e4008837b80ba067c1bd40b9929602e21bdccd1130631aa05cc3dd07ae335c5e28cd506ae002c05c8c6a86af337c66b83ad043b0f0c669406380222c0410e8062869f3eb4011433b851a12c218dc57106350c5e73d83171ced0b3e7c3866f1f11063e167893305a2274a071c18f01c5008606b816500410c6e04685b6804310240104309905e2a4a153ca6f121a097454a42a5915e247c47f889b01062442139c01117f102061a48080847705a455241d1811a0172000c00106ad06ae1a182ef0691044e00882190262044a0bdc017171d023628d808d0a2a1b4c22c85b9001616147e88019212a0f7c0a4823a828b00dc1e980d183ca034203cc9ad00c31b4c1d04027804e06ac7e8837a804f01740468027043200d410985150856456421a801909ba1d641ef854900c2201c2c4830903a20c6a013c05d003205ec01386c70bce0512013c4dd0c6a01740d58fd1004e00d48a485f10982417c4ad402782f606ac1048fd1006a077c02e808d0a2a067c2159149086a18d426e84b5135a02545bd87bd171e1d6400c8027005617c450b83430ba2012c03c9014804f009c1a141ab80ba10d404683e882f70174046843502eb0fa4036c0351fa201b43b5838680df01bc59a411f82ea20ea00bc687001e0fa4007908b002e0cd43348b1702f60fec1ef4017801e422c2e782770cd20cec10481df004a005c30f82730d0619f40bd83df0bfe0d3c249838b054a0a9c304822f092a06c429181ab023e12d224ac1bf09ba0442249c5cf04ee0f7c30f802502f615048a685910c590d3e341867d11da23bc2da420398ce32e410181dc8007000c1a7449180064442246c0030ddd051e0018146882b000c3504413800620421e5c0030f910e2e341867d078d0e1e246918c841b011c1e941b38cb214e20acc18f0d9502d662a85a318ad016e26e84a50985000e0018ac500960f4c02d40038006056457883a7157d000e05a800308562b420acc1b3000708341d380030eda1b6c0ac83a90715000e2488493092a1054209800309460e1a1c5c38b07520f2a24ac79b0ef205641d4838b07521e6c3bc83cb82b202d4572915915d90e2e58f828317690dd627086810aca14042614139920a04e2106c0b515e210ec02d41a7820605b409540b5958e069c56a8ae7016a2bc425987b70ee20e2a05ac20d15722b9c0d38ad5158e0f6405a8ad2841b069c5638ad515ce016c1068ad10cda13142188af0841b24dc5734159892a124c0ac41a786ea2bc40d3820d158e13541e5420d841a2ae20d3c1a715a50dd60d3820d158e129c55c41a7834e08345638ab906ea0f5c578437586ea2bb449e87750e3e2b6c5aa8af886eb14f42758b69125224f43b6879906ea2b44216805a89d7199457384c5892213ac49e41a7841a2b1c0d38ab907ae129e56984c50f0a1b841ba81b395a210c402d41a795f2150c5788ae303662bb426d84a70ae2067c0d38b8315c906ce578854315c62be40d984a783be260c56d43cb898a1dfc8b343c588ee1b3c5b8420d841a0f6c1ee8add15a62bc41e587770eda0e2e5608ada841b2be40088b49041a125424883db0d2627fc82d89a28713177c02c431b80961da214fc31d0636008a130c0110bb5078e00c81e2801f003c3648435092d08c622782310b49066e0cd8354820b06340824185830a06fa0c8c3c50a2504a66358059050a32f2007c56b0d9220bc0948497086e09841e186c9092e15e400c85450ada42040c88359001d064600c854507121ab4588850303220172130c6c9093a053424b83d70712) (ReplayFast.packedGroup 6 0x1dc8eb871082bf0fc40a2c05d0052018410f805d02be051406d801900520acc233905f205a2ccc170816308a205d405686b91e8a0fa48bb80350bea44f419c876905be0e3c0b288f882eb087c0af905f205a058c22880db02ea43ec58d4175a11604fc1708b33205a006445082b30e66179c2f791770d921f7c89e81910d821afc5354163847a17742ef828d015a0afc19a8097149a205c222415f828a05d41af414581b601740148151031a16941af82d506d60a8c1aa8a4c823319f41c340f98c72257204bc0db0289011e2d1801100ed00766fc801d07a6016200ec01d008e0ae478c404780963de48a48f9b075a3e3a00ec0491c4e0114023815f1e32068c08c8f5d003a03e44c1401d808a011c00e809703be260a08cc4370231057e08c804b1ef245247cd83a9086e3d7208ccf8f1f2a0eac1d88f5d07863de207cc0f9183d045e269841c81f304745c340f789ea0faa051c4f307d50266342895a80ff138413c857a804701fc502893f01ae01dc05180230132420414489f8814724fc03f8a0500ee459450684a9211227e204cca0f127e01fc50280770046417c4fc83130146026450440a38d7a01dc49f815f06ca1d9c38580f90916045a04ccfef119a0084500407f927e01fc042c47322a501fe011815f010a283c04c89f90626028c03b909d0ece1d7408c848b0cf2418403f854d077a0f9204cc37301ee026450640f7810a283c0118115014704e4504409985b6252c4e2408588e6030a03bc05d0132028c07b82d502c6281403b86c9010a16920b1c05d013203dc16a89f9127e059c0518a0d0bea11b40b140f786e603dc2d2416387f20df413f40f78146283404c805d07fe2814234805d01320624227823302ae0aa41b989f9119a05a486686ab0be6432c86c80a3141a0b141be8a0f21160a7c582877b0475028e02e809905b21804465844f219a169204cc05d00ee028c04c85eb05f90266051900d05c20262051c0772116008c4f3805d014627e44658331127e28344f780f71199028e03b908b06b60cfc32c835b01320b84227837712b901de5078077127d026649f839f13ce0dcc4fc82bb00460264502847305d211bc50683c50bd6028c507409986e627e415d816308d60ba423c8a0d13f211ac15d88cd0b4a3e2c14e809914010e7e49f908b00ee283a13fc0232116283a094c12900b20a2c13f40098a6611d400487d087073e146ec828d1e5d0e0610981270429062e015818b091d0926124827486f70e4402b435fa01a169219dc33b1f490cae194873c804311ac01041d580260caa090c12103a90d76361837a869f05b439c413988e604e218ac44d088d0c0e08683a281ff03fc398428985860c0a129c019062906960d282888423004420d418d80ba06341e98049037e01740c690e521160f4c024834f03ca02f402282110a7e017423c870f04a50d3e0df808d0481063621b843907a6007c1a78b8703ca150c8459091201a03f40c6851904ee0c9c34d434f87a60114023801d0a86025a13fc27f18d10cf628c880907010c96206803e86172e1c01b835e84530b0c162897e838b0a1c0e2418d81ce01742d2822903120632114c44f006e123c0608324831b15942b9908b0b4a0174227803700322d64192818d045218b41708d8085ef05a40b28966844f055c11342c98b3e12f417b41f3843607ca05cc4ed0171039e0ec8077062d00ce4688943141e039c5084031806200cc0178c42806300c46db41b5836a0172128c3cf080907562aa8c6e8163189c31881d480f31804164407786ba01740088383061601dc1b982b305aa02c403c89e9119e035485d863d0df61d243d1825108e6281a128c5f9234a439c04c8a02816301dc1b9805d05aa0acc36b830b0706004435c85df0162059489e907f08e62792058c011118602dc389834f118901de1ae830b00220e0c1e3807900ee11cc0584077878e1ae4008835d04a20e0c19e85f50ffe0b7c3818077118d02c650289f70a1202c2185c38306ba017422786651ffa0f1c2ef830b181a1b4c1cf850b069206e479e430b9ffa0f1c2ef86b906ba0e0c008825105d20b84332915300460d240dc815f1e7a44f40ee843306150f1e1ae807910310e0e1ae846708de01e47fe881886bb1b3c82280a38022008c194805d0cca232c1a490e503b901e603c805c810b017422782e10d320624211860b014608bc1e3854701090c5e00891a3127d0c2e00889f71ea2281214cc60505990766008835c821f177c42f4057932e411a027c299009e139421a803900322284087905f105e030c1e8404f80ae0774027809521c9015e0ee8417009f015c00581dd086e0f0c218804f00ba08340cf845f043216dc0ec429980ae097e0058185830a017202bc25f00720f6402b425f8032097c01c8479086e017402780db07861da47378029047f086411f40bf89a602fa12fc0190072036c1e184250ed1076603e86e5140a076479d8c3b1e6e3cf46028daa83b311ac49f404f809e060e1eb83a080af0a6402b404f809e15c42bc84e30072002c417905f22a2043c024801916e60f4410b404f87ba138c027843704be002c185818320be11cc0078af7167a4544024856303b10c2e12f800b07ba013c21b8849089e161c0ec818284bf013c21a84e304be162420c425f87ae0f0c1fe404f803224a418583d709c6)))) (q (q (q (ReplayFast.packedGroup 6 0x782018c0310142074462a40a1806214140f04031816a02841c28031017230a40268c570282315401f8123008e0f8c10a85bf1665050605c9149185102e65f482370172077c4a58be91306028205cc14105da008c01880a1070a00fc00c804d0912171419e40318062314c05080b9074e312205cc03118a6028410380b9185200645f484f523261a4c2ca83cf00b608da05cc03103ea314a018c05d043602e4624819f01422fa426c8385006200fc00881be817311c401f821b01422fa426c83850062004405c8c49035a067c0dfc17d0e2e1c845778bf501420e140dd8076835b02841c2852900ed02e602e801101422fa426c83850062067c0be87170f320de4528844908b6115c0d69199042e06fc02480b8842f31444cb911b179a3eac61040b5816a06b41658c28835b01340a0c0a1070a0fa205ac1ad18a602d4050802718aa0ea4624804b01730f4c5e640b598b202d48a48216816b08e402e80a1070a00c45f4804d18aa06dc01f814117ea02d405c423998522fa411bc28b18b106b6050823718b206b46148101040d06b60508be9007e00440d68982846f07d410bcc2905162fa2103c3b518a907d605083b522923152050c0a11799078603085b6804b00941cb4061925201840e8815900ed018602e808d00c20134029406180c201720e7c0db084d060e026818304bd06c60ee827b00c9066613a86190cd5045e26b81168303060410a81cf1569056621a8158832b0d0c12a81dc8143025c053894b086e0282091c03f0b6e086402340a188761194091843b009a10c402791490142065470f8e191c3a386c70b8613099e170c26487eb0fda1b7c3e9803f0022168c567419588760134218804f229200fc0ca8f851f1a0ebc4bd8f66832b02840cc838309da131c309828d1bae37d42e181950a2106667c6828d1bb9028605082ce82472d0421d84648223137c09140c1806e0d4204dc09b2325029e053804b07a633e2053c05d014e0c6c0d88edf018201dc0cc8db7051609f467c8f571d8e00dc26e81110e5106c60de8076818301740608db7014e06c476f834b006a036c0dd86fd04120a1c78e41b1a29201da060c0c1009a0fa2060cdb7007e3b7c0d6803104363d1c008807700ba03040be87170e422bbc0dd8e0c8183134c26b80c0814f33e45a580a6827701341b940c19eae07247aa40a7807e017422781b1027608cc0a68157014e06f46db8edf19f200dc060827d1d8d04ee01f805d0362023409d41b180ba06c47aa81d7809a06fa0d8c54d007e3d4c2db80468353125c24c86a50ff506860268b72828b431c0a24125969204920c8c27d19950566026843702f20f5c0ac843718ea31f41e183ad18e105e615c806482b30e8400540c181820d442b386fc82a705ec47a8b8e80af2e3c50b805682a3125c24c86a5222d04ae28b86250c5e040401381790a3e095a08cc8ef08fd042e2f882550b960c1a082c24315662aa2080c637020213740a98605110a013401386c91ffa42d424d82e1029643e4007843e820318dc1bd863709ba0234172836b02320a6202bc64512b5009e01381c9011a10d41f483df00e218d41c5805707aa04041c88aaa80af009c04680190c6a265c16984dd03221b2402b41018c6a009c046805681ff06c401f408185f20852030c08d109501360269091009a15c4026856d01020174026808d10961b340304081809a017404683dd0da601841f8844f20be125c21b81e1010101d65bf893a809b013402e84e100ea05442bc905f086a257424c8497171e0b840a586a5211901d603a800f009a143402e81c90032179c1ba807680eb0684026c04d001e417c0d483dd00ea0134007905f03520d24026800f20be06a40dc804e80eb05b48a98437025501461038cae809b054400c905f105e013440480ff020a364c31082e106820d241f08473085a04040b69045019a033c08580510d461a9c3b48485164201d42af8304825f0d240b6812a81ff0544417804d0a32041400c90e5105e417c02e816d208a033c045812f01fe0b84352868b02b104164178151009a20241f58519088e11cc0828fef073601da082c0db062901368408217009a0bec007810511423f445a7852b05e6201c3a0809715ee132a082c04d0cfe420410b86c900320b842a2857321160cfc00782fb21fe052411b826b0aae01da026d081042e422c29a84ff0daa203c329800f0ae6094c0eb86530cb214ec02e819f020a07d402641d7801e422c3348417062901362d281d71ae239c40268982843f012c2b041f5847219640dc41ef8caa194c41b81f480b7016c31782cc825704ac27d813083cf265c07b861683c72c9403b41c9811a072402b862f0c6a125a0e4c08d03c615e400c81e6831708542b1414580ba06dc0a2411f823e0e720bac1750b4a0a4a0a2c18b064101de02e823d00ee06dc0a2832080ef017410f81bf08f201da0c5c23d028b0a1c0a282be82eb05d430e832082eb017416d807682c7475c0114145812e05120afc0bd07a501de03b8292828b1c440f7871119ee0eb467d411f823e273a03bc15f00ee113c0a883e900ee113c450814501b600d437e820902be054435686a70d1e01dc22781451142036c01a86fd0392082480683ef057d01de7e880db028a006402e818b006a0fa40a28fd100ba006406d818b006e057c737801102a2) (ReplayFast.packedGroup 6 0xeb41e18dc881370284073403b8872252c21b803b229225ec026805f013608140aa81e91835026e21c894b086e260c745828d012e39c201dc037009a022c01d8b59130607fa046c33b0d360a04127405f9afa017c65c84391d720a3404b8e7c80bf3aac02f8e89011a0f0c74a408d9d56017c744800b075e3ad202fc0a1017239b40468eb91afa026c26e805f0346278c700405f9afa32e44c1827d03be3974143805f1b2639f2046c08d1cda02e68a4809b876a3ad2046c28b1af9017e2ea8b368077022c01d81df1b26017c0f84087876600fa02dc4f50716016a016c24b1f99001607f80b9014e02840468d951cc20dcc02e81bb1c0600b40e480271dce0ba40028e33004e07240dd812b07d2072c084820902322e8a016c05d0376380c0cf8e61014202340ef8d951dd21d14417873b010e086c04d8edd008613bc577899703861c9401687d3066e09cc0df8ee6810f1414032837301423984599882f205a00a41e9918f00960ba476e8087057a06348bb8ee7071e0eec2d38a6a811b029c730801100ba06ec046837302c6201c2d240b981fe02e2092c531035e00441a2847481ff002c0c240f785b235aa078c5090d7e11bc07887e71002199a078c6f90e0a02cc0a180f081df1a743b240d981b217ac026869081b301742f586c503de1a32064c0491a65018603082fa803f007c0ea402980520172062c50505fd02c6191837e815304c40fd40a38022080a04cc69900b901d610a80c50301014e0a48482803304ec4a580d900ea077c0298049009a02642708027086a11cc07781450031026605180d900a6009403080a9007e02641dc40a981b2014c030804d1e1202a4373803e8153009405480488147009402480a30153201c7378473218d028e030805301fd01d6024806100ea1384058855a80eb0324029c04d06e6036402980490c0a11cc0924053804a0124030805322ca05b407b84db0482219403a820f066602a4051892f03c103de03080f70306013405cc0b900c903de8c0840d072501d603084db10ca079c1ed8d9080a7012423c8183004a0124030804d00a601d44a0918108e6049425681330a5203dc43281e7033e39bc163814d02ae0f6c09a81db0146015a099c18300ee431c0d0412583060fac0f1407580a600940308a7f13622a042ef86b91fde29e4181896680a700942068053120222ac4818fef0d7e177c47e83031125014e20682ad004a012423380610a9a0d7409f839308e60d8c158876704023fbc38588b112320cac44e4025a0be01d4030805301b22a4c01281830092119c0268125072604cc2ef845282673ba41d283b31df2464c78b412580c21534206840905ee2a541008a6a80eb036401281830092013401382250c0a04ec239807507360c8206cc4790091031e063891f08122a52063c40d080e2432012d08b030601242bc90ff0292009420b8731085a103a012d0ff029a0094026905f0af20184094832f01b208c42ed40258d9201340c1804909c21a1c24e814b087215e40d885cf0aca05dc01282e3036a0494063410b809a360206cc2f3001e0dba064c049009a063406c407f865e203c0d9868c804b03242b2908b0d02018428684e100fe066c0fc80248193018428684e100923f6427e822480a70124051807902b20174026805300ed028e0c6804880eb01344ad82af00ee0fac05184f70555012603a8049009a360404b812880eb04ec03a908b21ca01d43438049009a06c203ac061105e13842f889970b960324024804d22a612644ad814900ea042c76a81830b810326024804d0351012606480db04ea174c25c904d009a440c1f58b730192036c8268133009245441e984428193030c02681510c0608948a981910192060c5c28446832310f41c6844082a320bc1f5804d09ee05420b5c03f009a0b040c68bde82a70ad4161816a827b141c06fc23d196d03462f180d0818b031411584be80f301740dd813d0202143c26e807902a60b5c040c0db209901e6050813d007e0404287805d039206ec2e780810c4a0744317807901be19841ac40818202143c26e802701862e3a03cc1bb0016074406d8fd1010209d401a8078827b452406c400b80ba002c26f91490786454409e80450a2e06442fd85e506ad06460c881c504a1090e045830a847b183401f423b8502330211cc5f7210e16743a8841280af02b41c4902c8033006402b41e78032079a02dc01900b507be00c81ee80ff006403f40af803202ba0cdc0190335022600c8088846f0064147421780321b2a109c0190db1081e00c83d083eb006431641e180322d92033c01900cd074600c8836838b006442d41bf80322d1a0dac019168906b600c8b0e8057006401541918032130a0bdcce1032231fa0b8c3bd2165046602584670032464c27a817b09ba0b3480685fd0c5e04640d685cd0986216c28f844b04b6152c1098661064e05c20d6c101129a137402a84e709ea0b344bd8461209a06c20bdc04b07a64524197417189ea464c025810109ba0b3402a85fd12f605c42e781b082e318bc806880709ba040400c84c310b6147c12d841f042619840da817082833ad475b866d1d5d048e6bd83b31ae5041e0a0817b020e078410c812282f7013c7908daf009a3b640e2804f0171050601a804f214201da091c6e5004502e64bd8076816b13940bd40a183a2)) (q (ReplayFast.packedGroup 6 0x6d4007889f22ca227400990490d46093444880b7002a223a009c00f113e459444e85df03461aec00984730666225c44884a10bea1fd43fb87ef00c1018e016888a80c3193c248859b0ce90096012807303dd009611981b8801f1b2400780c321fe053403083df07d201c423980250cae1a245ce86eb0ca6100c4bd81cf088900960618473001e01841f483df00e2009487f81490d9210ac33e855d00c614042f683cf03e9018e00780c3004e01da030c0250af2030c00786c908f211cc03080770cfe087a012d0ff029a030c00780d908e601bc012857900c6009402e835303ae431c0ba406fa1fe053400786c907be0fa4555868f22d61a440388bb1080619540fa83992319018e26d81ca808700b4011803d8b5204ca019c7210e5e010c031402980ee009c0ce401182be01e46ee8011014e00046ec83af0786370a008c38500f2001e48580768003001c01f800707ba00440058435086e10a468f80c500b234744a583d907ba343c63a8d211a3219b4243847d0001001e01683d920be001c01481b90d260282014c00b02c5001e04a905f001e002c00383d907ba10d423c847302c601fc019826f0d26029401487e08067079c01985a903b610240c8816b0332020c0a8400787b200f40378209012a10d4003843709be003c82f882f0686065c0d481110842031c2ef8057010d001e21a810b07b2003c82f8437129601f4003807f0cda016203fc0c70d2602b203ec3dd086e34f41d683c31a15001e1ec8007017101be037802d07b2028423c819680df00b401183dd1b2604f2019c20b020e19c43398f9a805b00b400c803303be105c051803303be01b201bc00b021500ce016801900fa025c187402da1164394016801100ca00cc633827d050e328c00b81dc80670984016c04d03be00b418781df005a0044026805f2116319c0f6806f192900b600d807e804310e403f4003a116000c8b2802112420c940674021805a45948448003211600cc0a0890301e61ecc2068a3514a603c4159818f07fe1a140b9802114ed00ce845916503e2000c016816705a203d41b3402d8006422c0a28325113d000e845801100060dcc41e805d05b60b540194003a11607640ea80ad000600b4233809d02ce459423981c503e20b44009830d066641ec08487630ebe1e943a98037012a02bc04480d3023902268b281c5015a07540ec816d034e0d3c0f0822d003e16540e081e920ce2b0c54e40378006422c04e816722ca071416881d903aa02b4009830d20f61d7c3a983330212006401b808f042a069c0e090670276097448d401382da42dc42a822d002600dc044409d828a097444f402d8006422c016809d220208a41708064813b422c05681d503b200dc82486a7019a08b2016d08b015a07540ec80158312005482486a50d4e064c1178233044e03040968209029d000e84580ad03aa07640a0896b1206088c0bf8a6f0006294c0c4809d2202071422e802d14ed027684581d9015a07540018a530312005404a816d013a040c0d38037035a02bc0ae409d82fe422c0ec8467120629bc1118109069a25ac53e80fb013a035c2398a76813b02740b280eb0919000e8458903028205fc537840b013a15fc0ec822302120d3404a896b02ca07540cf80d501d207fc0768a7d0ca203ec36e814700060efc1e0875b0f260fdc108826505e103b6233908b12d603544818141081602742bf8165034e0adc21680ed0d5e05c437d41ffa2021ecc0e240e992d6035448181d9044604240b282b704ca0a6c3a7870301d105fe84581d9044604241a6896b028202b40ea8685100e41147f78a5302fe454c8b286b714fa119c0e28651047216f20b1c43502150286050816283f7028437340578142015a0bac0a102e9062e050818a808f028402340238142008a0fcc0a1062d00ce050803283b302840ec41f181420d720f7c0a10ac5065e050819683d3028415341e781420c220edc0a10549047e050811e83ab028417a41d181421a5a0e5c0a110c9072605089968133028404c40ad814202b20e2c0a10dd9070e05083908177028405d41bf8142239a0dcc0a10b4906d605082588367028459941af8142383a0d4c0a11525068e050889a83430284518419b8142253a0ccc0a114d50646050897082ef028451d416b81422a1a0acc0a11489055e0508a2482ab02844cf4151814226e20a2c0a112f905060508a808277028455041358142291a067c0a11545022e05089168037439406780cd0876022c21c804d22ca41247fe82e10d4e0b9400d8219066608b41c0912d07cd006e0508ffd0116006c04c80af0b49042e1ec803f030a013402f83c3074204d408583ad028104d600780c78142031a099c5a100bd042e74b866d1d2103f610c80fd00fe40340dc40fd8432422c80680fd064d01fe050807f21161b24007908107920124012867f0ae611cc23c838706a616940b5407f8d22013408586c900fd01460288131a292176a043c1331d6e04c40438e8a8267176c0de80a10bb645ec2ed8b6b02623ab47458133074e3a5a099c0a10a52149414881988263002c01f8eb7075a0f0c6554119876e00fa084c0a114be23dc12e8a6481cf02848c0400789a6169c2a6801107be039c0058f7f1fba1f443ec87770e3e05f400383ed07863dc2073c3c3076e0eb47b584371a0d02e66ed800b1be2) (ReplayFast.packedGroup 6 0x10bc01c8183001600b409e806100ba008c0db82090196004c2ba83b719360024645402f802e000c21a800b005e00c66988d1f07560f0c684402f802e002c0c18003086a015c0308031005e017c5aa403180620edc5e84061819234841db8d3c80bf1c6c3e984d3002e000c015803300ae00e42728183008e168c890847500f60174307852d036e019c170894b06b607cc5304057886a012e00580379966046465b4033816a0a4404040038056005c0c1800b022e000c3c68b6b0ade011c2d1805d036e01641428c8500662f0c104800914d900ce016894b0e1202fc38d85df1391000e0158037002e000c019802b0083060c06d9151008a015c2ec84408067060c005894b00be021c65b8cb30c262f0409e80be8007005c0c1802b0002036c8a8804b07862284020803300ba002c016894b00b2000c5ea8d37005e141c2434003801e252c02385a305de09c416a81950006177c33680bf17a5015e12482750b3e0da404c4033802e060c0058117005a252c5eb802f0e121c5c6488d3d1a161c840d28033030e086c64f8297030201aa025c0170786002c136402b81fe005e00b9149004b001c00fc01907d1005e0158017012e017400c817b0096007c227804700c20a0c03686250c5e107c2f580251fae08dc1a3401f86e6025c00b804b00ba015c8c68209003e038c0e8806480af025c00b804b003205ec015821500ae01b403085a301ce0192036c1c30531015e02e812b1296183c016801902f6134c090817d00964484030404b994a09f4651402b802e025c09491491499005e04b80db00ba015c826804b05aa0b6401580170032163c097404b81b6015c82680171fa201740258035069606b414c82830a3a02ea025c0db00ae41345658b1b05ce005c04b80190242163c1b9805d21960d240dc804b021a32540e38bc080af025c06d805d02f201c4039806f00da4634104801f00a2003c02b407386d60b541aa8271065a113c028406f8032025c0bc88a100de2cb422240718032025c0bc88a101b6017414882db04e20bcc01b806f83160142034c005050e09f47604063850e0772030c36d19bd00ee11d81dc8027417c009803b145a11cc4ae8013146625240d0800f146a1aec12285df0a1204da01dc0130342235c4a4846b00761c0c3ff882f14660914478403b82ca384a009c82f00de1b0c1ad801300c609742448f9d001e07ec056803b1f5e1d7c3b087ef00e2047c11180690c9e018480f86750d3a169c1fa407180c60d6c4178013001e02b40378f9d1f5e1d8c3fc8b6d03f60974361830300e1018e417801300de01dc03188a503ee2682031c00f002620bc037802d00f2018c4ef8a4904461034039806880f3003c4178013058601bc14a87630ff2238c470846f021d01de18e882f00260b0c03782950ece1c2c007806311c229241958a431fde209451c406380260b0c03780f50529004e417806f06b6004c0d98951001e254c0b4840d00c501ce037825d02d20c443b187670dfe1bdc0598143173101c646d813911b901be037800f026901be0378155033645940ac8faf0ec61fe45b6808502ed01be35e882f02b2098c0cd40638a12177c162806280d301bc4cc8071107a01a2038c82f144e055c4a388d503ee287a037c8d502c220bc513800f1452055c35f89470596177c08a913d144604e45104069805a2762033c067042d00ee471831f11ad008682f80690076008404d4069831a0f4c04b80bd043100ee0348235007601a44bd843703a501a60348019801e0062034c02707a6439400181e505d5018e0778104809706e402f4037801e012c031806920be0d0c1a482f301261ec415082e104d21bf402b803700a101a6031804b012a0244093905f005a008c001816d061a003c15082e116120d040f7855f04d2021c10985df1406233c41289fa80c7257414880ab05ba18fc000815b08ee13e403b404b81f2417c031802b85c20404026803507be01c4025802b087d012e080800f0c0a11cc0f1402b84d200ac025807680c710d44ae80b480a714bc49c4015886e1e32009c82f0346417c44986c30026221c00a8899113a0e4c2cb80b100a50056031801503463fbc2038894802b003c44f805d002a05bc05586d7113a0dc47f9832d05aa224405b888e802b004c443800f113e0ca40d18015111a160423d881f1046224c09f81b3213a416412387670ebe15442a787910e6e1d4c7f78895013e088433183bd00d2416c851889104ce0c6200ac01500a7003c44f401583463fbc44a857f002a1aec009888700a622742848139112e0c042fa806f112241a443e889280df17d41a6864f082a0f2c3c787a90e0d014e7f786cf00ba014c23b849b01ca052c0a681cd1fca07aa029c0ab11261b3c0d18fef112a15fc00a821b03be004c443889714a20e3c039806f0a0a03dc44780530ece054c8d0405381ba17e41c787a90f2241cc22a83f308ce10441de8053093501be0d18fef112a15fc00a86bb00de16aa039c1a30afe11ec00988870fca1f743c8875307e60ef425d905b212e2242037cfef112a0e3c037866d22d205240a68ff10956073428e8f7680df3fbc44a838f1ee214748b48149029a3fc40e640158346101c82e889480274224007889f0346224c18f801322ca22741c985df06c21d8c3fc885f08ce454a009c00f113e224c18f81f90366))) (q (q (ReplayFast.packedGroup 4 0x86c0fd40438006181a01dc003024500e610d82c880271bf4009403780061c32019c0031bd500c6001915e805f08cc009401d800635ea00dc0031b95005e0018d72801b000c6bc4009800635ba003c0031ae9001600784e508c6081a001c00302be001a001c003000a00240d8810109a2003401d804f086a44bc1db86e2801b000c00280090362040426883b30e45001e001800d000e006c002802d129610ec4c18068801b001c002800303620134080821909a2010c3914007800a000c6c0808d009a452410c80fd020e011c00e82851d85001600280070e52006c10680170696003200bc4dd00aa02ea006c00700420124002843b07d1001e0018007009e001421784350306002c016801707b204f4068802f1a5234f469b8d150ce62ebc23e800c805f002c01b8183027a00bc01883b7075e0f0c68040319a3634946978d11024a11f4204808a805f34cc1db8d20802f086411f8113008e02a2003c005005e005c0808006805f001400180170032086402e80db209a08fc16a802b801e026a00bc00300c60192002c009004201240018005009e057c07e40058012090c00480210092000c016894b043203f44c18f251e4639c41458047000a45240834009800608740ee4003812e005c0018435001600c400b8003086a00ac019802f0096) (ReplayFast.packedGroup 3 0xd400885db000a0cd4007401181b6004a007c82f008e0162002c001025220bc0e480db04ed000e094801901b6167a000c025000a000400183c3006600c41d5801a800b009400f800f105e06dc21a8ffd0009003e012801f002200dc012801f078600548a880450786036c00c82151fa206dc10c82ef00762cb401c80e1005e0f94007811b0355007e1a58185003d00de00c8219078601040fe4011806e007400884350232003201dc0190075010e021800c806f01441e18036808700741da80430786005a013c027026100562ac8014807708641b58369065a215c03a4011807600fa001c003002100a60018028808f)) (q (ReplayFast.packedGroup 2 0xc026802d0046007401e803e80070024002800f005a000c005800d002e0e9c003894d0376139a007c021004d001602180010032008401680df0045000e000839500a5000602e8003003208640af80008007025c000c82f0002002c00181af00b600a2001c001037a0dcc000882f037e0cbc0e480030412) (ReplayFast.packedGroup 0 0x82f805d000200ac00181bd0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25371 : (runProg 6 (evenMask 217) (s25371,get4 s25371 0) p25371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h26 h36 h68 h72 h76 h82 h88 h90 h100 h102 h104 h106 h112
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u102 Z2385 102) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s25371 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1093,Z5394,Z1093,Z1093⟩,⟨(R (R Z2027 u104 104) u111 111),Z6936,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3051 127),(R Z7318 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z259,Z4548,Z259,Z259⟩,⟨(R u26 Z1293 26),Z5751,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7052 u10 10) u82 82),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3214,(R Z7522 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z647 79),(R Z4857 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1492,(R (R Z6206 u82 82) u104 104),Z1492,Z1492⟩,⟨(R u113 Z2636 113),(R (R Z7138 u10 10) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3436,(R Z7668 u104 104),Z3436,Z3436⟩⟩,⟨⟨Z938,Z5057,Z938,Z938⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6579,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),(R Z7215 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3663,(R Z7822 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3974 u72 72) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1153,Z5448,Z1153,Z1153⟩,⟨(R u106 Z2115 106),(R Z6964 u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3096,Z7389,Z3096,Z3096⟩⟩,⟨⟨Z323,(R Z4751 u72 72),Z323,Z323⟩,⟨Z1369,Z5867,Z1369,Z1369⟩,⟨(R u49 Z2510 49),(R Z7081 u10 10),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),(R (R Z7549 u88 88) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,(R Z4903 u72 72),Z708,Z708⟩,⟨Z1515,Z6282,Z1515,Z1515⟩,⟨(R Z2694 u100 100),(R (R Z7156 u10 10) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3498,Z7694,Z3498,Z3498⟩⟩,⟨⟨Z971,Z5100,Z971,Z971⟩,⟨(R Z1815 u100 100),(R Z6643 u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2871,(R Z7236 u82 82),Z2871,Z2871⟩,Z3706⟩⟩,⟨⟨⟨Z88,(R Z4048 u72 72),Z88,Z88⟩,⟨Z1188,Z5500,Z1188,Z1188⟩,⟨(R (R u106 Z2185 106) u110 110),Z6993,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3118,Z7442,Z3118,Z3118⟩⟩,⟨⟨(R u65 Z440 65),(R Z4784 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1405 26),(R (R Z6102 u10 10) u82 82),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2538 113),(R Z7097 u10 10),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3271 63),Z7578,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4950 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1548 u90 90),(R (R Z6374 u88 88) u104 104),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2738 113),(R Z7172 u10 10),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3547,Z7730,Z3547,Z3547⟩⟩,⟨⟨Z1023,Z5193,Z1023,Z1023⟩,⟨Z1886,(R (R Z6887 u10 10) u88 88),Z1886,Z1886⟩,⟨(R u49 Z2917 49),(R Z7257 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3765⟩⟩,⟨⟨⟨Z194,Z4306,Z194,Z194⟩,⟨Z1205,Z5693,Z1205,Z1205⟩,⟨(R Z2238 u111 111),Z7036,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3165 127),(R Z7502 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4811 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6162 u10 10),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2572 113),(R Z7116 u10 10),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,Z7647,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z760 15),(R Z5004 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1628,(R Z6506 u104 104),Z1628,Z1628⟩,⟨(R u102 Z2782 102),(R Z7193 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3615,(R Z7777 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z1077,Z5326,Z1077,Z1077⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z6906 u82 82),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R Z2986 u42 42),(R (R Z7277 u82 82) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1110,Z5409,Z1110,Z1110⟩,⟨(R u36 Z2037 36),Z6943,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3062 127),(R Z7339 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z281,(R (R Z4734 u72 72) u76 76),Z281,Z281⟩,⟨(R u26 Z1301 26),Z5826,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2347 u111 111),(R Z7057 u10 10),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3224 u110 110),(R Z7529 u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4880 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,(R Z6222 u82 82),Z1497,Z1497⟩,⟨(R u36 Z2664 36),(R Z7142 u10 10),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3454,(R Z7672 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z948,Z5076,Z948,Z948⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6594,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u127 Z2840 127),(R Z7221 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3670,(R (R Z7829 u104 104) u110 110),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3988 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1168,Z5453,Z1168,Z1168⟩,⟨(R u106 Z2164 106),(R Z6975 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3101,(R Z7399 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z344 79),(R Z4756 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,(R Z6034 u82 82),Z1388,Z1388⟩,⟨(R u49 Z2519 49),(R (R Z7085 u10 10) u88 88),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3252 127),(R Z7558 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z718,(R Z4918 u76 76),Z718,Z718⟩,⟨(R u26 Z1519 26),Z6310,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2698 u100 100),(R Z7160 u10 10),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3506,Z7702,Z3506,Z3506⟩⟩,⟨⟨Z977,Z5135,Z977,Z977⟩,⟨(R u36 Z1821 36),(R Z6651 u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2878,(R (R Z7241 u82 82) u104 104),Z2878,Z2878⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4064 u76 76),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1192,Z5508,Z1192,Z1192⟩,⟨Z2189,(R Z7002 u104 104),Z2189,Z2189⟩,⟨Z3122,(R Z7454 u104 104),Z3122,Z3122⟩⟩,⟨⟨(R u65 Z452 65),(R Z4791 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1409 26),(R Z6118 u10 10),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2543 49),(R Z7104 u10 10),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7596,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4955 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1552 u90 90),(R (R Z6387 u88 88) u110 110),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2745 113),(R Z7179 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,Z7736,Z3572,Z3572⟩⟩,⟨⟨Z1051,Z5211,Z1051,Z1051⟩,⟨(R Z1896 u38 38),(R Z6891 u10 10),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2940 113),(R (R Z7261 u82 82) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4328,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,Z5727,Z1273,Z1273⟩,⟨(R u36 Z2250 36),(R (R Z7040 u10 10) u82 82),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3183,(R (R Z7508 u88 88) u110 110),Z3183,Z3183⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),(R Z4835 u72 72),(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨Z1468,(R Z6170 u82 82),Z1468,Z1468⟩,⟨Z2594,(R Z7120 u10 10),Z2594,Z2594⟩,⟨Z3375,Z7651,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z766 15),(R Z5010 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1644,(R Z6542 u104 104),Z1644,Z1644⟩,⟨(R u102 Z2791 102),(R Z7200 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3619,Z7786,Z3619,Z3619⟩⟩,⟨⟨Z1081,Z5350,Z1081,Z1081⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z6910 u82 82) u104 104),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨Z3002,(R (R Z7283 u82 82) u110 110),Z3002,Z3002⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5417,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2083,(R Z6948 u88 88),Z2083,Z2083⟩,⟨Z3073,Z7360,Z3073,Z3073⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4739 u72 72) u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1310 26),Z5831,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7066 u10 10),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u110 110),(R (R Z7535 u88 88) u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z686,(R Z4891 u72 72),Z686,Z686⟩,⟨Z1504,(R Z6231 u82 82),Z1504,Z1504⟩,⟨Z2669,(R Z7147 u10 10),Z2669,Z2669⟩,⟨Z3463,Z7680,Z3463,Z3463⟩⟩,⟨⟨Z952,Z5085,Z952,Z952⟩,⟨(R u36 Z1771 36),(R Z6603 u104 104),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u127 Z2849 127),(R Z7226 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3686,Z7836,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4006 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1179 u88 88),Z5461,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2171 106),Z6980,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3109,(R Z7409 u88 88),Z3109,Z3109⟩⟩,⟨⟨(R Z375 u4 4),(R Z4766 u72 72),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1393,Z6063,Z1393,Z1393⟩,⟨(R u113 Z2527 113),(R (R Z7089 u10 10) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R (R Z7562 u88 88) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4935 u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1530,(R Z6323 u104 104),Z1530,Z1530⟩,⟨(R u49 Z2706 49),(R Z7164 u10 10),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3519,(R Z7715 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z985,Z5145,Z985,Z985⟩,⟨(R u36 Z1829 36),Z6671,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2886,(R Z7246 u82 82),Z2886,Z2886⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4254,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1196,Z5606,Z1196,Z1196⟩,⟨Z2211,(R Z7016 u104 104),Z2211,Z2211⟩,⟨(R u63 Z3140 63),(R Z7473 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4798 u72 72),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1413,(R Z6131 u10 10),Z1413,Z1413⟩,⟨(R u49 Z2547 49),(R Z7108 u10 10),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3297 127),Z7633,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4964 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6414,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2764,(R Z7183 u82 82),Z2764,Z2764⟩,⟨Z3579,(R Z7749 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z1058,Z5266,Z1058,Z1058⟩,⟨(R u102 Z1901 102),(R Z6896 u10 10),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2952 113),(R (R Z7265 u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4366,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1282 u90 90),Z5738,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2265 u42 42) u48 48),(R (R Z7044 u10 10) u82 82),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3196,(R Z7512 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z590 u4 4),(R Z4843 u72 72),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1473,(R Z6186 u82 82),Z1473,Z1473⟩,⟨(R u113 Z2621 113),(R Z7125 u10 10),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,Z7655,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5033 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1656 u88 88),(R Z6555 u110 110),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u102 Z2795 102),(R (R Z7204 u82 82) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3637,(R Z7791 u110 110),Z3637,Z3637⟩⟩,⟨⟨Z1085,Z5361,Z1085,Z1085⟩,⟨Z1981,(R Z6916 u82 82),Z1981,Z1981⟩,⟨(R Z3013 u90 90),(R (R Z7287 u82 82) u110 110),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5440,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R Z2108 u42 42),(R Z6954 u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3092,(R Z7378 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z300,(R (R Z4746 u72 72) u76 76),Z300,Z300⟩,⟨Z1343,Z5854,Z1343,Z1343⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R Z7071 u10 10),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨(R u63 Z3237 63),(R (R Z7539 u88 88) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z695,(R Z4896 u72 72),Z695,Z695⟩,⟨Z1510,Z6250,Z1510,Z1510⟩,⟨Z2684,(R (R Z7152 u10 10) u104 104),Z2684,Z2684⟩,⟨Z3489,Z7687,Z3489,Z3489⟩⟩,⟨⟨Z966,Z5090,Z966,Z966⟩,⟨Z1810,(R Z6631 u104 104),Z1810,Z1810⟩,⟨Z2859,(R (R Z7231 u82 82) u104 104),Z2859,Z2859⟩,⟨Z3697,(R Z7850 u110 110),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4038 u72 72),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1184,Z5486,Z1184,Z1184⟩,⟨(R u106 Z2178 106),(R Z6985 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3113,Z7434,Z3113,Z3113⟩⟩,⟨⟨(R u1 Z424 1),(R Z4773 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1398 26),(R Z6075 u104 104),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2531 113),(R (R Z7093 u10 10) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),(R Z7566 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4941 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1540,(R Z6362 u88 88),Z1540,Z1540⟩,⟨(R u113 Z2727 113),(R (R Z7168 u10 10) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3538,Z7724,Z3538,Z3538⟩⟩,⟨⟨Z1005,Z5169,Z1005,Z1005⟩,⟨(R u36 (R Z1842 u4 4) 36),Z6687,(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7252 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3747⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z4301,(R (R (R u68 Z190 68) u72 72) u100 100),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨Z1200,Z5651,Z1200,Z1200⟩,⟨Z2223,(R Z7021 u104 104),Z2223,Z2223⟩,⟨(R u127 Z3154 127),(R Z7491 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4805 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1429,(R (R Z6143 u10 10) u104 104),Z1429,Z1429⟩,⟨(R u49 Z2551 49),(R Z7112 u10 10),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,Z7640,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),(R Z4988 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6454,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2777 u38 38),(R (R Z7188 u82 82) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3594,Z7760,Z3594,Z3594⟩⟩,⟨⟨Z1072,Z5315,Z1072,Z1072⟩,⟨(R u102 Z1957 102),(R Z6900 u10 10),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2958 113),(R (R Z7273 u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4542,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,Z5744,Z1287,Z1287⟩,⟨(R u112 (R u106 Z2280 106) 112),(R (R Z7048 u10 10) u82 82),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3201,(R (R Z7518 u88 88) u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z622 15),(R Z4851 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,(R Z6195 u82 82),Z1481,Z1481⟩,⟨(R u113 Z2632 113),(R (R Z7130 u10 10) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,Z7659,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5048 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6567,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2799 102),(R (R Z7210 u82 82) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3644,Z7796,Z3644,Z3644⟩⟩,⟨⟨Z1089,Z5370,Z1089,Z1089⟩,⟨Z2003,Z6930,Z2003,Z2003⟩,⟨(R u63 Z3037 63),(R Z7292 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1094,Z5395,Z1094,Z1094⟩,⟨(R (R Z2028 u104 104) u111 111),Z6937,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3056 127),Z7333,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z261,Z4550,Z261,Z261⟩,⟨(R u26 Z1295 26),Z5752,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z7054 u10 10) u88 88),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3216,(R (R Z7524 u88 88) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z648 79),(R Z4858 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1494,(R (R Z6207 u82 82) u104 104),Z1494,Z1494⟩,⟨Z2645,(R Z7139 u10 10),Z2645,Z2645⟩,⟨Z3437,(R (R Z7669 u104 104) u110 110),Z3437,Z3437⟩⟩,⟨⟨Z939,Z5070,Z939,Z939⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6583,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),(R Z7216 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,(R Z7824 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3975 u72 72) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1154,Z5449,Z1154,Z1154⟩,⟨(R u106 Z2116 106),Z6969,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3097,Z7391,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z340 79),(R Z4752 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,Z5872,Z1370,Z1370⟩,⟨(R u49 Z2511 49),(R (R Z7082 u10 10) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R (R Z7550 u88 88) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z709,(R Z4905 u76 76),Z709,Z709⟩,⟨Z1516,Z6286,Z1516,Z1516⟩,⟨Z2695,(R (R Z7157 u10 10) u104 104),Z2695,Z2695⟩,⟨Z3500,Z7695,Z3500,Z3500⟩⟩,⟨⟨Z972,Z5101,Z972,Z972⟩,⟨Z1817,(R Z6646 u104 104),Z1817,Z1817⟩,⟨Z2872,(R Z7237 u82 82),Z2872,Z2872⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4058 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1189,Z5501,Z1189,Z1189⟩,⟨(R u106 Z2186 106),(R Z6994 u104 104),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3119,Z7444,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z441 65),(R Z4786 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1406 26),(R Z6106 u10 10),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2540 113),(R Z7098 u10 10),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),Z7586,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4951 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1549 u90 90),(R (R Z6375 u88 88) u104 104),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2739 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3563,Z7731,Z3563,Z3563⟩⟩,⟨⟨Z1044,Z5197,Z1044,Z1044⟩,⟨(R Z1892 u38 38),(R Z6888 u10 10),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2920 49),(R (R Z7258 u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4308,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,Z5695,Z1235,Z1235⟩,⟨(R Z2240 u111 111),(R (R Z7037 u10 10) u82 82),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3166 127),(R Z7503 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4812 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6163 u10 10),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2573 113),(R Z7117 u10 10),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3326,(R Z7648 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z761 15),(R Z5006 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1629,Z6534,Z1629,Z1629⟩,⟨Z2783,(R (R Z7195 u82 82) u104 104),Z2783,Z2783⟩,⟨Z3616,(R Z7779 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z1078,Z5341,Z1078,Z1078⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6907 u82 82),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2992,(R Z7278 u82 82),Z2992,Z2992⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1111,Z5410,Z1111,Z1111⟩,⟨Z2040,Z6944,Z2040,Z2040⟩,⟨(R u127 Z3063 127),Z7340,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4735 u72 72) u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1303 26),Z5827,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2358,(R (R Z7061 u10 10) u104 104),Z2358,Z2358⟩,⟨Z3225,(R Z7530 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z660 79),(R Z4881 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,(R Z6226 u82 82),Z1499,Z1499⟩,⟨Z2665,(R Z7143 u10 10),Z2665,Z2665⟩,⟨Z3456,Z7673,Z3456,Z3456⟩⟩,⟨⟨Z949,Z5077,Z949,Z949⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6595,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u127 Z2841 127),(R Z7222 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3680,(R Z7830 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3990 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1171,Z5456,Z1171,Z1171⟩,⟨(R u106 Z2165 106),Z6977,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3105,(R Z7400 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z346 79),(R Z4757 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,Z6038,Z1389,Z1389⟩,⟨(R u49 Z2524 49),(R (R Z7086 u10 10) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R Z7559 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4921 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1520,Z6311,Z1520,Z1520⟩,⟨(R Z2699 u100 100),(R Z7161 u10 10),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3512,Z7703,Z3512,Z3512⟩⟩,⟨⟨Z979,Z5137,Z979,Z979⟩,⟨(R u36 Z1823 36),Z6655,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2880,(R Z7243 u82 82),Z2880,Z2880⟩,Z3724⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4080 u76 76),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1193,Z5602,Z1193,Z1193⟩,⟨Z2191,Z7006,Z2191,Z2191⟩,⟨Z3123,Z7459,Z3123,Z3123⟩⟩,⟨⟨Z455,(R Z4793 u72 72),Z455,Z455⟩,⟨(R u26 Z1410 26),(R Z6122 u10 10),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2544 49),(R Z7105 u10 10),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3294 127),Z7604,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4958 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6394 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2750,(R Z7180 u82 82),Z2750,Z2750⟩,⟨Z3574,Z7738,Z3574,Z3574⟩⟩,⟨⟨Z1052,Z5219,Z1052,Z1052⟩,⟨Z1897,(R Z6892 u10 10),Z1897,Z1897⟩,⟨(R u113 Z2943 113),(R Z7262 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4360,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1274,Z5729,Z1274,Z1274⟩,⟨(R u36 Z2251 36),(R (R Z7041 u10 10) u82 82),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3189,(R Z7509 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R (R Z587 u4 4) u10 10),(R Z4836 u72 72),(R (R Z587 u4 4) u10 10),(R (R Z587 u4 4) u10 10)⟩,⟨Z1469,(R Z6174 u82 82),Z1469,Z1469⟩,⟨(R u49 Z2597 49),(R (R Z7121 u10 10) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,Z7652,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z787 79),(R Z5011 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1645,(R Z6543 u104 104),Z1645,Z1645⟩,⟨Z2792,(R Z7201 u82 82),Z2792,Z2792⟩,⟨Z3620,(R Z7787 u110 110),Z3620,Z3620⟩⟩,⟨⟨Z1082,Z5351,Z1082,Z1082⟩,⟨Z1977,(R Z6912 u82 82),Z1977,Z1977⟩,⟨(R u106 Z3003 106),(R Z7284 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5432,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2104 u42 42),(R Z6949 u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3085,(R Z7363 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4740 u72 72) u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u26 (R Z1311 u10 10) 26),Z5835,(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7067 u10 10),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u110 110),(R Z7536 u88 88),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z691,(R Z4892 u72 72),Z691,Z691⟩,⟨(R u26 Z1505 26),Z6234,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2678,(R (R Z7148 u10 10) u110 110),Z2678,Z2678⟩,⟨Z3465,Z7681,Z3465,Z3465⟩⟩,⟨⟨Z960,Z5086,Z960,Z960⟩,⟨(R u36 Z1772 36),Z6611,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u127 Z2850 127),(R Z7227 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3688,(R Z7845 u110 110),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4008 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1180 u88 88),Z5462,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2172 106),Z6982,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3110,Z7424,Z3110,Z3110⟩⟩,⟨⟨(R Z378 u4 4),(R Z4767 u72 72),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1394,Z6066,Z1394,Z1394⟩,⟨(R u113 Z2528 113),(R (R Z7090 u10 10) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R (R Z7563 u88 88) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4936 u76 76),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1534,Z6342,Z1534,Z1534⟩,⟨(R u49 Z2707 49),(R Z7165 u10 10),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R Z7716 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z988,Z5146,Z988,Z988⟩,⟨(R u36 Z1830 36),(R Z6675 u110 110),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2896,(R Z7247 u82 82),Z2896,Z2896⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4256,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1197,Z5607,Z1197,Z1197⟩,⟨Z2214,(R Z7017 u104 104),Z2214,Z2214⟩,⟨(R u127 Z3151 127),Z7482,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,(R Z4800 u72 72),Z512,Z512⟩,⟨Z1414,(R Z6135 u10 10),Z1414,Z1414⟩,⟨(R u49 Z2548 49),(R Z7109 u10 10),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7634,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4965 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6422 u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2774 u38 38),(R (R Z7184 u82 82) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3589,(R Z7751 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z1063,Z5267,Z1063,Z1063⟩,⟨(R u102 Z1906 102),(R (R Z6897 u10 10) u110 110),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2953 113),(R Z7267 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4368,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),Z5740,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R (R Z7045 u10 10) u82 82),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3197,(R Z7513 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),(R Z4846 u72 72),(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨Z1478,(R Z6187 u82 82),Z1478,Z1478⟩,⟨(R u113 Z2622 113),(R Z7126 u10 10),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3394,(R Z7656 u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5035 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1657 u88 88),Z6559,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u102 Z2796 102),(R (R Z7205 u82 82) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3639,(R Z7793 u110 110),Z3639,Z3639⟩⟩,⟨⟨Z1086,Z5362,Z1086,Z1086⟩,⟨Z1998,Z6921,Z1998,Z1998⟩,⟨Z3018,(R (R Z7288 u82 82) u110 110),Z3018,Z3018⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,Z5441,Z1129,Z1129⟩,⟨(R u106 Z2110 106),(R Z6956 u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3093,(R Z7380 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4748 u72 72) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1362,Z5855,Z1362,Z1362⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R (R Z7075 u10 10) u104 104),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨(R u63 Z3239 63),(R (R Z7546 u88 88) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z702,(R Z4897 u72 72),Z702,Z702⟩,⟨(R u26 Z1511 26),Z6262,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2686,(R (R Z7153 u10 10) u104 104),Z2686,Z2686⟩,⟨Z3491,Z7688,Z3491,Z3491⟩⟩,⟨⟨Z967,Z5091,Z967,Z967⟩,⟨(R Z1812 u100 100),(R Z6635 u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2863,(R Z7233 u82 82),Z2863,Z2863⟩,⟨Z3699,Z7852,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4040 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1185,Z5496,Z1185,Z1185⟩,⟨(R u106 Z2182 106),Z6987,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3114,Z7435,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z426 1),(R Z4776 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,Z6083,Z1400,Z1400⟩,⟨(R u113 Z2532 113),(R (R Z7094 u10 10) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),Z7567,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4944 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1541,(R Z6363 u88 88),Z1541,Z1541⟩,⟨(R u113 Z2731 113),(R (R Z7169 u10 10) u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3540,Z7725,Z3540,Z3540⟩⟩,⟨⟨(R u68 Z1006 68),Z5171,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u36 (R Z1843 u4 4) 36),(R Z6699 u110 110),(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7254 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3749⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z4302,(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1201,Z5660,Z1201,Z1201⟩,⟨Z2224,Z7029,Z2224,Z2224⟩,⟨(R u127 Z3162 127),(R (R Z7494 u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4807 u72 72),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1438,(R Z6147 u10 10),Z1438,Z1438⟩,⟨(R u113 Z2568 113),(R Z7113 u10 10),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,Z7642,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),(R Z4989 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1606,(R Z6467 u104 104),Z1606,Z1606⟩,⟨(R Z2778 u38 38),(R Z7190 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3595,Z7767,Z3595,Z3595⟩⟩,⟨⟨Z1074,Z5316,Z1074,Z1074⟩,⟨(R u102 Z1960 102),(R Z6902 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2961,(R (R (R Z7274 u82 82) u104 104) u110 110),Z2961,Z2961⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4543,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1289 26),Z5745,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2295,(R (R (R Z7049 u10 10) u82 82) u110 110),Z2295,Z2295⟩,⟨Z3208,(R Z7519 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z634 15),(R Z4853 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1482,(R Z6197 u82 82),Z1482,Z1482⟩,⟨(R u113 Z2633 113),(R Z7134 u10 10),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,(R Z7660 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5054 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6570,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2801,(R (R Z7212 u82 82) u88 88),Z2801,Z2801⟩,⟨Z3652,(R Z7802 u104 104),Z3652,Z3652⟩⟩,⟨⟨Z1090,Z5371,Z1090,Z1090⟩,⟨Z2016,(R Z6932 u88 88),Z2016,Z2016⟩,⟨(R u127 Z3045 127),Z7297,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1095,Z5405,Z1095,Z1095⟩,⟨(R Z2029 u111 111),(R Z6939 u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3057 127),(R Z7336 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4552,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1297 26),Z5823,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7055 u10 10),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3218,(R Z7526 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z656 79),(R Z4877 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1495,(R Z6214 u82 82),Z1495,Z1495⟩,⟨Z2647,(R Z7140 u10 10),Z2647,Z2647⟩,⟨Z3439,(R Z7670 u104 104),Z3439,Z3439⟩⟩,⟨⟨Z940,Z5073,Z940,Z940⟩,⟨Z1712,(R Z6587 u110 110),Z1712,Z1712⟩,⟨(R u127 Z2834 127),(R Z7218 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3666,(R Z7826 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3976 u72 72) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,Z5451,Z1155,Z1155⟩,⟨Z2121,Z6972,Z2121,Z2121⟩,⟨Z3099,Z7395,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z341 79),(R Z4753 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,(R Z6030 u10 10),Z1371,Z1371⟩,⟨(R u49 Z2514 49),(R (R Z7083 u10 10) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z711,(R Z4906 u76 76),Z711,Z711⟩,⟨(R u26 Z1517 26),Z6290,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2696 u100 100),(R Z7158 u10 10),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3501,Z7696,Z3501,Z3501⟩⟩,⟨⟨Z974,Z5124,Z974,Z974⟩,⟨(R u36 Z1819 36),(R Z6647 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2874,(R Z7238 u82 82),Z2874,Z2874⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4060 u76 76),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1190,Z5506,Z1190,Z1190⟩,⟨(R (R u106 Z2187 106) u110 110),Z6998,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3120,Z7445,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z446 65),(R Z4787 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1407 26),(R Z6110 u10 10),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2541,(R (R Z7100 u10 10) u104 104),Z2541,Z2541⟩,⟨(R u127 Z3291 127),Z7587,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4953 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1550,(R Z6383 u88 88),Z1550,Z1550⟩,⟨(R u113 Z2743 113),(R Z7176 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3564,Z7732,Z3564,Z3564⟩⟩,⟨⟨Z1046,Z5205,Z1046,Z1046⟩,⟨(R Z1893 u38 38),(R Z6889 u10 10),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2921 49),(R Z7259 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4318,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1236 26),Z5706,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2241 u111 111),(R (R Z7038 u10 10) u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3177,(R (R Z7505 u88 88) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R Z4827 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6166 u10 10),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2575 113),(R Z7118 u10 10),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3328,Z7649,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z763 15),(R Z5007 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1630,Z6535,Z1630,Z1630⟩,⟨(R u102 Z2787 102),(R Z7197 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3617,(R Z7780 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z1079,Z5346,Z1079,Z1079⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z6908 u82 82),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u106 Z2994 106),(R (R Z7279 u82 82) u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1112,Z5415,Z1112,Z1112⟩,⟨(R u36 Z2049 36),Z6945,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3068,(R Z7355 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4736 u72 72) u76 76),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u26 Z1306 26),Z5829,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R Z7063 u10 10),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨(R Z3226 u110 110),(R (R Z7532 u88 88) u104 104),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z671,(R Z4882 u72 72),Z671,Z671⟩,⟨Z1500,(R Z6227 u82 82),Z1500,Z1500⟩,⟨(R u36 Z2666 36),(R Z7144 u10 10),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3458,(R Z7678 u110 110),Z3458,Z3458⟩⟩,⟨⟨Z950,Z5080,Z950,Z950⟩,⟨Z1765,Z6599,Z1765,Z1765⟩,⟨(R u127 Z2846 127),(R (R Z7223 u82 82) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3683,(R Z7831 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z35,(R Z3992 u72 72),Z35,Z35⟩,⟨(R Z1176 u88 88),Z5458,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2166 106),(R Z6978 u110 110),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3107,(R (R Z7404 u88 88) u104 104),Z3107,Z3107⟩⟩,⟨⟨Z356,(R Z4762 u72 72),Z356,Z356⟩,⟨Z1390,Z6042,Z1390,Z1390⟩,⟨(R u113 Z2525 113),(R (R Z7087 u10 10) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),(R Z7560 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4926 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1528,Z6314,Z1528,Z1528⟩,⟨Z2700,(R Z7162 u10 10),Z2700,Z2700⟩,⟨Z3515,Z7704,Z3515,Z3515⟩⟩,⟨⟨Z981,Z5140,Z981,Z981⟩,⟨(R u36 Z1824 36),Z6663,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2883,(R (R Z7244 u82 82) u110 110),Z2883,Z2883⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1194,Z5603,Z1194,Z1194⟩,⟨Z2192,Z7007,Z2192,Z2192⟩,⟨(R u63 Z3127 63),Z7460,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4796 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1411,(R Z6126 u10 10),Z1411,Z1411⟩,⟨(R u49 Z2545 49),(R Z7106 u10 10),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),(R Z7617 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4960 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6399 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2753,(R (R Z7181 u82 82) u104 104),Z2753,Z2753⟩,⟨Z3575,Z7740,Z3575,Z3575⟩⟩,⟨⟨Z1053,Z5260,Z1053,Z1053⟩,⟨(R u102 Z1899 102),(R (R Z6894 u10 10) u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2946 113),(R Z7263 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4362,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1277,Z5730,Z1277,Z1277⟩,⟨Z2252,(R (R Z7042 u10 10) u82 82),Z2252,Z2252⟩,⟨Z3194,(R Z7510 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R Z588 u10 10),(R Z4837 u72 72),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1470,(R (R Z6178 u82 82) u88 88),Z1470,Z1470⟩,⟨(R u49 Z2598 49),(R Z7122 u10 10),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R Z7653 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5030 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1653 u88 88),Z6547,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u102 Z2793 102),(R (R Z7202 u82 82) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3632,Z7788,Z3632,Z3632⟩⟩,⟨⟨Z1083,Z5352,Z1083,Z1083⟩,⟨Z1978,(R Z6914 u82 82),Z1978,Z1978⟩,⟨(R u106 Z3005 106),(R Z7285 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5435,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2105 u42 42),(R Z6950 u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,Z7369,Z3086,Z3086⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4743 u72 72) u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u26 (R Z1314 u10 10) 26),Z5836,(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7068 u10 10) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7537 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4893 u72 72),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u26 Z1506 26),Z6242,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2680,(R Z7149 u10 10),Z2680,Z2680⟩,⟨Z3467,(R Z7683 u110 110),Z3467,Z3467⟩⟩,⟨⟨Z964,Z5087,Z964,Z964⟩,⟨Z1791,Z6627,Z1791,Z1791⟩,⟨(R u127 Z2852 127),(R Z7228 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3690,Z7848,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4028 u72 72),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1181,Z5463,Z1181,Z1181⟩,⟨(R u106 Z2176 106),Z6983,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3111,(R Z7427 u104 104),Z3111,Z3111⟩⟩,⟨⟨Z406,(R Z4768 u72 72),Z406,Z406⟩,⟨(R u26 Z1395 26),Z6070,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2529 113),(R (R (R Z7091 u10 10) u88 88) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7564 u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4937 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1535,(R Z6355 u88 88),Z1535,Z1535⟩,⟨(R u49 Z2717 49),(R Z7166 u10 10),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3525,(R Z7717 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R Z995 u4 4),Z5147,(R Z995 u4 4),(R Z995 u4 4)⟩,⟨(R u36 Z1832 36),Z6679,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2907 u88 88),(R Z7248 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3745⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u76 76),Z4270,(R (R (R u68 Z188 68) u72 72) u76 76),(R (R (R u68 Z188 68) u72 72) u76 76)⟩,⟨Z1198,Z5640,Z1198,Z1198⟩,⟨Z2215,(R Z7019 u104 104),Z2215,Z2215⟩,⟨(R u127 Z3152 127),Z7486,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4801 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1425,(R Z6139 u10 10),Z1425,Z1425⟩,⟨(R u49 Z2549 49),(R Z7110 u10 10),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3299 127),(R Z7636 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4980 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6438,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2775,(R Z7185 u82 82),Z2775,Z2775⟩,⟨Z3591,(R Z7752 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z1070,Z5311,Z1070,Z1070⟩,⟨Z1923,(R Z6898 u10 10),Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R Z7270 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4426,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),Z5741,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2271 106),(R (R (R Z7046 u10 10) u82 82) u104 104),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3199,(R (R Z7515 u88 88) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z618,(R Z4847 u72 72),Z618,Z618⟩,⟨Z1479,(R Z6190 u82 82),Z1479,Z1479⟩,⟨(R u113 Z2623 113),(R Z7127 u10 10),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,Z7657,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5042 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6563,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2797,(R (R Z7206 u82 82) u88 88),Z2797,Z2797⟩,⟨Z3641,Z7794,Z3641,Z3641⟩⟩,⟨⟨Z1087,Z5365,Z1087,Z1087⟩,⟨Z2001,(R Z6925 u104 104),Z2001,Z2001⟩,⟨(R u63 Z3024 63),(R Z7290 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1130,Z5442,Z1130,Z1130⟩,⟨(R u106 Z2112 106),(R Z6957 u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3094,(R Z7381 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4749 u72 72) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,Z5856,Z1364,Z1364⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R Z7077 u10 10),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨(R u63 Z3241 63),(R (R Z7547 u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z703,(R Z4901 u72 72),Z703,Z703⟩,⟨(R u26 Z1512 26),(R Z6267 u104 104),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2688,(R (R (R Z7154 u10 10) u104 104) u110 110),Z2688,Z2688⟩,⟨Z3495,(R Z7690 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z969,Z5096,Z969,Z969⟩,⟨(R Z1813 u100 100),(R (R Z6638 u104 104) u110 110),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2866,(R (R Z7234 u82 82) u110 110),Z2866,Z2866⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4044 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1186,Z5497,Z1186,Z1186⟩,⟨(R (R u106 Z2183 106) u110 110),Z6989,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3116,(R Z7437 u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z434 65),(R Z4781 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z6090,Z1401,Z1401⟩,⟨(R u113 Z2534 113),(R Z7095 u10 10),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R Z7571 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4946 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1542,(R Z6366 u88 88),Z1542,Z1542⟩,⟨(R u113 Z2732 113),(R Z7170 u10 10),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3542,Z7726,Z3542,Z3542⟩⟩,⟨⟨(R u68 Z1016 68),Z5178,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z6711,Z1871,Z1871⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7255 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3756⟩⟩,⟨⟨⟨(R (R (R (R u68 Z192 68) u72 72) u76 76) u100 100),Z4303,(R (R (R (R u68 Z192 68) u72 72) u76 76) u100 100),(R (R (R (R u68 Z192 68) u72 72) u76 76) u100 100)⟩,⟨Z1202,Z5661,Z1202,Z1202⟩,⟨(R Z2236 u111 111),Z7030,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3163 127),(R Z7499 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4808 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6151 u10 10),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2569 113),(R (R Z7114 u10 10) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,Z7643,Z3319,Z3319⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4991 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1617,Z6482,Z1617,Z1617⟩,⟨(R Z2779 u38 38),(R Z7191 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3613,Z7768,Z3613,Z3613⟩⟩,⟨⟨Z1075,Z5324,Z1075,Z1075⟩,⟨(R u102 Z1969 102),(R (R Z6903 u82 82) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2965,(R (R Z7275 u82 82) u104 104),Z2965,Z2965⟩,Z3826⟩⟩,⟨⟨⟨Z244,Z4544,Z244,Z244⟩,⟨(R u26 Z1290 26),Z5746,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2300,(R (R Z7050 u10 10) u82 82),Z2300,Z2300⟩,⟨Z3210,(R Z7520 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z645 79),(R Z4854 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,(R Z6198 u82 82),Z1490,Z1490⟩,⟨(R u113 Z2634 113),(R Z7136 u10 10),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3433,Z7662,Z3433,Z3433⟩⟩,⟨⟨Z887,(R Z5055 u76 76),Z887,Z887⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6574 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2806,(R (R Z7213 u82 82) u88 88),Z2806,Z2806⟩,⟨Z3654,Z7811,Z3654,Z3654⟩⟩,⟨⟨Z1091,Z5372,Z1091,Z1091⟩,⟨(R (R Z2024 u104 104) u111 111),Z6934,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z3049 127),(R Z7308 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1096,Z5406,Z1096,Z1096⟩,⟨(R u36 Z2036 36),Z6941,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3061 127),Z7338,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4733 u72 72) u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1299 26),Z5825,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7056 u10 10),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3221,(R Z7528 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z657 79),(R Z4878 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1496,(R Z6215 u82 82),Z1496,Z1496⟩,⟨(R u36 Z2655 36),(R (R Z7141 u10 10) u110 110),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3452,(R Z7671 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z941,Z5075,Z941,Z941⟩,⟨(R (R Z1737 u38 38) u42 42),Z6591,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2837 127),(R (R Z7220 u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3668,(R (R Z7828 u104 104) u110 110),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3986 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1167,Z5452,Z1167,Z1167⟩,⟨Z2135,Z6973,Z2135,Z2135⟩,⟨Z3100,Z7397,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z343 79),(R Z4755 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,(R Z6031 u10 10),Z1382,Z1382⟩,⟨(R u49 Z2518 49),(R (R Z7084 u10 10) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),(R (R Z7557 u88 88) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z714,(R Z4910 u76 76),Z714,Z714⟩,⟨(R u26 Z1518 26),(R Z6294 u88 88),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2697 u100 100),(R (R Z7159 u10 10) u110 110),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3505,(R Z7698 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z975,Z5127,Z975,Z975⟩,⟨(R u36 Z1820 36),(R Z6650 u104 104),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2875,(R Z7239 u82 82),Z2875,Z2875⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4062 u76 76),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1191,Z5507,Z1191,Z1191⟩,⟨(R (R u106 Z2188 106) u110 110),Z6999,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3121,Z7451,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z449 65),(R Z4788 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1408 26),(R (R Z6114 u10 10) u88 88),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2542 49),(R Z7102 u10 10),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R Z7590 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4954 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1551 u90 90),(R (R Z6386 u88 88) u110 110),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2744 113),(R Z7177 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3566,(R Z7734 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z1048,Z5206,Z1048,Z1048⟩,⟨(R Z1894 u38 38),(R Z6890 u10 10),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2932 49),(R Z7260 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4326,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1242 26),Z5726,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2242,(R (R (R Z7039 u10 10) u82 82) u88 88),Z2242,Z2242⟩,⟨Z3182,(R Z7507 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z557 79),(R Z4832 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R Z6167 u10 10),Z1447,Z1447⟩,⟨(R Z2593 u82 82),(R Z7119 u10 10),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3372,Z7650,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z764 15),(R Z5009 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1631,Z6539,Z1631,Z1631⟩,⟨(R u102 Z2789 102),(R Z7199 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3618,(R Z7781 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z1080,Z5349,Z1080,Z1080⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6909 u82 82),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u106 Z2997 106),(R Z7281 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1122,Z5416,Z1122,Z1122⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6947 u88 88),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3071,Z7359,Z3071,Z3071⟩⟩,⟨⟨Z290,(R (R Z4738 u72 72) u76 76),Z290,Z290⟩,⟨(R u26 (R Z1309 u10 10) 26),Z5830,(R u26 (R Z1309 u10 10) 26),(R u26 (R Z1309 u10 10) 26)⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R Z7064 u10 10) u110 110),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨(R Z3227 u110 110),(R Z7534 u88 88),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z680,(R Z4889 u72 72),Z680,Z680⟩,⟨(R u26 Z1501 26),(R Z6230 u82 82),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u36 Z2667 36),(R (R Z7145 u10 10) u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3460,Z7679,Z3460,Z3460⟩⟩,⟨⟨Z951,Z5082,Z951,Z951⟩,⟨(R u36 Z1770 36),(R Z6602 u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2847 127),(R Z7225 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3684,(R Z7832 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3998 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1177 u88 88),Z5459,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2170 106),Z6979,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3108,(R Z7406 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z369,(R Z4765 u72 72),Z369,Z369⟩,⟨Z1392,(R Z6046 u88 88),Z1392,Z1392⟩,⟨(R u113 Z2526 113),(R (R (R Z7088 u10 10) u88 88) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R (R Z7561 u88 88) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4934 u76 76),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1529,(R Z6322 u104 104),Z1529,Z1529⟩,⟨(R u49 Z2705 49),(R (R Z7163 u10 10) u110 110),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3517,(R Z7713 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z983,Z5142,Z983,Z983⟩,⟨(R u36 Z1826 36),Z6667,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2884,(R Z7245 u82 82),Z2884,Z2884⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1195,Z5605,Z1195,Z1195⟩,⟨Z2193,Z7008,Z2193,Z2193⟩,⟨(R u63 Z3128 63),(R Z7471 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4797 u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1412,(R Z6130 u10 10),Z1412,Z1412⟩,⟨(R u49 Z2546 49),(R Z7107 u10 10),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7631,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4963 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6410,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2755,(R Z7182 u82 82),Z2755,Z2755⟩,⟨Z3578,(R Z7741 u104 104),Z3578,Z3578⟩⟩,⟨⟨Z1057,Z5265,Z1057,Z1057⟩,⟨(R u102 Z1900 102),(R Z6895 u10 10),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2947 113),(R Z7264 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4364,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1280,Z5731,Z1280,Z1280⟩,⟨(R u36 Z2262 36),(R (R Z7043 u10 10) u82 82),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3195,(R Z7511 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R (R Z589 u4 4) u10 10),(R Z4838 u72 72),(R (R Z589 u4 4) u10 10),(R (R Z589 u4 4) u10 10)⟩,⟨Z1471,(R Z6182 u82 82),Z1471,Z1471⟩,⟨(R u49 Z2610 49),(R (R Z7124 u10 10) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3384,Z7654,Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5031 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1654 u88 88),Z6551,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2794,(R (R Z7203 u82 82) u88 88),Z2794,Z2794⟩,⟨Z3635,Z7790,Z3635,Z3635⟩⟩,⟨⟨Z1084,Z5360,Z1084,Z1084⟩,⟨Z1980,(R Z6915 u82 82),Z1980,Z1980⟩,⟨(R u106 Z3008 106),(R Z7286 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1126 u88 88),Z5437,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2107 u42 42),(R (R Z6952 u88 88) u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3087,(R Z7377 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4745 u72 72) u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1341,Z5837,Z1341,Z1341⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R Z7069 u10 10),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨(R u63 Z3235 63),(R Z7538 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4895 u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u26 Z1507 26),Z6246,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2682,(R Z7151 u10 10),Z2682,Z2682⟩,⟨Z3488,Z7686,Z3488,Z3488⟩⟩,⟨⟨Z965,Z5089,Z965,Z965⟩,⟨Z1808,(R Z6630 u104 104),Z1808,Z1808⟩,⟨Z2855,(R Z7229 u82 82),Z2855,Z2855⟩,⟨Z3694,(R Z7849 u110 110),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4030 u72 72),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1183,Z5485,Z1183,Z1183⟩,⟨(R u106 Z2177 106),Z6984,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3112,Z7431,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z423 1),(R Z4769 u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1397 26),(R Z6074 u104 104),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2530 113),(R (R Z7092 u10 10) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R Z7565 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),(R Z4939 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1536,(R Z6358 u88 88),Z1536,Z1536⟩,⟨(R u49 Z2719 49),(R (R Z7167 u10 10) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,(R Z7723 u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u68 Z1004 68),Z5167,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u36 Z1835 36),Z6683,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7250 u82 82) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3746⟩⟩,⟨⟨⟨(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100),Z4272,(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100),(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100)⟩,⟨Z1199,Z5650,Z1199,Z1199⟩,⟨Z2217,(R Z7020 u104 104),Z2217,Z2217⟩,⟨(R u127 Z3153 127),(R Z7490 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4802 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1427,(R (R Z6142 u10 10) u104 104),Z1427,Z1427⟩,⟨(R u49 Z2550 49),(R (R Z7111 u10 10) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7639 u110 110),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4986 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6451,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2776 u38 38),(R Z7186 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3593,(R Z7753 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z1071,Z5314,Z1071,Z1071⟩,⟨(R u102 Z1956 102),(R Z6899 u10 10),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2956 113),(R (R Z7272 u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4541,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),Z5742,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u112 Z2274 112),(R (R Z7047 u10 10) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3200,(R Z7517 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z621 15),(R Z4848 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,(R Z6194 u82 82),Z1480,Z1480⟩,⟨(R u113 Z2624 113),(R Z7128 u10 10),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,Z7658,Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5044 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6566,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2798 102),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3642,Z7795,Z3642,Z3642⟩⟩,⟨⟨Z1088,Z5367,Z1088,Z1088⟩,⟨Z2002,Z6929,Z2002,Z2002⟩,⟨(R u63 Z3025 63),(R Z7291 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3973 u72 72) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,Z5443,Z1135,Z1135⟩,⟨(R u106 Z2113 106),(R Z6958 u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3095,(R Z7382 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4750 u72 72) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,Z5866,Z1366,Z1366⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z7080 u10 10),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3242 63),(R (R (R Z7548 u88 88) u104 104) u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z705,(R Z4902 u72 72),Z705,Z705⟩,⟨(R u26 Z1513 26),Z6275,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2691,(R (R Z7155 u10 10) u104 104),Z2691,Z2691⟩,⟨Z3496,Z7692,Z3496,Z3496⟩⟩,⟨⟨Z970,Z5099,Z970,Z970⟩,⟨(R Z1814 u100 100),(R (R Z6639 u104 104) u110 110),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2869,(R Z7235 u82 82),Z2869,Z2869⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4046 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1187,Z5498,Z1187,Z1187⟩,⟨(R (R u106 Z2184 106) u110 110),Z6990,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3117,Z7441,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z437 65),(R Z4783 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,Z6099,Z1404,Z1404⟩,⟨(R u113 Z2537 113),(R Z7096 u10 10),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),Z7577,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4949 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1547 u90 90),(R Z6370 u88 88),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2733 113),(R Z7171 u10 10),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3546,(R Z7727 u110 110),Z3546,Z3546⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z5191,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1885,(R (R Z6884 u10 10) u82 82),Z1885,Z1885⟩,⟨Z2912,(R Z7256 u82 82),Z2912,Z2912⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R (R u68 Z193 68) u72 72) u76 76) u100 100),Z4304,(R (R (R (R u68 Z193 68) u72 72) u76 76) u100 100),(R (R (R (R u68 Z193 68) u72 72) u76 76) u100 100)⟩,⟨Z1204,Z5662,Z1204,Z1204⟩,⟨(R Z2237 u111 111),Z7034,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3164 127),(R Z7501 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4810 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1442 u90 90),(R Z6158 u10 10),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2570 113),(R Z7115 u10 10),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,(R Z7645 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z759 15),(R Z4999 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1627,Z6490,Z1627,Z1627⟩,⟨Z2781,(R Z7192 u82 82),Z2781,Z2781⟩,⟨Z3614,Z7775,Z3614,Z3614⟩⟩,⟨⟨Z1076,Z5325,Z1076,Z1076⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z6905 u82 82),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u26 Z2978 26),(R (R Z7276 u82 82) u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3828⟩⟩,⟨⟨⟨Z247,Z4546,Z247,Z247⟩,⟨(R u26 Z1292 26),Z5750,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2319,(R (R Z7051 u10 10) u82 82),Z2319,Z2319⟩,⟨Z3212,(R Z7521 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z646 79),(R Z4856 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1491,(R Z6199 u82 82),Z1491,Z1491⟩,⟨(R u113 Z2635 113),(R Z7137 u10 10),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,(R Z7667 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z917,(R Z5056 u76 76),Z917,Z917⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6575 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),(R (R Z7214 u82 82) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3661,(R Z7812 u110 110),Z3661,Z3661⟩⟩,⟨⟨Z1092,Z5392,Z1092,Z1092⟩,⟨(R (R Z2025 u104 104) u111 111),Z6935,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3050 127),(R Z7317 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25371 ok25371)
