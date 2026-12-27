import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s19092 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102265050841116) (lf 57349) (lf 57349)) (node (lf 8781505959233624260750) (lf 1004423677276291154) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826911) (lf 8117540285406610391122) (lf 1826911) (lf 1826911)) (lf 3162443)) (node (node (lf 1206973497100812292) (lf 138552827412566) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9224227824150620029082) (lf 118757188632612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040714415) (lf 864780748316999696)) (node (node (lf 14429905047) (lf 972882532000006152) (lf 14429905047) (lf 14429905047)) (node (lf 1630405) (lf 5369102372) (lf 1630405) (lf 1630405)) (lf 68727329366077) (lf 1008913531129298998)) (node (node (lf 1826959) (lf 1098983323579875366) (lf 1826959) (lf 1826959)) (node (lf 6241853509) (lf 972888576092618800) (lf 6241853509) (lf 6241853509)) (lf 3244301) (lf 113259361976336))) (node (node (node (lf 1335443) (lf 8264979100320919928860) (lf 1335443) (lf 1335443)) (node (lf 1089973376418857106) (lf 6789032397843495747592) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1153045214564942040) (lf 3539291)) (node (node (lf 5301739535) (lf 9298023799943902789678) (lf 5301739535) (lf 5301739535)) (node (lf 139101174472891) (lf 846774596413128754) (lf 139101174472891) (lf 139101174472891)) (lf 16309182643) (lf 107214597963800)) (node (node (lf 14698127515) (lf 1099000914021089292) (lf 14698127515) (lf 14698127515)) (node (lf 13893197963) (lf 107757508788260) (lf 13893197963) (lf 13893197963)) (lf 9445872513899808129212) (lf 1008913531800387648)) (node (node (lf 15100813457) (lf 1004406082942500914) (lf 15100813457) (lf 15100813457)) (node (lf 9076798001593970114710) (lf 9002839868166017318962) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490077) (lf 837748703044780048))) (node (node (node (lf 2617319431) (lf 9298167905236374257692) (lf 2617319431) (lf 2617319431)) (node (lf 65424633258023) (lf 9002812823478508863496) (lf 65424633258023) (lf 65424633258023)) (lf 7315693605) (lf 3375473)) (node (node (lf 44531361882121) (lf 8265069192104676802624) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564847) (lf 882808890990297148) (lf 1564847) (lf 1564847)) (lf 2023669) (lf 878307490923020316)) (node (node (lf 103914386186389) (lf 115461539922002) (lf 103914386186389) (lf 103914386186389)) (node (lf 129757137682572) (lf 7969876236634862157862) (lf 129757137682572) (lf 129757137682572)) (lf 2056431) (lf 1008923977362178134)) (node (node (lf 95668720124038) (lf 1099000917242314812) (lf 95668720124038) (lf 95668720124038)) (node (lf 104576584825608357357895706) (lf 7969840217733447778360) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162411) (lf 1134986279256981520))) (node (node (node (lf 1188963496839159812) (lf 117660227125306) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1405158271937331224) (lf 1062926485121531916) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 16846250155) (lf 3359103)) (node (node (lf 14161436819) (lf 1135020364117442638) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 118757188632656) (lf 680003) (lf 680003)) (lf 1153056760913395896) (lf 14631067738)) (node (node (lf 221207) (lf 122608163455012) (lf 221207) (lf 221207)) (node (lf 1728595) (lf 1062950674377408560) (lf 1728595) (lf 1728595)) (lf 17249050849) (lf 1008885487810838544)) (node (node (lf 15839084684) (lf 1099000917913403462) (lf 15839084684) (lf 15839084684)) (node (lf 68725718605853) (lf 7969903274725300846660) (lf 68725718605853) (lf 68725718605853)) (lf 3375425) (lf 16912449560)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119857237147676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62126769446929) (lf 990910671653404760) (lf 62126769446929) (lf 62126769446929)) (lf 778319) (lf 3359055)) (node (node (lf 86321394720907) (lf 15033303136) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362575931) (lf 97866467393584) (lf 4362575931) (lf 4362575931)) (lf 13577380161132323242064) (lf 963859940119330832)) (node (node (lf 10330573028833030774806) (lf 1099000913752653832) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1777861) (lf 828760191729549348) (lf 1777861) (lf 1777861)) (lf 114852565098911132447113276) (lf 927843788759089210)) (node (node (lf 4362346525) (lf 1099000916034355242) (lf 4362346525) (lf 4362346525)) (node (lf 1531287651155116114) (lf 120952453726256) (lf 1531287651155116114) (lf 1531287651155116114)) (lf 3408145) (lf 9664593936))) (node (node (node (lf 2483101701) (lf 7896071240443822080028) (lf 2483101701) (lf 2483101701)) (node (lf 7852204083) (lf 828743704423890952) (lf 7852204083) (lf 7852204083)) (lf 1153045214564909216) (lf 3408225)) (node (node (lf 11745239183) (lf 1135002771931398190) (lf 11745239183) (lf 11745239183)) (node (lf 12953559197) (lf 972875385979732018) (lf 12953559197) (lf 12953559197)) (lf 8389566565) (lf 117658683621400)) (node (node (lf 14698373275) (lf 122606687780902) (lf 14698373275) (lf 14698373275)) (node (lf 14832722117) (lf 972888576092618788) (lf 14832722117) (lf 14832722117)) (lf 1056887) (lf 963883580894396494)) (node (node (lf 319523) (lf 1004421476105519154) (lf 319523) (lf 319523)) (node (lf 53332287348761) (lf 882803388868755506) (lf 53332287348761) (lf 53332287348761)) (lf 3440927) (lf 8043645186436697161744))) (node (node (node (lf 10134560903) (lf 105564793733166) (lf 10134560903) (lf 10134560903)) (node (lf 101717107859607) (lf 7969876220142187741192) (lf 101717107859607) (lf 101717107859607)) (lf 7986798663) (lf 3506545)) (node (node (lf 79724190736521) (lf 8265123235300205346880) (lf 79724190736521) (lf 79724190736521)) (node (lf 96718788228421268288241696) (lf 972880883537870908) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2023609) (lf 981891931620196380)) (node (node (lf 121506840682645) (lf 120959098060892) (lf 121506840682645) (lf 121506840682645)) (node (lf 100949364644900102929465358) (lf 882798990822244394) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023647) (lf 119857707090010)) (node (node (lf 10994736881380117200906) (lf 945863680263340100) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410684874907) (lf 7969876246530466807864) (lf 120410684874907) (lf 120410684874907)) (lf 3359023) (lf 864776894657298456))) (node (node (node (lf 2885787659) (lf 113262583201856) (lf 2885787659) (lf 2885787659)) (node (lf 33539064487979) (lf 7969822179145682452492) (lf 33539064487979) (lf 33539064487979)) (lf 68727060930661) (lf 3539327)) (node (node (lf 10470203538) (lf 9298167937122211463254) (lf 10470203538) (lf 10470203538)) (node (lf 1728707) (lf 990907376675291218) (lf 1728707) (lf 1728707)) (lf 8389615675) (lf 1335408)) (node (node (lf 1319063) (lf 115461539381284) (lf 1319063) (lf 1319063)) (node (lf 133605361344659) (lf 972880879511109680) (lf 133605361344659) (lf 133605361344659)) (lf 17248821441) (lf 6420169578360718196752)) (node (node (lf 26941189349415) (lf 1098989367538212938) (lf 26941189349415) (lf 26941189349415)) (node (lf 8389369885) (lf 7969939303522319876164) (lf 8389369885) (lf 8389369885)) (lf 3506497) (lf 864793387331960856)))) (node (node (node (node (lf 1335429) (lf 7084333436405832597532) (lf 1335429) (lf 1335429)) (node (lf 7718002739) (lf 1098997064119607384) (lf 7718002739) (lf 7718002739)) (lf 1827023) (lf 3391829)) (node (node (lf 9731940485) (lf 819750797209681966) (lf 9731940485) (lf 9731940485)) (node (lf 8389107771) (lf 108861583835184) (lf 8389107771) (lf 8389107771)) (lf 16577896691) (lf 1008895936393117712)) (node (node (lf 1946378259) (lf 1004403881369075724) (lf 1946378259) (lf 1946378259)) (node (lf 118760544960648) (lf 1098976173398310948) (lf 118760544960648) (lf 118760544960648)) (lf 141304224719069) (lf 981891933633462330)) (node (node (lf 6509830169) (lf 103360468844592) (lf 6509830169) (lf 6509830169)) (node (lf 65426780905495) (lf 990910671452045360) (lf 65426780905495) (lf 65426780905495)) (lf 3375385) (lf 7084333429808762830864))) (node (node (node (lf 4630814725) (lf 8043708243428550230044) (lf 4630814725) (lf 4630814725)) (node (lf 4094107685) (lf 74770012209160) (lf 4094107685) (lf 4094107685)) (lf 106994141370981130044981282) (lf 3514795)) (node (node (lf 11745222791) (lf 8265105215404137693238) (lf 11745222791) (lf 11745222791)) (node (lf 1135012671898730652) (lf 891813891221798968) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 2023543) (lf 10939662360)) (node (node (lf 51131384569869) (lf 105015709696056) (lf 51131384569869) (lf 51131384569869)) (node (lf 14832722061) (lf 972892974139195428) (lf 14832722061) (lf 14832722061)) (lf 974959) (lf 1008919577168183374)) (node (node (lf 1466531) (lf 1004418177973239864) (lf 1466531) (lf 1466531)) (node (lf 1777879) (lf 9002920932959310135346) (lf 1777879) (lf 1777879)) (lf 3178789) (lf 7896134284241535614992))) (node (node (node (lf 11208417415) (lf 123156980039726) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 81373256351756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7181262891) (lf 3187075)) (node (node (lf 87970662170760) (lf 9298167925027583557696) (lf 87970662170760) (lf 87970662170760)) (node (lf 869299194305118368) (lf 945863683820109892) (lf 869299194305118368) (lf 869299194305118368)) (lf 17248985273) (lf 11678277678)) (node (node (lf 121508719730829) (lf 134155385077876) (lf 121508719730829) (lf 121508719730829)) (node (lf 1071978770998050958) (lf 97861903990832) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 9445859000902036996286) (lf 702640708586242064)) (node (node (lf 15772115115) (lf 1004423676336767044) (lf 15772115115) (lf 15772115115)) (node (lf 9224371956933029609626) (lf 990893079265935416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424567) (lf 12214255640))) (node (node (node (lf 9597722763) (lf 12885819456) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558541550665770) (lf 1062926485121794060) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 2072813) (lf 878287698908119056)) (node (node (lf 1237015) (lf 12819005535) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 1098997066267263064) (lf 1630279) (lf 1630279)) (lf 16980599003) (lf 878307492130979886)) (node (node (lf 1269911) (lf 120959097602084) (lf 1269911) (lf 1269911)) (node (lf 1089990970752647314) (lf 972885277557686320) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3293443) (lf 7600761199080276983824)) (node (node (lf 96218744414351) (lf 120952655151184) (lf 96218744414351) (lf 96218744414351)) (node (lf 16980353243) (lf 8707836088069808390212) (lf 16980353243) (lf 16980353243)) (lf 3195205) (lf 113257214492696)))) (node (node (node (node (lf 1335431) (lf 6863008536317934354460) (lf 1335431) (lf 1335431)) (node (lf 133603213598867) (lf 1099000919389798492) (lf 133603213598867) (lf 133603213598867)) (lf 106389051217826615441096736) (lf 3359067)) (node (node (lf 1155205) (lf 7896071250339426730030) (lf 1155205) (lf 1155205)) (node (lf 68723839311901) (lf 120956211920944) (lf 68723839311901) (lf 68723839311901)) (lf 16577880275) (lf 1134996725959720976)) (node (node (lf 6107389979) (lf 972882532268441612) (lf 6107389979) (lf 6107389979)) (node (lf 12175328513094792527882) (lf 1098979471933243428) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 139104664395965) (lf 1135014320964337722)) (node (node (lf 10805813393) (lf 122610311200816) (lf 10805813393) (lf 10805813393)) (node (lf 9076798002144061571270) (lf 1098999263142838320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375389) (lf 9297942718657935556624))) (node (node (node (lf 13221601413) (lf 963856089681149980) (lf 13221601413) (lf 13221601413)) (node (lf 1387172460931514418) (lf 74772159791112) (lf 1387172460931514418) (lf 1387172460931514418)) (lf 1990819) (lf 3178861)) (node (node (lf 1187857) (lf 864793390553235514) (lf 1187857) (lf 1187857)) (node (lf 516143) (lf 972878684514615352) (lf 516143) (lf 516143)) (lf 2023607) (lf 13087506460)) (node (node (lf 85837127663781805736280076) (lf 122608164175932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15906611341) (lf 846767993437683750) (lf 15906611341) (lf 15906611341)) (lf 2105583) (lf 1135020366734786638)) (node (node (lf 10847144907794593103878) (lf 1004411581171810364) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51133398212635) (lf 9003001997752602951730) (lf 51133398212635) (lf 51133398212635)) (lf 3309861) (lf 8265123208911926280208))) (node (node (node (lf 13745036271621) (lf 113261912113206) (lf 13745036271621) (lf 13745036271621)) (node (lf 4362543159) (lf 801717702841729036) (lf 4362543159) (lf 4362543159)) (lf 15906726059) (lf 3416479)) (node (node (lf 12013707411) (lf 8265123242996786741326) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620231119008) (lf 1098986071150985284) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 2105561) (lf 12483584058)) (node (node (lf 8117414157133615890572) (lf 122607492284452) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 53331750412305) (lf 846777889042399280) (lf 53331750412305) (lf 53331750412305)) (lf 8657969249) (lf 864770297587499024)) (node (node (lf 15906201741) (lf 108858027147334) (lf 15906201741) (lf 15906201741)) (node (lf 68725987057755) (lf 1098981670956695612) (lf 68725987057755) (lf 68725987057755)) (lf 3391803) (lf 14362001432))) (node (node (node (lf 11476885643) (lf 13825343566) (lf 11476885643) (lf 11476885643)) (node (lf 103916399648923) (lf 103364025614372) (lf 103916399648923) (lf 103916399648923)) (lf 7584210991) (lf 819744752043212816)) (node (node (lf 12282159251) (lf 1004403881100640264) (lf 12282159251) (lf 12282159251)) (node (lf 13893165191) (lf 972870983906312228) (lf 13893165191) (lf 13893165191)) (lf 16846250203) (lf 878307492667850806)) (node (node (lf 1237135) (lf 134155384815652) (lf 1237135) (lf 1237135)) (node (lf 7852466259) (lf 108857020432432) (lf 7852466259) (lf 7852466259)) (lf 3227913) (lf 95667175669776)) (node (node (lf 855780147877691534) (lf 134155384815696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101304989) (lf 972892974139195472) (lf 15101304989) (lf 15101304989)) (lf 3162439) (lf 1135026961187029016))))) (node (node (node (node (node (lf 90117) (lf 105563585773596) (lf 90117) (lf 90117)) (node (lf 35737416622097) (lf 1098993765584724050) (lf 35737416622097) (lf 35737416622097)) (node (lf 794719) (lf 9002984000946279481426) (lf 794719) (lf 794719)) (lf 3195211)) (node (node (lf 1206980094371930122) (lf 123159932829786) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 9224227824150619963546) (lf 134150351650852) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 131407344681134) (lf 878307490117713936)) (node (node (lf 48932092846089) (lf 972852292678778888) (lf 48932092846089) (lf 48932092846089)) (node (lf 13356277897) (lf 118753161773092) (lf 13356277897) (lf 13356277897)) (lf 114852675792889672658419804) (lf 100066497790006)) (node (node (lf 8191210140627507527822) (lf 882810541734133802) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7852499033) (lf 1062960569982206000) (lf 7852499033) (lf 7852499033)) (lf 3293453) (lf 117657408552976))) (node (node (node (lf 1597587) (lf 837755300114546716) (lf 1597587) (lf 1597587)) (node (lf 8929061901273685835922) (lf 7231754255613330292744) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1013431976714764448) (lf 3277149)) (node (node (lf 5301985295) (lf 8265069182209072152622) (lf 5301985295) (lf 5301985295)) (node (lf 12685107357) (lf 882803393432158258) (lf 12685107357) (lf 12685107357)) (lf 9224480056519836713138) (lf 107214866432024)) (node (node (lf 12550627475) (lf 12819005476) (lf 12550627475) (lf 12550627475)) (node (lf 15772377291) (lf 945863679390810148) (lf 15772377291) (lf 15772377291)) (lf 9335178535360133824700) (lf 105564055928896)) (node (node (lf 15101075617) (lf 882810542271004722) (lf 15101075617) (lf 15101075617)) (node (lf 1777753) (lf 846774591849726002) (lf 1777753) (lf 1777753)) (lf 3522845) (lf 9297996761853464100880))) (node (node (node (lf 4764803079) (lf 1134992876326748188) (lf 4764803079) (lf 4764803079)) (node (lf 65424633258007) (lf 828737103596027912) (lf 65424633258007) (lf 65424633258007)) (lf 7852564549) (lf 3408241)) (node (node (lf 44533509398541) (lf 927847083871420480) (lf 44533509398541) (lf 44533509398541)) (node (lf 1581121) (lf 909830488754569276) (lf 1581121) (lf 1581121)) (lf 16577896665) (lf 927831143905607708)) (node (node (lf 121506572230805) (lf 122609640570962) (lf 121506572230805) (lf 121506572230805)) (node (lf 1062970471896088716) (lf 801734195516145706) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 2056415) (lf 117658683834454)) (node (node (lf 100066766635142) (lf 891820491177246788) (lf 100066766635142) (lf 100066766635142)) (node (lf 121510733439179) (lf 8117414170323392626744) (lf 121510733439179) (lf 121510733439179)) (lf 3195179) (lf 10469212184))) (node (node (node (lf 9731907719) (lf 123157785346106) (lf 9731907719) (lf 9731907719)) (node (lf 12953526455) (lf 1098955282677366796) (lf 12953526455) (lf 12953526455)) (lf 15772246187) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 8265123247394833252438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1614019) (lf 120956211920976) (lf 1614019) (lf 1614019)) (lf 2056315) (lf 14630469699)) (node (node (lf 778267) (lf 107764957872164) (lf 778267) (lf 778267)) (node (lf 6107619411) (lf 1098979471933243440) (lf 6107619411) (lf 6107619411)) (lf 17249050817) (lf 79172353589264)) (node (node (lf 129754989936780) (lf 111057050402890) (lf 129754989936780) (lf 129754989936780)) (node (lf 8389402717) (lf 972885277557784644) (lf 8389402717) (lf 8389402717)) (lf 3408193) (lf 864786790262095896)))) (node (node (node (node (lf 1106053) (lf 123155772080156) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 1004423677678944344) (lf 1466419) (lf 1466419)) (lf 1843423) (lf 3457359)) (node (node (lf 9731940491) (lf 138553498501216) (lf 9731940491) (lf 9731940491)) (node (lf 35738222026781) (lf 101165002326064) (lf 35738222026781) (lf 35738222026781)) (lf 111225898279995991998988336) (lf 963877532305375248)) (node (node (lf 10330573028832560988168) (lf 105013293711372) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 14564237449) (lf 846774590507466788) (lf 14564237449) (lf 14564237449)) (lf 114852675792886373586534460) (lf 927848738104918074)) (node (node (lf 6509830173) (lf 105015306240048) (lf 6509830173) (lf 6509830173)) (node (lf 1531287651155116100) (lf 129749620490288) (lf 1531287651155116100) (lf 1531287651155116100)) (lf 3457297) (lf 138548129792016))) (node (node (node (lf 4630585349) (lf 8265006121918684200988) (lf 4630585349) (lf 4630585349)) (node (lf 4094058533) (lf 846758102933405704) (lf 4094058533) (lf 4094058533)) (lf 843877) (lf 3440993)) (node (node (lf 13892722831) (lf 8264979114614571089974) (lf 13892722831) (lf 13892722831)) (node (lf 16980123837) (lf 1098976175546335282) (lf 16980123837) (lf 16980123837)) (lf 1024117) (lf 117660831105048)) (node (node (lf 8043618171440365453450) (lf 12819005488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15906463941) (lf 118753162035236) (lf 15906463941) (lf 15906463941)) (lf 1056863) (lf 963883583041880142)) (node (node (lf 352291) (lf 1099000916571226162) (lf 352291) (lf 352291)) (node (lf 6510288921) (lf 7969876243231931924530) (lf 6510288921) (lf 6510288921)) (lf 3473695) (lf 8265006115321614434320))) (node (node (node (lf 11208302727) (lf 113261375242286) (lf 11208302727) (lf 11208302727)) (node (lf 100617327796375) (lf 972852292208951304) (lf 100617327796375) (lf 100617327796375)) (lf 6912794663) (lf 3539313)) (node (node (lf 88520417976457) (lf 981890279399964736) (lf 88520417976457) (lf 88520417976457)) (node (lf 96718788228421268288176160) (lf 1062952876085444668) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16577667257) (lf 1008913529384468508)) (node (node (lf 103914386137229) (lf 122610311659612) (lf 103914386137229) (lf 103914386137229)) (node (lf 100949364644900102929432590) (lf 7969876238833885413418) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2023615) (lf 1135026963804553306)) (node (node (lf 12550791339) (lf 972885278027612228) (lf 12550791339) (lf 12550791339)) (node (lf 9224371956933029675210) (lf 7969885253729721565240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457327) (lf 1008892084880637976))) (node (node (node (lf 5033271307) (lf 117660629778496) (lf 5033271307) (lf 5033271307)) (node (lf 32439015923739) (lf 882782498147827724) (lf 32439015923739) (lf 32439015923739)) (lf 1639371844329750628) (lf 117658683621443)) (node (node (lf 10000416900) (lf 1135024762163953750) (lf 10000416900) (lf 10000416900)) (node (lf 1613893) (lf 1098993767732379730) (lf 1613893) (lf 1613893)) (lf 8255135803) (lf 1597552)) (node (node (lf 1319055) (lf 122609640030244) (lf 1319055) (lf 1319055)) (node (lf 1089990970954113218) (lf 1062952873400696880) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3162371) (lf 6715317483540607893520)) (node (node (lf 61026049810471) (lf 115455096930384) (lf 61026049810471) (lf 61026049810471)) (node (lf 12839492374438441861148) (lf 8117513256112264724548) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3522881) (lf 1008911876090232856)))) (node (node (node (node (lf 1597573) (lf 8264925057125391384604) (lf 1597573) (lf 1597573)) (node (lf 102816619585683) (lf 1099000919121363032) (lf 102816619585683) (lf 102816619585683)) (lf 1843297) (lf 3424597)) (node (node (lf 10537279629) (lf 7084387489496965791790) (lf 10537279629) (lf 10537279629)) (node (lf 68723570860061) (lf 9932767280) (lf 68723570860061) (lf 68723570860061)) (lf 16846332147) (lf 1008913528579162128)) (node (node (lf 3959660571) (lf 882810539720867852) (lf 3959660571) (lf 3959660571)) (node (lf 1663051) (lf 846777889042399268) (lf 1663051) (lf 1663051)) (lf 141304224719037) (lf 1008913531397734458)) (node (node (lf 4362346513) (lf 107764957872176) (lf 4362346513) (lf 4362346513)) (node (lf 103366625961301253300994070) (lf 1062968266563715120) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3424537) (lf 7895990169053459496976))) (node (node (node (lf 9463472261) (lf 8265069172313467502620) (lf 9463472261) (lf 9463472261)) (node (lf 7852236857) (lf 972852292208590856) (lf 7852236857) (lf 7852236857)) (lf 1990891) (lf 3539297)) (node (node (lf 13892706439) (lf 963870383332311094) (lf 13892706439) (lf 13892706439)) (node (lf 532543) (lf 909828289731313720) (lf 532543) (lf 532543)) (lf 7986667575) (lf 13087146008)) (node (node (lf 10478020867438799962124) (lf 101165002645560) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15906611397) (lf 990910671452045348) (lf 15906611397) (lf 15906611397)) (lf 115457138689183988937637950) (lf 1008919579315667022)) (node (node (lf 1315106069256880132) (lf 1062972119954849848) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1843417) (lf 972875381953134642) (lf 1843417) (lf 1843417)) (lf 3195173) (lf 9298086833846011674640))) (node (node (node (lf 13356032135) (lf 11677859886) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 972858892768444428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040960235) (lf 3219847)) (node (node (lf 87970662154376) (lf 1135012667536048192) (lf 87970662154376) (lf 87970662154376)) (node (lf 1153027620231151800) (lf 972885281584382020) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 2007257) (lf 13087653934)) (node (node (lf 8117288054694580748428) (lf 105014500835364) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1071978770998018190) (lf 972875381952888880) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8658067569) (lf 9663873040)) (node (node (lf 8633913991695749628042) (lf 1062957277017636932) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956382669815962) (lf 1098979471933440056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522871) (lf 12482723864))) (node (node (node (lf 10403029131) (lf 138551351017536) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124558541550665754) (lf 9932505124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1957999) (lf 10939924496)) (node (node (lf 3691192343) (lf 860264503768612872) (lf 3691192343) (lf 3691192343)) (node (lf 12027664488512300269574) (lf 1098999265290518620) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16980598971) (lf 107214061568046)) (node (node (lf 1269903) (lf 122610311200804) (lf 1269903) (lf 1269903)) (node (lf 8929206034056095482002) (lf 990899676335603760) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3318163) (lf 8264843985735028801552)) (node (node (lf 131403384971431) (lf 122610311200848) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832853149) (lf 9002983993249698086980) (lf 14832853149) (lf 14832853149)) (lf 3227973) (lf 1008923970718318616)))) (node (node (node (node (lf 1597575) (lf 7084369465202851627036) (lf 1597575) (lf 1597575)) (node (lf 837769598262853778) (lf 1099008059235991647) (lf 837769598262853778) (lf 837769598262853778)) (lf 106390194929471084095537184) (lf 3391835)) (node (node (lf 1286285) (lf 8043645202929371578414) (lf 1286285) (lf 1286285)) (node (lf 8389107741) (lf 129752305074224) (lf 8389107741) (lf 8389107741)) (lf 16577880243) (lf 1135014318145765392)) (node (node (lf 10537361555) (lf 972854491702034444) (lf 10537361555) (lf 10537361555)) (node (lf 12175328519691862294538) (lf 103359462211620) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 139104127525053) (lf 927848738507571264)) (node (node (lf 12953329821) (lf 134153237332016) (lf 12953329821) (lf 12953329821)) (node (lf 8191327264458147414166) (lf 1099008059235991600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3391773) (lf 7084369458605781860368))) (node (node (node (lf 13221666949) (lf 8265123215508996046876) (lf 13221666949) (lf 13221666949)) (node (lf 1387172460931514404) (lf 972852292208689160) (lf 1387172460931514404) (lf 1387172460931514404)) (lf 133056612024482) (lf 3244397)) (node (node (lf 26939175854093) (lf 963872582355566650) (lf 26939175854093) (lf 26939175854093)) (node (lf 1581247) (lf 990893083024130104) (lf 1581247) (lf 1581247)) (lf 16577880279) (lf 819744752848519196)) (node (node (lf 10478164998020038606860) (lf 107764958527556) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 129757137682628) (lf 91264834207782) (lf 129757137682628) (lf 129757137682628)) (lf 2105567) (lf 1135020368882270286)) (node (node (lf 100617059360903) (lf 1004418178241675324) (lf 100617059360903) (lf 100617059360903)) (node (lf 104576584825608357357961290) (lf 9003074055346641010738) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326245) (lf 9298140877041540218896))) (node (node (node (lf 1188959098322862084) (lf 123157516910646) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3825655833) (lf 828739301008605196) (lf 3825655833) (lf 3825655833)) (lf 16040943819) (lf 3441021)) (node (node (lf 14161191059) (lf 9298140911126400680014) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 1098987170662613062) (lf 565315) (lf 565315)) (lf 2105529) (lf 13087752250)) (node (node (lf 270363) (lf 105015708942372) (lf 270363) (lf 270363)) (node (lf 62127843434513) (lf 101160438923312) (lf 62127843434513) (lf 62127843434513)) (lf 8657969217) (lf 927820693310210064)) (node (node (lf 15906349197) (lf 972886383981690950) (lf 15906349197) (lf 15906349197)) (node (lf 53332555816989) (lf 9002983988851651575868) (lf 53332555816989) (lf 53332555816989)) (lf 3440955) (lf 14630469656))) (node (node (node (lf 13624500363) (lf 119861129461846) (lf 13624500363) (lf 13624500363)) (node (lf 138001394393267) (lf 107762072191012) (lf 138001394393267) (lf 138001394393267)) (lf 7449731119) (lf 878301992559493136)) (node (node (lf 14429642899) (lf 882810539452432392) (lf 14429642899) (lf 14429642899)) (node (lf 14430036103) (lf 97859890708516) (lf 14430036103) (lf 14430036103)) (lf 16846250171) (lf 927841589735833654)) (node (node (lf 1564823) (lf 860285396503117862) (lf 1564823) (lf 1564823)) (node (lf 6241804357) (lf 972886377069330480) (lf 6241804357) (lf 6241804357)) (lf 3293449) (lf 100065222246416)) (node (node (lf 1071961176664260774) (lf 972892981051457618) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 139103322218653) (lf 990910671452045392) (lf 139103322218653) (lf 139103322218653)) (lf 3211591) (lf 123152819290136))))) (node (node (node (node (node (lf 286725) (lf 113260167282716) (lf 286725) (lf 286725)) (node (lf 62126769446959) (lf 1099000918718709842) (lf 62126769446959) (lf 62126769446959)) (node (lf 778331) (lf 9003002015344788996178) (lf 778331) (lf 778331)) (lf 3244363)) (node (node (lf 1206980094170578948) (lf 14630649946) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9224227823600260169882) (lf 91269397610534) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 70926084186161) (lf 927831143100301328)) (node (node (lf 10330428900450345598984) (lf 1004423672310235144) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1777863) (lf 129749620228132) (lf 1777863) (lf 1777863)) (lf 114852675792889672658288700) (lf 1135007172595253302)) (node (node (lf 2214830105) (lf 972882534281707562) (lf 2214830105) (lf 2214830105)) (node (lf 7852466245) (lf 115454224498736) (lf 7852466245) (lf 7852466245)) (lf 3326221) (lf 119856431841296))) (node (node (node (lf 7158066364012550996100) (lf 9297996768450533867548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094107699) (lf 7969624018563054534664) (lf 4094107699) (lf 4094107699)) (lf 9445746397716005191840) (lf 3318163)) (node (node (lf 9731956875) (lf 963865985285799982) (lf 9731956875) (lf 9731956875)) (node (lf 16980091067) (lf 97866467639346) (lf 16980091067) (lf 16980091067)) (lf 2007157) (lf 107215269134360)) (node (node (lf 14698111123) (lf 14966489124) (lf 14698111123) (lf 14698111123)) (node (lf 15772246155) (lf 972885277557686308) (lf 15772246155) (lf 15772246155)) (lf 9445872510601273245884) (lf 107215269527616)) (node (node (lf 1008911880453062800) (lf 97862910869554) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6510288983) (lf 7969840214434912895026) (lf 6510288983) (lf 6510288983)) (lf 3359007) (lf 7600923328666862616592))) (node (node (node (lf 4765048839) (lf 100067235512366) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855638) (lf 7969822176946659196936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852564517) (lf 3457393)) (node (node (lf 44533509398537) (lf 8265105220901695832128) (lf 44533509398537) (lf 44533509398537)) (node (lf 35738222010417) (lf 103364025778236) (lf 35738222010417) (lf 35738222010417)) (lf 16577896633) (lf 963859940924637212)) (node (node (lf 88521223348365) (lf 118760074805336) (lf 88521223348365) (lf 88521223348365)) (node (lf 129757137633420) (lf 846770192460939306) (lf 129757137633420) (lf 129757137633420)) (lf 2056383) (lf 1135024764781297750)) (node (node (lf 1400875) (lf 909834889686761540) (lf 1400875) (lf 1400875)) (node (lf 121510733439131) (lf 9002857885863061717048) (lf 121510733439131) (lf 121510733439131)) (lf 3309867) (lf 783712100156669976))) (node (node (node (lf 9731907717) (lf 12483166266) (lf 9731907717) (lf 9731907717)) (node (lf 12886417590) (lf 9002812825677532119052) (lf 12886417590) (lf 12886417590)) (lf 9224444023324234301610) (lf 3408255)) (node (node (lf 85771907383428) (lf 9298140915524447191126) (lf 85771907383428) (lf 85771907383428)) (node (lf 1630403) (lf 134150351650896) (lf 1630403) (lf 1630403)) (lf 8389615723) (lf 15033720928)) (node (node (lf 86441664369572614215221262) (lf 122608700391460) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133605361377491) (lf 882808885621522480) (lf 133605361377491) (lf 133605361377491)) (lf 2105569) (lf 1134986279256260624)) (node (node (lf 15839232140) (lf 972888583004946506) (lf 15839232140) (lf 15839232140)) (node (lf 6510321693) (lf 1062957271447371844) (lf 6510321693) (lf 6510321693)) (lf 3440961) (lf 95665028186136)))) (node (node (node (node (lf 1138821) (lf 10469900316) (lf 1138821) (lf 1138821)) (node (lf 3959873587) (lf 1062968272133914712) (lf 3959873587) (lf 3959873587)) (lf 1827035) (lf 3490127)) (node (node (lf 10537246859) (lf 16912449648) (lf 10537246859) (lf 10537246859)) (node (lf 68723839311931) (lf 103364025614384) (lf 68723839311931) (lf 68723839311931)) (lf 13577380161132323012656) (lf 981874338628845584)) (node (node (lf 10330573028833030774792) (lf 105012755988492) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1613961) (lf 97861903990820) (lf 1613961) (lf 1613961)) (lf 139105067245789) (lf 963872585778118714)) (node (node (lf 2214797329) (lf 105015708942384) (lf 2214797329) (lf 2214797329)) (node (lf 48934106587207) (lf 134148203872304) (lf 48934106587207) (lf 48934106587207)) (lf 3490065) (lf 6715398548333900709904))) (node (node (node (lf 2483134469) (lf 864776897878818844) (lf 2483134469) (lf 2483134469)) (node (lf 7852236851) (lf 81372987916296) (lf 7852236851) (lf 7852236851)) (lf 876645) (lf 3473761)) (node (node (lf 11745222795) (lf 8265006136212335362102) (lf 11745222795) (lf 11745222795)) (node (lf 139101174472861) (lf 846777894948012088) (lf 139101174472861) (lf 139101174472861)) (lf 16980549875) (lf 119859854393368)) (node (node (lf 1286173) (lf 105015307042866) (lf 1286173) (lf 1286173)) (node (lf 13624713357) (lf 120952453726244) (lf 13624713357) (lf 13624713357)) (lf 1007735) (lf 981897979403911246)) (node (node (lf 1368227) (lf 1004406083345154104) (lf 1368227) (lf 1368227)) (node (lf 15101272279) (lf 9002893911361545863218) (lf 15101272279) (lf 15101272279)) (lf 3490079) (lf 864770300809052176))) (node (node (node (lf 11208351879) (lf 117659421818926) (lf 11208351879) (lf 11208351879)) (node (lf 7010591510958326464662) (lf 828743704692326412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315742795) (lf 3252619)) (node (node (lf 79724123619464) (lf 9298140903429819285568) (lf 79724123619464) (lf 79724123619464)) (node (lf 96718788228421268019740704) (lf 1098981673104474172) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 2105589) (lf 1134996726765027356)) (node (node (lf 121506572181645) (lf 134153237594228) (lf 121506572181645) (lf 121506572181645)) (node (lf 1071978770998051014) (lf 828760191729549360) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1958111) (lf 123158389456992)) (node (node (lf 11745452171) (lf 1004421477313478724) (lf 11745452171) (lf 11745452171)) (node (lf 8191345281055680184474) (lf 7969903268128231079992) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3506479) (lf 85769423388696))) (node (node (node (lf 2885902347) (lf 119859653066816) (lf 2885902347) (lf 2885902347)) (node (lf 67623924949035) (lf 7969876222341210996748) (lf 67623924949035) (lf 67623924949035)) (lf 1639378441399517284) (lf 119857706909763)) (node (node (lf 85771907383428) (lf 9298167939321234718810) (lf 85771907383428) (lf 85771907383428)) (node (lf 1459221259480481796) (lf 990910675210174552) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16980599027) (lf 16912769148)) (node (node (lf 1564833) (lf 118760074313764) (lf 1564833) (lf 1564833)) (node (lf 981902380672499858) (lf 1098981670956531760) (lf 981902380672499858) (lf 981902380672499858)) (lf 3187075) (lf 6862891436130552741904)) (node (node (lf 91277957943850287122169870) (lf 118760074313808) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101305051) (lf 9002956971651933814852) (lf 15101305051) (lf 15101305051)) (lf 3547567) (lf 105560632983576)))) (node (node (node (node (lf 1138823) (lf 783712104586002460) (lf 1138823) (lf 1138823)) (node (lf 133603213631667) (lf 1062972122370768988) (lf 133603213631667) (lf 133603213631667)) (lf 53332555800657) (lf 3408215)) (node (node (lf 10537279629) (lf 837765195719196718) (lf 10537279629) (lf 10537279629)) (node (lf 4362575901) (lf 115458653700144) (lf 4362575901) (lf 4362575901)) (lf 16443662547) (lf 89619862257680)) (node (node (lf 6107144219) (lf 76972189941772) (lf 6107144219) (lf 6107144219)) (node (lf 12175328519692063694914) (lf 101160438923300) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 139104664527069) (lf 102265521045562)) (node (node (lf 6509830161) (lf 12818448432) (lf 6509830161) (lf 6509830161)) (node (lf 103367511432038939215151126) (lf 1098997064119550000) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473689) (lf 8264925050528321617936))) (node (node (node (lf 10000343173) (lf 927827292662120476) (lf 10000343173) (lf 10000343173)) (node (lf 7852204069) (lf 801715503818473480) (lf 7852204069) (lf 7852204069)) (lf 1925315) (lf 3162467)) (node (node (lf 13892968591) (lf 7896071256936496496698) (lf 13892968591) (lf 13892968591)) (node (lf 516155) (lf 101165002522680) (lf 516155) (lf 516155)) (lf 2023667) (lf 138551552344088)) (node (node (lf 10478164982626875817996) (lf 122607895740472) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14832672909) (lf 1062968266563715108) (lf 14832672909) (lf 14832672909)) (lf 2105595) (lf 113260637323342)) (node (node (lf 1368103) (lf 1099000916973879352) (lf 1368103) (lf 1368103)) (node (lf 1794139) (lf 1098976173398556722) (lf 1794139) (lf 1794139)) (lf 3227941) (lf 8265105194513416765456))) (node (node (node (lf 7305658333200028598407) (lf 138550143057966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653868811560468630) (lf 76969035464716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16846266603) (lf 3375485)) (node (node (lf 10134659219) (lf 8265105228598277226574) (lf 10134659219) (lf 10134659219)) (node (lf 9445602264933595545760) (lf 990899680093896772) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2007225) (lf 12215148598)) (node (node (lf 8117414157133615939724) (lf 12818186276) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8781650092016033906830) (lf 1062947375842476080) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8658067553) (lf 783705503086870544)) (node (node (lf 12684976269) (lf 1098986069003329604) (lf 12684976269) (lf 12684976269)) (node (lf 1810525) (lf 8707836081472738623544) (lf 1810525) (lf 1810525)) (lf 3277113) (lf 12885426200))) (node (node (node (lf 11476770955) (lf 119860592590926) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124558541550600218) (lf 97866467393572) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7584211047) (lf 13087408144)) (node (node (lf 5838675991) (lf 122605479723016) (lf 5838675991) (lf 5838675991)) (node (lf 12027736546106338197510) (lf 1099008061383540844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16846315739) (lf 837769597188259894)) (node (node (lf 1564827) (lf 134153237332004) (lf 1564827) (lf 1564827)) (node (lf 6241853523) (lf 1062957271447273520) (lf 6241853523) (lf 6241853523)) (lf 3178761) (lf 702640714223419408)) (node (node (lf 131403384971407) (lf 129749620613200) (lf 131403384971407) (lf 131403384971407)) (node (lf 139103053766813) (lf 9003002007648207601732) (lf 139103053766813) (lf 139103053766813)) (lf 3293509) (lf 117655261069336)))) (node (node (node (node (lf 1204363) (lf 7084387479601361141788) (lf 1204363) (lf 1204363)) (node (lf 1089973376620322978) (lf 1099008066416705644) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 106390194929471084095471648) (lf 3473755)) (node (node (lf 1171471) (lf 8265006131814288850990) (lf 1171471) (lf 1171471)) (node (lf 12953559227) (lf 134150351650864) (lf 12953559227) (lf 12953559227)) (lf 16846315731) (lf 1335320)) (node (node (lf 10537361547) (lf 1004423672578670604) (lf 10537361547) (lf 10537361547)) (node (lf 14698537163) (lf 972880879511109668) (lf 14698537163) (lf 14698537163)) (lf 9445872513900345131228) (lf 963877535526600768)) (node (node (lf 15100813469) (lf 134148203995184) (lf 15100813469) (lf 15100813469)) (node (lf 9076798002144061571222) (lf 6936804531906789441586) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440925) (lf 819734304535265296))) (node (node (node (lf 882786900221427845) (lf 9298140883638609985564) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1499191) (lf 1062924286098276360) (lf 1499191) (lf 1499191)) (lf 7852630117) (lf 3342701)) (node (node (lf 26939175854089) (lf 1135009369001164858) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564859) (lf 1062950677062189112) (lf 1564859) (lf 1564859)) (lf 16577880247) (lf 837759151358033948)) (node (node (lf 10478164998020239958028) (lf 122608835264582) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 120959836651660) (lf 972868784883105830) (lf 120959836651660) (lf 120959836651660)) (lf 2105535) (lf 981902377450422358)) (node (node (lf 819750800901554310) (lf 972882535489667132) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 104575551798932480008470554) (lf 7231970454783723536440) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3162407) (lf 1008885488885170192))) (node (node (node (lf 1188963496369373188) (lf 12214730806) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737953558553) (lf 76971183046668) (lf 35737953558553) (lf 35737953558553)) (lf 16040943787) (lf 3506557)) (node (node (lf 12013723795) (lf 1008919573745631310) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 1098989369685868618) (lf 581699) (lf 581699)) (lf 17248755897) (lf 12886237248)) (node (node (lf 270359) (lf 122607894986788) (lf 270359) (lf 270359)) (node (lf 62128917192721) (lf 972878680487821360) (lf 62128917192721) (lf 62128917192721)) (lf 8657838145) (lf 963849490866044944)) (node (node (lf 12617859212) (lf 1004423676470984774) (lf 12617859212) (lf 12617859212)) (node (lf 8389369947) (lf 891820483728162884) (lf 8389369947) (lf 8389369947)) (lf 3506491) (lf 15033171992))) (node (node (node (lf 7453250302387237781643) (lf 123159664394326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010609527555859234970) (lf 9932767268) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040943823) (lf 837759150552727568)) (node (node (lf 12282159239) (lf 74773166686216) (lf 12282159239) (lf 12282159239)) (node (lf 963883583311200390) (lf 101158828245028) (lf 963883583311200390) (lf 963883583311200390)) (lf 16846119099) (lf 927848737836482614)) (node (node (lf 1826967) (lf 860288695038050342) (lf 1826967) (lf 1826967)) (node (lf 7852499027) (lf 1062958370958917680) (lf 7852499027) (lf 7852499027)) (lf 3178765) (lf 102264245534736)) (node (node (lf 1071961176664260750) (lf 972892974609006674) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16980353181) (lf 1098997064119550032) (lf 16980353181) (lf 16980353181)) (lf 3227975) (lf 1135030259721961496))))) (node (node (node (node (node (lf 90119) (lf 117658213859356) (lf 90119) (lf 90119)) (node (lf 62125695688721) (lf 990910678095855704) (lf 62125695688721) (lf 62125695688721)) (node (lf 778327) (lf 9003002018643323879512) (lf 778327) (lf 778327)) (lf 3293515)) (node (node (lf 1206980094371930116) (lf 138553095848026) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1548349) (lf 972870987933220906) (lf 1548349) (lf 1548349)) (lf 62129722499121) (lf 927848735286345744)) (node (node (lf 10330573015638421454856) (lf 1098953083654496264) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1630345) (lf 134148203610148) (lf 1630345) (lf 1630345)) (lf 114852675792889672121417788) (lf 878307492936286266)) (node (node (lf 2214830097) (lf 1004423674591936554) (lf 2214830097) (lf 2214830097)) (node (lf 7852499013) (lf 118753162035248) (lf 7852499013) (lf 7852499013)) (lf 3375377) (lf 123154966773776))) (node (node (node (lf 872488965) (lf 7600923335263932383260) (lf 872488965) (lf 872488965)) (node (lf 3825623077) (lf 81372987654152) (lf 3825623077) (lf 3825623077)) (lf 1153045214564941984) (lf 3375457)) (node (node (lf 9731956871) (lf 1008901981559586862) (lf 9731956871) (lf 9731956871)) (node (lf 139100906021021) (lf 945853788215459890) (lf 139100906021021) (lf 139100906021021)) (lf 8389566579) (lf 113262784528408)) (node (node (lf 12550627467) (lf 105014501736486) (lf 12550627467) (lf 12550627467)) (node (lf 8634058124478159274122) (lf 972886377069330468) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1056891) (lf 1135014321366990912)) (node (node (lf 303139) (lf 972882534818578482) (lf 303139) (lf 303139)) (node (lf 5973401625) (lf 9002857882564526833714) (lf 5973401625) (lf 5973401625)) (lf 3408159) (lf 7896071233846752313360))) (node (node (node (lf 9597689991) (lf 102266258800686) (lf 9597689991) (lf 9597689991)) (node (lf 101717107957927) (lf 882780299124572168) (lf 101717107957927) (lf 101717107957927)) (lf 6778560549) (lf 3482023)) (node (node (lf 82209907429036952849072140) (lf 963875880890449984) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 96716463925156082222497824) (lf 945859285773598780) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 2023641) (lf 981874339434151964)) (node (node (lf 103914654638229) (lf 122610043224152) (lf 103914654638229) (lf 103914654638229)) (node (lf 44535523139655) (lf 93463857463338) (lf 44535523139655) (lf 44535523139655)) (lf 2023663) (lf 1008926176385433690)) (node (node (lf 10994736874783047434250) (lf 107758515519556) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003542139035) (lf 882806687403638840) (lf 138003542139035) (lf 138003542139035)) (lf 3326251) (lf 819740897712504856))) (node (node (node (lf 79174032212100) (lf 138550948364346) (lf 79174032212100) (lf 79174032212100)) (node (lf 1531963) (lf 828739302619283468) (lf 1531963) (lf 1531963)) (lf 1941613) (lf 3506559)) (node (node (lf 85771907383428) (lf 1008923971792142422) (lf 85771907383428) (lf 85771907383428)) (node (lf 1663171) (lf 972892978165776466) (lf 1663171) (lf 1663171)) (lf 8389615707) (lf 15033983072)) (node (node (lf 1319067) (lf 6375997476) (lf 1319067) (lf 1319067)) (node (lf 133605092909203) (lf 103359462211632) (lf 133605092909203) (lf 133605092909203)) (lf 2105537) (lf 85771570872336)) (node (node (lf 1433647) (lf 1004423676739420234) (lf 1433647) (lf 1433647)) (node (lf 68725987057693) (lf 1098986069003206724) (lf 68725987057693) (lf 68725987057693)) (lf 3473729) (lf 100063074762776)))) (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (node (lf 3959840787) (lf 1098997069152944216) (lf 3959840787) (lf 3959840787)) (lf 1827031) (lf 3178833)) (node (node (lf 1155211) (lf 7084369475098456277038) (lf 1155211) (lf 1155211)) (node (lf 4094124061) (lf 107762072191024) (lf 4094124061) (lf 4094124061)) (lf 1990771) (lf 981891930814890000)) (node (node (lf 1269787) (lf 105012756086796) (lf 1269787) (lf 1269787)) (node (lf 1777801) (lf 972875381952888868) (lf 1777801) (lf 1777801)) (lf 139105067245757) (lf 981886984287633466)) (node (node (lf 4362346521) (lf 122607894986800) (lf 4362346521) (lf 4362346521)) (node (lf 65426781003847) (lf 1062964968028782640) (lf 65426781003847) (lf 65426781003847)) (lf 3522833) (lf 6862972500923845558288))) (node (node (node (lf 4630618117) (lf 9298023790048298139676) (lf 4630618117) (lf 4630618117)) (node (lf 7852154917) (lf 1098959682066612232) (lf 7852154917) (lf 7852154917)) (lf 876647) (lf 3490145)) (node (node (lf 13892706443) (lf 864791191529979958) (lf 13892706443) (lf 13892706443)) (node (lf 16980091037) (lf 882806691967041592) (lf 16980091037) (lf 16980091037)) (lf 16913441010) (lf 123158389325848)) (node (node (lf 33537051025421) (lf 122607493087282) (lf 33537051025421) (lf 33537051025421)) (node (lf 15906611403) (lf 134148203872292) (lf 15906611403) (lf 15906611403)) (lf 1007711) (lf 981897981551394894)) (node (node (lf 1400995) (lf 1004413779926663224) (lf 1400995) (lf 1400995)) (node (lf 15101272279) (lf 9002902918560800620594) (lf 15101272279) (lf 15101272279)) (lf 3522847) (lf 9298023783451228373008))) (node (node (node (lf 13355835527) (lf 119858445107246) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925158) (lf 846758103201841164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7315742763) (lf 3449251)) (node (node (lf 87970662170764) (lf 1008911877164236864) (lf 87970662170764) (lf 87970662170764)) (node (lf 106115557171361) (lf 107762072289348) (lf 106115557171361) (lf 106115557171361)) (lf 17248985305) (lf 1135014318951071772)) (node (node (lf 121508719730837) (lf 134150351650911) (lf 121508719730837) (lf 121508719730837)) (node (lf 999912930287337614) (lf 846774590507466800) (lf 999912930287337614) (lf 999912930287337614)) (lf 1958079) (lf 138549404860528)) (node (node (lf 15772016811) (lf 990899676537126980) (lf 15772016811) (lf 15772016811)) (node (lf 9224371956933029675162) (lf 972878680488017976) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424565) (lf 11677319192))) (node (node (node (lf 5033517067) (lf 123158187999296) (lf 5033517067) (lf 5033517067)) (node (lf 94902964506261946789871642) (lf 972854491232206860) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1941739) (lf 107212047581200)) (node (node (lf 10470203524) (lf 1135030259722092640) (lf 10470203524) (lf 10470203524)) (node (lf 1613957) (lf 1062968269248233560) (lf 1613957) (lf 1613957)) (lf 16980599019) (lf 16913031292)) (node (node (lf 1826977) (lf 122610042732580) (lf 1826977) (lf 1826977)) (node (lf 1089988771729391762) (lf 107757508788272) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3219847) (lf 7084252365015470014480)) (node (node (lf 91277957943850287122137102) (lf 118753631862864) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709890977949) (lf 8117540277710028996676) (lf 123709890977949) (lf 123709890977949)) (lf 3178821) (lf 1008919572671741976)))) (node (node (node (node (lf 1204359) (lf 9297942725255005323292) (lf 1204359) (lf 1204359)) (node (lf 133602945163411) (lf 1098999263142862940) (lf 133602945163411) (lf 133602945163411)) (lf 106390194929471084095537232) (lf 3424599)) (node (node (lf 1187981) (lf 7600923345159537033262) (lf 1187981) (lf 1187981)) (node (lf 8389140541) (lf 118757188632624) (lf 8389140541) (lf 8389140541)) (lf 16443662515) (lf 107212048302096)) (node (node (lf 3959644179) (lf 945832893937762316) (lf 3959644179) (lf 3959644179)) (node (lf 12175256455500754599946) (lf 972878680487821348) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 139104664527037) (lf 1135009371618508858)) (node (node (lf 6510092321) (lf 118760074313776) (lf 6510092321) (lf 6510092321)) (node (lf 118211661586583) (lf 1062970465587003440) (lf 118211661586583) (lf 118211661586583)) (lf 3490073) (lf 783705507516235792))) (node (node (node (lf 10000375941) (lf 8265105201110486532124) (lf 10000375941) (lf 10000375941)) (node (lf 7852236837) (lf 828737101985349640) (lf 7852236837) (lf 7852236837)) (lf 1990851) (lf 3342691)) (node (node (lf 7600842263877932630150) (lf 8265006138411358617658) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516151) (lf 945857086750343224) (lf 516151) (lf 516151)) (lf 2023639) (lf 10940022812)) (node (node (lf 10478164998020239958042) (lf 105015978131516) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15906414733) (lf 1098997064119549988) (lf 15906414733) (lf 15906414733)) (lf 2105591) (lf 113262784806990)) (node (node (lf 56628003266567) (lf 882810542942093372) (lf 56628003266567) (lf 56628003266567)) (node (lf 67626206978123) (lf 9002983983354093436978) (lf 67626206978123) (lf 67626206978123)) (lf 3260709) (lf 963849492611383312))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 972854491231846412) (lf 1515577) (lf 1515577)) (lf 15906726091) (lf 3391869)) (node (node (lf 10403094675) (lf 963883577471844430) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231151776) (lf 1062957274131955780) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16443449529) (lf 13087719478)) (node (node (lf 8117414155484147122316) (lf 105015306240036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 62128917192783) (lf 1098976173398310960) (lf 62128917192783) (lf 62128917192783)) (lf 8658067521) (lf 837748699420622864)) (node (node (lf 15906349227) (lf 1099000917779185732) (lf 15906349227) (lf 15906349227)) (node (lf 6510321755) (lf 882808886426894396) (lf 6510321755) (lf 6510321755)) (lf 3359035) (lf 13825064984))) (node (node (node (lf 11476787339) (lf 123159127523406) (lf 11476787339) (lf 11476787339)) (node (lf 103916399648939) (lf 101165002326052) (lf 103916399648939) (lf 103916399648939)) (lf 7584211023) (lf 878297594512916496)) (node (node (lf 5838921751) (lf 105012487651336) (lf 5838921751) (lf 5838921751)) (node (lf 14430101703) (lf 972868784883023908) (lf 14430101703) (lf 14430101703)) (lf 16846315707) (lf 878304194132918326)) (node (node (lf 1826971) (lf 134148203995172) (lf 1826971) (lf 1826971)) (node (lf 5973368901) (lf 1098986069003108400) (lf 5973368901) (lf 5973368901)) (lf 3211529) (lf 9297861653864642740240)) (node (node (lf 131403384938639) (lf 134148203995216) (lf 131403384938639) (lf 131403384938639)) (node (lf 16980386013) (lf 7748542346939895201862) (lf 16980386013) (lf 16980386013)) (lf 3342661) (lf 1008926169741606936)))) (node (node (node (node (lf 1597579) (lf 7896044218846057807900) (lf 1597579) (lf 1597579)) (node (lf 1089971177395601554) (lf 630578717038575624) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 106390194929471083827036192) (lf 3490139)) (node (node (lf 3154255887) (lf 864786793483468846) (lf 3154255887) (lf 3154255887)) (node (lf 106115557187741) (lf 828760197903614002) (lf 106115557187741) (lf 106115557187741)) (lf 16846315699) (lf 1597464)) (node (node (lf 12550643867) (lf 1098955282677751820) (lf 12550643867) (lf 12550643867)) (node (lf 15772278987) (lf 1098981670956531748) (lf 15772278987) (lf 15772278987)) (lf 9445872513900345131196) (lf 981891934036115520)) (node (node (lf 12953329809) (lf 1004403883919212594) (lf 12953329809) (lf 12953329809)) (node (lf 9076798002144061472918) (lf 828760193340211250) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473693) (lf 7084387473004291375120))) (node (node (node (lf 1105927) (lf 1008892085954936860) (lf 1105927) (lf 1105927)) (node (lf 30239992635415) (lf 1098953083654111240) (lf 30239992635415) (lf 30239992635415)) (lf 7315693637) (lf 3285391)) (node (node (lf 26939175837705) (lf 8043708263219759530048) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564855) (lf 1098979474081218616) (lf 1564855) (lf 1564855)) (lf 16577650871) (lf 864780749122306076)) (node (node (lf 86322065875085) (lf 9932890192) (lf 86322065875085) (lf 86322065875085)) (node (lf 129755929673868) (lf 882796791798988838) (lf 129755929673868) (lf 129755929673868)) (lf 2056439) (lf 1008923975214694486)) (node (node (lf 100067236438178) (lf 1004421476776607804) (lf 100067236438178) (lf 100067236438178)) (node (lf 104576584825608357357961242) (lf 846777890384609336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211559) (lf 9298167898639304491024))) (node (node (node (lf 1188963496839159814) (lf 105565599039546) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 4362543129) (lf 972854491231944716) (lf 4362543129) (lf 4362543129)) (lf 16846250187) (lf 3539325)) (node (node (lf 12013756563) (lf 9298167932724164952142) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 115458653700176) (lf 614467) (lf 614467)) (lf 1777849) (lf 13087801408)) (node (node (lf 778273) (lf 105015977410596) (lf 778273) (lf 778273)) (node (lf 1513262256791076880) (lf 990893079265738800) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2105597) (lf 981863889643962384)) (node (node (lf 15839232170) (lf 1098987168514957382) (lf 15839232170) (lf 15839232170)) (node (lf 6241869853) (lf 7969885260326791331908) (lf 6241869853) (lf 6241869853)) (lf 3350935) (lf 917528))) (node (node (node (lf 1155085) (lf 14362214486) (lf 1155085) (lf 1155085)) (node (lf 9224227824150620029098) (lf 115458653700132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040943791) (lf 878304191582781456)) (node (node (lf 14429642887) (lf 945830694914506760) (lf 14429642887) (lf 14429642887)) (node (lf 14564253893) (lf 103358119936036) (lf 14564253893) (lf 14564253893)) (lf 2072701) (lf 963877534855512118)) (node (node (lf 1564815) (lf 1004423674323501094) (lf 1564815) (lf 1564815)) (node (lf 7852417093) (lf 111056043720752) (lf 7852417093) (lf 7852417093)) (lf 3195149) (lf 105562780467216)) (node (node (lf 1071961176664227982) (lf 1004421478253002834) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1135030266232520860) (lf 1099008059235991632) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3260743) (lf 95667980976156))))))
set_option maxRecDepth 524288 in
private def p19092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c430645df8c62187a2c6c6310b19165e31885968b77177c2dd45858bbe1612004c6250011160e31285828c8b191c322460b8c8e182a2e5c6470b95184e32786128b9f193c2e746178c9e185a31fc6590cad186e32c861a8c23196430845d98cb217622d7c6630b5d15c633185708c33198c30c46098cc618222ebc6630bad188e31f86228bab18fc2ea46058c9a18122c0c64d0b0110c632884308ad719442b545338cd214ca31bc6650a6518d633385328b5f198429944318c6a10c22d6c637086105962d681648b5716ac0b245a98b5e05922d2c5a902c915c62d28164801315c4004456b8ad600222cdc18b0806107431486590b363202137c2b504dd09ce15a827284eb0ad413a43bf880a0efa1cac40707290e4e2038392869710241a5431785be0c5a18dc2df06350c5616f83148837100c20d44178806105a20cc4030831321e0cb8c8698f30af463c40ef881a03ba632c2bb18c90b660d182d898db06b46364c73835e31ca633c2bd18cd31c61748c70988f06546234c2d8aba30b262cc45118b130760cf8c4a86e712841b94b9d836230721fac3f5173907ee16081fa84030b04100435588220d521e5c40d07950c9e1738326869f10441a7434d88220d321a9c41106a5093e15f824e84a70afc1294255857e0952142c2bd050909fe15e827e84fb0af413e41c3835a070a10dc1b10435087e0d8821e86db0ba41b641bd835a06f21d0c40f07410e7e207839e873b103c1ce424d857e0932128c2bf04a1088e0d88222843b06c410e4221836208820e9c1af03a50bf617282fc86e30ba41b84399881e0e621cdc40f07350b4e15d82d285ab0aec16a4425881610921e9c40d07a50f3e20683ce879b10341e643d1881a0f42211c40b084510862058420884f102c2134c8b85ca322a1b5c2e906d50ab60cd82ac9837103c60d4c2b836230aa610c2bf184130560d68c149927042431585938c9e164a648c1f9016202a403345a78b4e05922e8c64f0ba1323e0748c8d83360b5a0fbc55103ee060a645c05305f9322605880ad0049321e201855d083532166428379070a2b42642cae706fe2b4a1b7c2e906dd320e1f28c749903044c09b4c7f831631f631981370b4717b42d14c75832e31d263dc11909d60d8c1df4c7989e609fa20fc403083d31de201818b07ca106a465c8c706c6232a1b7c4a101c20dba63ac4030aba106c61782ca98e70b9c231843a85030af414045c78bbe171a638c0db06e131be009801b00cd2cc600b806696472c8c1bd837516492c8e5988381164531b602581c286d71034207836a98d7072c13f4c6985d2036c1b74c6789e60a02632c56305a9318e174836e8af718942bd41bf835a06fa0f7c09f03dd0a0e15e828298c30af4279828298bf047c0aa40938332024c06741ff858207fa168c2bb03360b4262ec1fb14b711fc21d4a37835601a40e442d98ad20b62510ca21146e030452d4a21818603145104c5b857a124c24b8284981f0b7c2288c0f18b306ac03781c88beb18942fa4c578ad2109a62ac5630a41314e1ae855908f2314631686470c8a1232627c56903460b5a626c4790572081c04f81ec989702a406742ad855a158c16b4c498aae0b22623c4030ab20d7420e4c45833e0b5a621c4ed0abe1542214c5690851310626484db0aa1034e03781c6819b034c0b580cc8853102c0d1842897ff31045f2844317fd310621e843f17cd0dce0708372848b0adc12245f18aee17c2616c2b3185930fe01582ec809f0b9402780b505f930f61238b1e987700945d1821704a1172633185c89873100c20e8135186f18a4277c6590b3513b627784ed087507060d681c0963f06b458f4c358576159c13182d898670aec16c4351882202d41a84c318806065c616841d185f17a4317c6310c5d30b60cb82cc98571284070821e82b3124421d415782ae059c0ac4c238862308c2364653834e016c2d9c5b30aef194c2bb4c29806e052c072463b8c7616d2613c02701820202612c56d0bdd308e31c86510c6917ce176846d0be618ee326863a984312fc0808250983f291405f8b5c81cf05340734c1d893e13f41104c1b897e04041ce4c19898213342a840ef89e20f3a074c0ef001e03a260bc40b0851305612480510385304e06a80e49613113423645258876120c249855081ab035c06a818286a312041a841fd858207f2291c5230a6a1492303c1b11611180620883508b83181c2e045f98ca218022b6c56d0bf1304632885c08bf715bc3014005800a000c22781c68adf15bc2fd4c0f863215cc2e24c0d88da1804303c6510c71170e2a9848c83f30b040fc45738ae6181a2dfc5bf0ca6170a2dec6510b792f1606d80ec974f18b42c5c6470b1503fe07d80ff00492e8e07e80f900490b5e15d82d6973b13c409083ce963f014c0e14b13881a0c741a842cb85660b2a584c0d9092e087a0d9c16902e205520d3c1a703651bce58486f316252c666068b19044a08c45864b199746089c58d46f38de62c7c1138ba696132c24119822504622c42585cb9d046608c458346f3845208d458546778cee1c9434182070de119de33b86f304061a5a589cb1316132c64116823716112c6658c822b17411e3e10282090f1d2e7657e823716c52c4e5898b9d045e2f12606cb9f162a08ac5df4677840a082433b4c0b806e03b2604c1970591) (ReplayFast.packedGroup 6 0x302e06d8c0a9b0b0ddc1bf896d09ae25d24b8c90d057a0aec4b88d851246052c1584d859b0a255a4b8c95712e23616112895e92e325c44b4c969124600dc6c2497186fe0dec4ba851912e1039e4b4897101b6039a6c2c14b1789360e2de81b892a70af415f8d2a92830af415f8d2b1b06254c15e82bf12820dfc4be894c9b070af415f8d2b127518ee31d846a91e711ac31e85bb034d15fe2bf802b004e244a2bfc8fb005e23ca2bbc57f0aee016a6c0c57d0bf20c622fdc5fb063135fe2e2858312f535f610382090fc5249e49382bf058206fa6bdc495087535d6034806b130635d44e245f58bea069a634c49518d135e6005801701d535de03480809aeb0af41608d7388c601ec0e945b38b66069a6b8c10300b92606035808492a70af415f80e10942088a493c92712a525f624b821c92f701a40424927924e25ec113822f12fa13544c045b58b0216d22fac5b90bea0bb26b7c14d181535b624a8515095d35ae06d80ea924f0af415f8d2b124d35a624a8c70837b0afc160804b0379359e14b861e9acb0ad427485ae999f156c0c98209199d358e0d781ad03f535861b383a08937127c24d4d5f89d2141a68ac025191234526aec187027111ee051847a9a5f06540508d2f083d356e04a819902a9356609484fd079d355e2b284e0814f029405380249aab15942124cb98ac232e2650cca1059909ce08984e904e5354e1528c608c4b068c3124d518aaa0f6420e4425833a10926a7c1a1182d353615482d699e306541ac8cf09a970f9c09c4d498ace30ca660c2931981351e08083a09977139c65d4d45831e0a5c2ab825f0591350e1f183ab18e932b624080b506a5047608e80af1959349607b8d249a83051c06a4d3f9a561bca2ecc5d90bc532760cb8c9c9a7b0abc238809b03c933b608f8c668b57064c626855b0b92178416645a5822a0f7c09b459d974e031a2c7c11f19d904ce0e58282820b15640ca858e817b16ac06340bb82260ad40c380bd026602ec05f85a50b26041205ec59d0b32164c2b880bd020934c669881250435349e2408d269a7707e40bc82549a6330ac698821c9a7304dc0b081049a6f061409b4d3589ce141a664ccc9027928fe1178a3e9a6714e42134d31893e0f3a697c3491a5b182c3164c5f81360a8c62f45d387c606442e9424581ee0912695c0d9043530c6080839e8ba70eac20d853398621412122c407056a12cc10682450ba614ca65dc555197534a617482e70799349e05a81fe9a4b12cc1224d21863a3482691c4ab15e5348629a853907a2347e0b986009a3b12ac5724d1b8cbe04e2660c11309d2330409c4d198b26169268bc1370cbe14122cdc3e70b3534560e681fc9a2717742d081369a2304541df4d0f82e60f42686c3ab0211336e14e8cda987702d461d40098392010400485c49a170eac6434d0985ee0d4a683c4fb1a0b07441414c0f806a303c0124d03806a3406607806699ff30c420d4cfd8b2617941664cfb85f20d3a64cc19719310e4e07a8363072533e630d862899ef0d8c1dd4cf5859604e4679c5a10bd133c605080c68b1f11dc050858e99b7332c0e582d702ce05ac66d4cef8376084c0124ced8396318213ac11304e9046e08d811d004909d614982748a070efc1bc85028b57162c2d54ceb8b0a18f223dc47b0691126e24d855099d311ec0f64ce78a7207fa672c5e90c5e107a671c02f0109338623081d299bf0a642ab82ca99bb0f9c2aa841c9997072c29a8539050605cc6654c53840e314a66dcccb0a820a0a13ac4e904e9336631f85e287f715841fd4cb3824232ca635cc6b091530e62ac8c39188d335e189834898f715841fb8c7a99ab2e8c129409189fa0f4a045c09101160092669c35d0412326264ac477192933461898340999f0b2c65080c6999b13dc09182190509332e0e581fc999316742c98108998f18642cc4cc589de169a661c327067d3306283865f8b46197a65fc0a9012532f602581c0997730e420e43fb833a0fec2134cb987ee109a65bc477069132d608a83e109ce0f02659c31d07a132c631d846c986f062c61b4caf812a06646514cad864201f2655c31d06a1171e0ce85c6995304a427e83d0994f0bdc1a74ca58ab60b2a651c0ab019d32862c685e8993f02a40fe4c9d8aba0b2a61bcc47186e04e264dc62f0b9932662ae82cb192f30bc20e4c9581420d22325c5eb0c9531ee0d0842698d730fc20f45978b2e17a262ec11509ce315e1b183be9893107461fc62f0c9130ee24081fc9873141c618c63f0c510b6615d82d88b8f0fe421345ad8b8e16b2607c0470092060a604c1650c69163e063848b0b1e192a334c01500cd199e17b839e8ccb038425082208cc7002c00b80ec83ef0b040fb4661857e30ea2f9c2db0be519661608c5c8caf062c61c46538052194a328cc8515b1193e1598c308c9b101463d464780de303a0f7c2b903dd18c61608c6a8c4b102c62b461f856631222f6c2db187d034e22880d2859b0acc16641ed857207b20e4c1ab0391071e0d581c6883b100c20e41b9835206e218cc2df063109c615a827085e70acc60442c985660b22163c2b3058d0bb616d82ec85bb0b7417942f585ba0bd21dec40507790f0620283c0869310241a443bb880a0eea2d4c5ed0b5117ae2f685ea8ba717b42e9458f8bda163a0b2c63102c9168631885a08c1b)) (q (ReplayFast.packedGroup 6 0x1f963f6876304061f923cac795040a1eaa02ac2f900a93986619816904a5397e1068e3099ff0f9c67f4ca38342328a03cc0791cad397607480e29cb7125c10f4e5981560d3a72bc45d03a53956469882d052622e2713ce2f1c4d20961448295052e2092729c1e103ca0a8c0e94e47835e078240bc097019904f614a8e4719e604f2039c073040a0a5414b881680e70a5414b884280e301cc03881829a4b08346924101820238b412a4e5182e60a126f3c3e90aaa0eac6f34e3f82d238fa722ce450b21393e1d583e51c353936314816109de04d2725c1850211190629c85c6891319042444d3b835e06b40d88d3a9c930a542d24e4783120a541644e1f87c6387a722c1150ae1390e219848298fb157412f8c7c81fb094412780fd038136662aa8d989c8315541f38de69c7f05e40674e358a82151c10a8e3504a931f614a8c7c9c7b0a3c05d4e3b82ce0b5a68bc3e91a2d38e61d78c309c6f044c14781369a9f0ecc6a74d9983220eac1f18d989c6b05c41424e33835a06c41274de7830a106c31586290b2613bc6f381088c6f101c62e84e70c3618da718c2730526044c6894c7d8322324c1f28c7702c231f26f5c0f30322096c6f54e2f85d20b941cc4e2d83620ba4250843a9c5706446f54c93875606446498c769c5306bc0d68de49c4f03fc1cf4e25876610a205bc0b70305383e1cf8e0f0731388e0c880f31c35197e32f81369c4303cc42b4cff99fe357a70fc297190d387609083f307a1386e649841892eb33fc4ba4e1981ee0e5263fcc7f0839385e0c8818d0f0d37466e88a7c9c2b0fb42104e1382ce0f3a708c363072938261ab81911c11383e07d83709c1b058432b4c978aba325c1794e0b8ab2105a704c5591bc6107a67ac02919e9346668c81089c0f04a409183709b07360c2d84005800a11b2235c44f08d6001631c863d182216ec00281a692d3112c4b44e0582d20e7a6f6c0df1bd9380e0c482990c3d380630d85e29aef00b40ae8d76800700b4001815d8b6a069a09dc1151a3634d2086c13b02b604f2085c10d02ba042a6f3c161026d166e2aa859a809f322c02781f89897312c6f34dff84b6215a6fec7890f0237ee1ab87869bf301440e14de79bce033a6fbc7df075622226fac3f10a3937ce09482849be3014c0e041f78a82153429c8547182a07da6f7c8c306b2233a6f6c27904412c36025804904a916fe5978229161906e62df81b899cb065c6724deb9926107a6f4c2a10441379e0558482990f321c61782f299cb157467282f29993067c6194087830a3322041c5831291000e0438003010517c6015805b0bdb17c42f64de5815207e26f1c62d0c8a12226f0c1f3090534566b18d1499df06c46774661886e198217dc4bb05f536ee1eb8dba99770f6465d4d2f86b234ba082c35b0209352e0c58d4a8ba715542e94d2387d2348a2cdc2910b3516760ca859c9b7b0f6c6de4ddf805a069a584c43f161116ae10485aa99a706546694c5d87be31726b0c4bb1ac109ce14982728b1f0a942c74cdf8312337a66ec18b19b932ce1f98cb281a706ac06942f38aba0bca1fac40d07e937760b38173019d376e034844f038d37660a780ec85f710e421b80ff004a0bec1cf4d0b87ae342a6ebc321015e0d3a618c4bf186130e61f38c389a9b066c6a64971839625c26eac41d1a5a0d2a6e9c337019929be09083ce94bf05c40b481529497116c1934a3b88a610ea512ca4b144a03040628a5e944b28940618a3a94972e1c52580bf14dd3746572822f1549373e24d82208d57104405581828d531aa4355843a9b9b06240c9818f0ea1372e1d583e515d93726106823888fb11f421d4dc787da0c74690842702ce05ac1e885410c011676103809f06ba1674623464f8aba193a6e2c0a106b611dc1a54dc38342033a6e0c19b05a936fe23b8d469b7b04546dc47b18f620d5c3db4dbb874a193467c84189b73062c09c4db7806a03aa6dac14d01d1354e0e58d529b67026c0724db19b62089c11889a09b6326b4115899e9b5f0f8c46d45f5806217d26d6c09b01d1165e12f81090b2e0b226d5c01d01d936a600e800d01d5369e02086528a37102c206851a9b4b03640724da3868e36726d0c035166203aa6c7c14f081610346c743b9925e08bc49243b787720edc604497f92fe322c4ee4c3f987e122a6cfc0d9044124ee24b893a9b3b011422582f49b37053c0744d999926106a2f9c43f0be5365e20684111b2b01ec23183269b2703646c8c4970441363e28c83fe9b1b11c428e4d8b807603aa6c4c0d901d5361e24b84ae99d3028c6744d478ab20d746288c4699eb16cc0304c0d881e103451b436b892a0daa51bc0db06d90dce17483728a37146c0a783fe92eb1554285497189fa04a41414969808a06e24a6c4f1079525260358080927709dc1104937889e28da498c247038524b6279851e924712fc6a3490b80d61134606831882a30af415d814f126d039e49d892301ce2504485892d126225241178151129924c61c38381129a251426b82271261257e0c48cf482a30af415d8151126f14641584923926e039c4a0892292b7250411589a292af111c01882ec924708ac496490d889e11b2073c9231282258c486897112d2257c4ad8957045a25d426b896d006e0ddc1c080e692d325044b1897112b625a44864d85829603a24b4cd8512d1) (ReplayFast.packedGroup 6 0x100c39f8741080a238c20084f11d563aa42a888b1098a096c4994903825a101c201873f0e821014471852f0802058c0af852b120623a42788eab01d2097c4788933098a1542485c3971b8e280a09ec25f0279240e25288ff8536345a333c2991a2d0e5e1cb81790a6f12dc1d88666872f0ec408b83971a1214dc24a88d985ee284229bc54705ee383a1afc2e706bd0e5e58985410a6e05c418e8397069d14de2a38666879b14e429b8ea0822f045c2b288d9022e38544854117942e045c17b8407080621f208bca17022e236448583cd1392101c201834d069e151c0bc866713aa27a21e6c8ff061a0f3247fc8d91216285c18e8301069a0d3c2a38179015e02cc3338a1705c6242c20384030e7e11f41b482ef00490f3608b88d91216285c18e840708060f3419a891712060de448d88fe9207285c46c84070806240c48dc3011cfa030450887b4922f245c1bc891a9393272c1c2838306f2273c1e189c89397272c1bf838713fa0f0c5044a1b896e0e7250bc403081221da508c39b073205e42a383529217242c501c407080a21ea485c8d91216045c204840514060bdc50884ab11b5284646c890b0ac315841fb842094073a2c0b480609217100c202888291b310142038403076623641d888e291b323644858305133a0fc41d98117080e100c1d889e9895623a24eac3f1133b0d341a785411a1d0f361e583cd0a82347a4a7c095067902460948090923f0fc41e544f989ea13e421d48d991b20c74485c3b1080e100c20483b311a9241e055835291b30ec42028403080e0ecc471460f801a36aa301c4bb087515be2b2842086bf115c21d43178956242a18ac44f19610b76204840505b9045e08b894e85bb01ac18b411785ba286c08b89d511b227a44ce860f0812100c1af8337120e247a16ec11713aa23644f48409080a101c22683150c0615bc18682dc933b102420285f9062a0c5c226806b14360cdc48f48d9822e275419488d892ef036c01248d9942e045c4ea8409080e100c46c8323063a267439888d512ee28441ba8a0306ca0b8c21d499d822e275401d83091339277e2b285c6933b10846aa84230a6a2f1470948d9942e045c4ea803b11b225dc5088d55178a0dd45014977822e0c244ea48d9942e045c4ea8409080a101c20188e311b20c84184803b14220dd450180db05f631c2483c0c313390b76180890713be072602182dc822f17d44bb406d982201b40e481170ad53abe2b182d29d5b111c0d34e7d860239f2069c1ab01a5325e0cb8c969d5712b423e4ea9857e12e42a84d1394f608bc55145338936087224ec1131a2609d224cc49d09321542248c49309221542138c5d904e1105e2aa83e3095613a429984169d4f12d421d4ea588ee0d6c2454ea3896e3a8617b866702f20d4a664c56719913a762ac8e9c9d3f0bdc6564e9d832a0d7420f4061896e0e7a02fc36907a50006030800100bd3a6e2b283b30841212642488530f12080c4384b99972a2e641c08b769d33115c193484990920824102877890932124103877e9d2f358c0128c89009607fa100c1ad040139be0c98e6e9d2b0b9c17183429d27064c16545b58b6a25ea650cca1018d3a461fc8d549cf739ec54b4e8f8136055a746c07f03c53a2e2b28c169d1311546204e878ffe203410288029d0b200c439829310bd210e14688429d0707cc65e4e819106222c1f0880a9ceb0f9473a4de188ba3782605c14d181539360c68e4c9cff11046ef4d4f8aca353a6b0c0fb1ac133b61538cec876f10141db4e7d8652396273dca8f070a2a7261fc33503c904060808c1a8ca31944642837715d51fd62ac8c3f1c1516b61d287f481a711442d680d298931564624848a8da71b4c4374e798fbe1f5410287ce8c97192c1664e77874e21f26f1c5591bc61072727c18b1c9d39be652864b8c9639ba574c38306f22ba273ac3d710111bae5578abf06fe2ada1cbc39707a51b7e1b18ade8da72224102885089431bac36982050dbd038625080e09ce711742414ad595d20dfc56a42cd8ab60b32738cb710bea2c0a737c55b091531ae2ac8c6a985f065c2ae841f185e3272736c64b194939ae04b833e9cd3072c08f82a30505372627481130cbd370e03f81dc8cbf197c28348d3812e370a3d7c5cf1b91153e3b687ae80f30ac40f240738f3a01cc14d88d280ef153c2a6845d03a601e403b81829153078413b81e48f3b22a4104879c94cf0e8438e4a4394ce02fc5214e67835e0772732c29b0f5d398e6b981e09c0b0abc2a0853907fa38123dbc3e9026d1db63b6876f05261e7a3c6c7b70f1920be1478291105d228e050809f11451db614682990ed939360c781850edd22a63ce8203115131560c28e5e8f331e643d748c7855631523dbc8c704121eda70dc2871c0b11c42904c5588e231526bec1910832393470d4769840a1da2070c0e106e1231e46388ae91a720b4467c207102122867028c168f3b234c10388a08beb111c2fa478d8f361e343ce48c7840e223a453c5551ba9229614b82950eed22460b384268d031a5410286808f6f080c448478d840a1e323ccc799040a1f023c9c8a50f6e1e4a3cac8a70f29229645282070406231a453c8a70412398a452c899041222923cac7950f791ede3d382050f6d229e4678203114d16ce2d9805c8fcb1f946be8759040a1d52731c2071139))) (q (q (ReplayFast.packedGroup 6 0x25063c3820710a124de1728d7b14351ebe0c887ae88ab114c22a8550816f1b7433982030da101c603880b6897f1f3c1038752820312fc08047af89560eac3d7493395e22a041178aa8925b11bc21d491d990e1e1a22cca5b087611640fe47af87c61eba48dcae10186294a48cc8890fbe372c4064917842e128a044c11b0332060c0678089174522f62298459193d210e0f981e0904739544218823053222f2421c28b108521e643c8359111120563ba82031029244e1f880ee91cf0eac473490d8ea61f5410487de921712b421d490185520b42457c29d1b2520de1ae859a8fcf1f9c12d82590fd91e4e3ca87e507521e4a417cac915820e14566481d8a8207ea3f8c56312591f9e3f3825f115d18f6577838515e918e625c82548a8b10cc2a2436785ca03ec1ce836708750d7e24a835e80eb079403a81de838f00bc03480810afa161460885f7038e10b417645d99be22c7c61d8c21191517061ac87f08b7b02a40ff45bb878603822b5cd7f126d15160e7865888db01046b8446b8b7a322a218c1c3037e01340fe4371892a0f0c1b84315845e08dc5504303959a08ac55542db88da170462c413982260a4c09c413b87c204ea0dbc433095d00c63c5820910e500160188a0d12da06dc4de8005123207544c2892713da265c0a8c44103d2121c2354005932e00c4506896d005a001449382bd058239fc2d885b91822160c18a89851ae626044f2403192da00c40dc81b7137a249c0ed8919005a0544022804113b60c0c4804005836e26f415e82bb025a0ac400284711419001615d81b7137a0af409682b109fe249c16d896d088210c448c81d5130a265c0f48004886325b422082bb057a06dc4de812d05620b6c27f846d0c7a16ec73f431583d2376a16dc2bd0582113c22689851ae62792107c825105e20720dbc945036e25b20aac09b02a906de15e82bf1a5608ac4d34151924e075c4c28837132d00c60a88a0d036e00c40ed89188063054450681b703ae2614107851712da00c415e82bb056204b42da8eac836f25b40db89a7045626f2108c495095d083e2ec8a0e836f0af415f8d2b1289054615e82bf0bb2283c0a8897d134d05460a8896c82eb0f0c6b4415182ea01fc17580e702a22614018843f057a0aec11589bd02960ac427f8315034d05d60a88985089e10fc16d8927123200bc0348175025a25ec0db857c82eb05444c2891912da08ac4de8069005e113c21f82db124e05d40dbcc11126e376c0d48211041e10c40db856a82eb0af415d8639121a13fc158415182a226f4115896c82a30b0415e8d73128a1764507854502ea05441e88a071ad20dec4fd45d992da0af415f822f128a34ac4d3458d8bd218341ad84770142335c050835b0bd2179c2c68645018e3a9403f8467068109be2ec826e920b0a4c64048d38152234a481c0d501d523fe01a897691f70e0c54e461188360e2c308862891bb155c08a83e112bd236e20e8cf90781235e1558eae91ab159c6a648b18ace22c245fc20708f2156474e835d18a1042e085818f19f920c619e8e990689199e6898ad8840306bc10045bd98362c7a2bfc4b904a106e64c981b910620af41608847037225044d1899310620afc160820d108906e64b189930afe244c33380bf11f623540dc89d3124e39fc2d885bd12d222fa46ac2c1057a35cc4e281b913a615fc489844d1326199c10389630c77110431d8e7e8ccf15fc48982c1057a35cc4e281b913a6258c73f802d0107020c2dc457f92c607544ad89b6837306e44ad89628373264c49389b703ae260c41881b911f601040ed89130afe199c4b141b9932626dc0eb892703b6244c4b18d75005a06e402288bf860e270a0dcc983124e06e4418c92703d2260a3d8c18f03261d822bbc9730bea274418089dd0bea27442bb89f3065a279c205840f08220d1c41888d511ae0d7404b87b0906315dc2fa89d1065a279c4f983470816104441888dd06120e94505483193e622fc4188a14917f17d44e883370aed20c624389988aef15dc4828831061a2742418c577120a20c450c836b14020ddc1878a0a90630dfc4a58c0d140115de48e802d133202fc45f89e700d602044188576917f365c4c38d77088e11044e8832b142920de0f486669063103c2088041008625fa3d7c55512e9199e03481b88c2b049407141b98c2a10b421581b9038d18560d385db0b6210bc60881c68bb7360c0d3452f841a09cc3d785da8a570f74326452987be3442288c3df0b4a331c3264397896e0e621cac5290a4e0d8c1ca83bf02c7186c30a415f9c8a042208bc1170766144208bc51108520e5c08b84a50a5e1024202816302be14ac41b88bf11fe240c46d83f90cce20c2481c3f70a2123fe2b78510906f14442b28e148a230e5c50b44019a3614121cbc8ff08020f344858397080214d408b84a50a5e058c0af852b080e100c6908cb30a2220dc47485670cce231247fc401099e045a1cbc401072e101420384030aca238a165ccd9059523c618e82f7133922c61318dc08fe7124c24a8a6e8e7f04a427e82808803242c1cb840708061fcc1cb890b080a100c20388e3022e1cfc41b88b111d20fd463488f1080122c627f84071216100c1cb81170e7e20dc20288e3095e124c659473f880e100c48188c5057604b4252852f02c6057c29580e9080223fc4744401880e) (ReplayFast.packedGroup 6 0x1c944de871d03c61c7c0d98d4f0d05078e2b283ed112234a20d9c115080a061c00d86f1013e11e42a982b905ca0b9c1748c5d06c618dc30e861b0cae169c2e5860b05260e446268dc50c8e2fda09cc09703b9006e09c81b304e6006c36082e905ce078c048871f022a1c9c27383030e42155414d818b0801078e0f1830391a604e20f1c139036609cc00d87070e4e1b041aa871b0e42166c1ab87248037067c0f1819f003630d40e18de503aa3072139c47102720b8c1738e6a836732fc09cc1b30272235435c4223862a0c0a0f1c56705ad04e60d9813903c60f541aa82e505d2061c2b48cdb04e6088c37785dd0dfa1bdc20480a105220ad408981370b3215c407880f507421bfa111c27319b6078c1aa8023086e08f4111812d0c6a1cec1a187188c6b061c1ea86350e161024050829b04b6190408a871107da379c389464181e60adc6628d368c6b061c1ea8e5e84e7078c1aa827301421a9a139ccdb03c609cc35085dd886e008c110898284e70d542ee8cdb04e6044c35145dd88121a9a139ccdb056e061c35a86a30c6a05942ee82728c6b10dc21a82e505d203c407b86a9074312dc1d045a985c60b9c19f45698366158c15582d702d2235c12b8cdb02720fdc0f1818707aa0d5421b843505ca0ba4320807f07e218d4201865f0ad219c435686b30d4636ec275855908ee311c15a85a88ce30eac6be4635830e1ccc38986af0812028415a81130c6a19be66281348c8306cc155847103c918d617282e901e603d438089230e8116a63548627074212c42d7456985ca0ba438587330e5e1a9c6dd83ab0e56388c49186fc83c716a43498c4f050e1a5c2b48d4d19b60aac338867f0d36044c0f185530802061433745a98d2e2354338818b06aa1a1c1ea84770ab20d5c20e86290c5e13bc2b383550d0e102417282e919b619fc33782b50226078c31a84b10b52261416b867b02d212cc1d0868a8b530a1c69b41e385ce0ba427184e909d61a6c3478563055638ec1e941398cea06cc09c809b0552261a09cc1b306aa265c03f8cdb0d72189436485a902721bbc00d8563118e235c15582d70a8205ac0ff8263038504e60f181388b5316a40ea86408273061c36581390db51b2e277862919ba1b9a139c20d04e51b2632f874d06b61cca32fc35906ba1cda320c2e705d234a41e581730a8207f22d4c2e705d234a41e581670a6a0b5a2d2ca6314b208bc52a444985ce0ba44a643bf88ee31aa1a1c409041a1b3c01180130d6a0394079825b1c7a2a220f1c1e307c20f9c3a341e38d960f6436441b385c60b9c0f1833d0d06112429c854103c606cc36083430e42061c17482e707961c7c392807f077e1c9c2a983e10b4a119c69981db03b233040b382830e0d169617381e305c60cea1dfc2e305ce0e3e238833a86870ba417383cb0e3e04540c3872506aa1c6c1ad855907b6107431484ef132e01fc1a18db91c361c9a1a1c7250ab20f6c0c383550e360d6c08a841d0c5213bc14d8d4a83670ba417384490a82078c1e5871f0e4a1a0c1aa871b06b611cc2a380a105c6026c7348e0506861c1c3938467056a13ac08c8553071e1c840ca81b2871f190422441b388120b941748d5107b2229c65d8627050e18642d781b3077e0e3c53341e388921c9434185410a8e0d5438d80a108120b9417483d50cbe1c840ca8c470c4e18cc30c81e30d820fcc734871f0e0e0ad408c864d139e16a20f1c7250d060f5432f8721188e18a42778195134e1c9c1f884710e3e04540f1807f0269078e2d28e37050e078a4d3c68307aa1c9432f8721188e18a431f84ef0ab2065417182e7134e0a6c4e4871f1a6a119c19f49a78672272a32fc72506aa1c6c1ad83f7138a0b8c173865f067d195e31085a30f6d175e1d88469896e38ba224c6830892195a200c4ab1a2d09d6149811309d20ad42a9847706b6028420483e902723304200859908d209d2224c72506aa1c6c1ad82e305ce269c19d833f07ee271213ac5d70c1216bc2538275196e371422480d2938b1c9c21b80231ade12bc68e49a7934e1c9423384710e4e154c32f807f0672026c0ec81db0d8207f40b9816b1a52109c38f8ccb07c23304383465f8e4a11c4393855308ce269c17182e7067a0f541f683f90e3e1b0408a84e70536197a32bc7250d060d5438d835b0e4206544e286c10cae1c9c66e862909de272c233829b139232ec38f49cb87ce0b8c17382e913960cfa32bc7250ab20d5438d835b05c60b9c238833b067e0f541f8807f0e3e045432b49cf81e2299a4e5c07f02721c1c048871f053636f24e4c2e705d2024438381130f6d27161aa89c50e35078e0f181cb0e0d2716392809b032a11dc1ad82e305ce0cfc19e846707aa378a4e1c3b30ac126f625b83af1c5d26de1498d5e934f0634352491f85ce0ba4278891e86ab12041aa49a38e0e139c048871e86ab0b9417380b506a926766008bef06fe301a4ccc1211a51265e17182e70679264e11b8b0e930f008c00980eb02ad03be6c8866501be03ba4c2c26305a5260e13184b904a205a461a4981963e349a4bfcbd3165e08c45ec427189d209c24bbc78712eb0824437497392e608dc1814973950608b453a496d9cea3a021e3c3c7025525a60cf8c3492c72504444495f83160f6c63f41a183423a2a4adc6e90da2081436e494b806222324a2c25f1bfd)) (q (ReplayFast.packedGroup 6 0x28410481b1035e2d441348b46814306bc12080a1050e0a3409c874e814302840ca81ad035e358c0fc854708e615040b981791a761c0c07b825d0d6103de2ae82b305e6325c67285e907aa0e8c306834b06920bc4189839f07a21d0c3a484b301ee0eda082c6d1017a04140d881ad035e358c0fc85411ca21c52120c0b50e6904162ae8195016a06c41048105193232740b18709003e1cb41ed83d90d8633b439c416387aa08242c64105816a06bc14381630e12399c0ef807f08ce041205ec0bd0dc908fe15b81b1035a06bc104855b03262d445a38b3b04d609b411f8241181109d605e86d1016a0e4413a8690872302f436880b506ba0d6c39842b599a6326413ac3570d0908061f38c9882c706c40d7827d04fe05cc2a0820082330a3474940b5816a120410040bd8da2358c29c85c70da2358c0d681af03f205ac29c84270da238a46b181ad1a4e06bc0fc809d02d6151c69d81b102e61504142853908e60f5460b83a319720fb41d684c30a02128403f833903be0a1c05e87450e1a19ac36281630e8502f63688d63035a06bc0fc85471a7606c40b98541050a11cc05e870f099e1af205ec4090da2358c0d681af03f202742a38d3b08e60ad408c86cd0e9e1c143a5818702260d6c1c884b301ee13ac05e8485181104663688d630a8e34ec08c866d0d8e1d240b1c18704e9046632681630232188435d85a31ab9140634c86790cfa1a340b1868889871ce437d87290e12058c39644a18942130c35d86bd0d8e058c36644c389861c3c267c6f50e2a1c5c15b84b30aa618da261c1af1c8e119c0ee828707221c0c3a481630e9d0e460c383910a221d2a1c8c113056a061c20484e90aa626dc32e86550c1a05942d783911b89058e259816289431d1438686c50e861cf427382930aa6044c0c38400827706bc0ef81dd08ce01fc09d448b88ce391a163c4ef0bc60b1a234c439095d11261558437835e04e623881de825306bc09c401f8252007a20fc1910756107a21ac50b0a4e14221c7c4c3099e1542174ca9711f62a620d9cc8503662bc2172c38506f22faa171c38307020dd45f6402387be0fa41f288ec803f06c40d784fd0509006e1ad820910d1004e00982e5003e008c07582e900360b8c26984df0dd50a7e64d841882bf12cc14f401b8d3e057c1c785dd04be006a1c7c25f071d106e1d98d56874312e412943958aaa106a1c7c2570036159c14e82d282bf096c36b405d880a057a015c02b00b9058e14f81630a550d560c583e518ee18a42778e36868703cc725429f86c63862133c29f04cd0c566f48c64860707940f0829d03a50bb62ad820509190b9617682e506050bb61d1846905da1d04172c3a31a9e0b92176c437086a0bb2181c3a5074e1aba176c3ab0d510b9617182e518de0c4209bc189022a04da173c4e70aae1412153c4b9049d099e08f827c810b159c622402f82ce0f4a00fc02f010a0abc21b84af0046004c075801e810b10dc011801301da0214257801e810b0b8c01782e7010a145c28c833a810b004c01180ed003d00be0178023002603ac564402f810a00bc11585f505c6004c5d58da515a502160178085046e10dc011801307fa12bc0758af0810b0b8c1738354805f00bc1728b2705ce2ca41718b250046004c1338a5700d602142be85850bf217dc176842d00d60c0a042c085150204b4072426784ce2be418a802f163a0b9c59482e3164a07645818b35089a17cc2808b3709aa0a9c58b402f85c62c940118013005e295c6d98a80862b008c171801305d22c8c54080ed029e2cca133c2e905ce2ca4171843700460c542e28c5904ce08845878269163a2c8c5998a810046004c6ec431585ce2ca4228806f05ca2c9c2b9830386320d1c59542c58052110447942a7850e0b1400d81e38ace0b4a0adc22f172901762f6805c812b14fc29a84e0803f0b8c1748c8515e1006e1c7872108060c0c0ad872700361bc415c82e305ce0e8438d80a3054e078c00f86c1031611c41a1833f0e3a01fc18a866e803f247c00f82e307fa0254418434383c60d0c313839483c7056c393801f06060e8448f871f071e1c8417183d507b6078c4184395871e1c8435283a901ea0a9c0ad8727123e1c7c1ca841a86870c0c1d082a700361bc438d80a3071e1c8420182b9068615c2153c15b0e4e247c38f8303021e045408c86c10e0e0ff41538d5a87430b941738e58871f0c0c0ad8c7b0e4d0c0e0ad872705c60b9c1c7830300fe1c94341801b0de20f541d0859d0e410c0e0ad872706061c841fb89968743056c1fb872686070c0c392815b0e4e112474a871f08ce0f5c2b443038d061c9400d86f108f219dc1ea8d4683670e8c328415b83661b0404d815b08ce16a20f1c0950d81056e39283a10e42169c1ea856903c6006c37884790aaa06cc360830307e61c7c250848b18921fd4324864302b6177c31f85028943006c25045a787421c840d986c113321c7c1ec856903661b0417182e7129d078e17282e706ae078a2b4c01b0de211e43418677032a0d7462443a183661b0417182e707f20d5604d833c868703d4352431585ca0ba449186f901e61a92181c2e705d213a44d141e39cb21c6a0d9c1b30e42062c2aa82e705d2078c048870704e7044c14984e90801078e0d987210e3e078c2eb871c83c70f9c0c58555074a317467c841a8367) (ReplayFast.packedGroup 6 0x24c2bb811f0352054c4bc82331b3625820a9c11f0352054c06c8235046227040498577029e03b401d85f513ad054e15785c51355047e26982570a9205f40a98e3304a2125c21d80930aee150c0bb811f124a363c6828d92823f103c20882570a9205f40a982531916094424b8231095e024c2bb836b081e14642e389bf137226ec1c6811f01d1054e0a9836b081e10442e58929191631b44a38943127a23d41c681030fb1054e12b80930aee054c2e381a90a320b841138d87125d0b860a989248353249411a895082a7095c2a4817d036a094c0d480930aee102c2068c0d0b960abc29d83050612177411a8231140a26ac4f089d713820b8406c8d2b0896111c0a7851b043e09dc1ff8a1d091e262427f81528bbb172c606896b12f2175e1bf89648a77095c2a4817d036a094c2e5853b09c1172e12b80930aee181c6c78db112b208944b045c7924a24d411889388b8b08d44ac42af8452089c4bc40e5806a03920b7c16f138208ac4d541818bea27320b7c22f046e26820aac40d081e0ee41b9894282a7113c6114093812605541ba8153061203a44a3415382aa0dec1ba89cd09a6054a0aac15306d6024c074894282a714ec2a183d51b1a024c205840d0046054c1eb83dd1081054e206840b004620f41f1883a8127024c1ea816f02ee026c0a9409382aa0abc606815503020f7404985c70552172c4d885c509be27fa2e2c3830b89172e20588d104be1ff20c0c09302aa0a1c1ea840b02de05dc206809b05520abc0a988c90302097c3fb4181881a102c47684ab0aae30340c083751362171626a8a0483031034205840f11c61fdc05cc18f0171024e0aa840d07c60f5c0c08093055e0aa44664181881e103415788e48127055415783a507ae0f8c0aa8287081a024c672825f0ff1024e0c080930b8905561ea816f02ee05522e3c40b081e1034474836311d917161eb840d082216d41ac8dae8b6b0f8c3dd45af926a137c4a343b987722542282c4ab07d214122d4c00d0cd1169e0198d008b1f06441f38d388b0b161407d839a899f13c46fa44818afa25ea234c4b709c102e607a8596816f045405b4019803219ca05acb51171a08bc580401988d202e405a80190022019c267869d003e06c401081af002212042c780eb1539163e02c822f088a2d0c54480e5029604b452c85b5034d133e0d883fa88d3007c15580b5013a1ba437682070042004407584ab153911265b18afd045e2d3205ac4cf08921ba433980b50db9112622484688a2b065406344cf899e10e44e184ae899f1ba4339835d0dc90fee5188a3f146902d604e809f040e11e400f828701690fd654e8a89045e29ca05ace6f016a333a156c4cf02a5053608d8152823f047c1fd887c823f31a41fa887b055a21ac1eb87d904be169c68582870c6617ac08f8515029a0792179c0b30049047e61682f3050e0a24430858f023e21346ad82030f05169e1d5825f190d168e28c84951c0e319a2cec1150316236a2c6c35b1bf5020e05f8029010639fa2c2c399186212ec10f4573807635aa2b4c1ad099a3064248845988c210ea009c01308b1022600980888aab004c4854545802624b229ac0130a8914ae00988fe89f3004c27c45278026180a292c0131d2d046e009811a8a23004c753450b80263352284c0131d5511f6009847c8a07004c51d450180263452053c013014d13b60098a5a89d7004c67744cf8026303a045c0130115130e00986588967004c621415980260562258c01309d9128600985248917004c5d140ff802603fa012c013004910ee009843a886b0a647018cd9086912166ee807c890303ac53944378546039205ec0bd067d0f3e1e78830884f06c40d686388277062c09d42e587060b92176c47905d90ede143897287230a6446e42b587623a8a082c4390209065e2b38984824b065c3d8405f824a017a08bc117127d0ace08b89c6851b045c47e427d822e27c213ac117134909b608b896684d7045c48a4269822e27d2133c11713c5090e08b89ea8483045c4fb423f822e27620f5c11713dd059600981e7013a32220b1c2931b9104f60c58c7e8277155467f4139830a1eda094c18f0279048614d8e40823311dc7044105897a198202ac0b300a903de0c48e48809f30ec02740bd868a0fcc19340b9813a02e410182070e4502e6340809c803f10dc00f40b787c234da00fc01f01721b7200fc01f0172027415c81e7036206b40d786ed0db202f42ab8129016e19cc59c8991168a2d3c04f8193023207ac13585e90bc205946b280f1048612c412a86d4817b1bb414686d8803f1bb40d881af04fa047c05c801f017a0a5c35f40bd8536007e05c81b1035e09f408f801f0dba1b8435b8557031204ea05cc129189e1b9404e81af0ce61ba43768207032a11e41ae80b90db203dc35b819b020a167405e8c48820b0f541ec86e10242055207bc4e9035e0a4c1f38113187230dc05ec4671d1902e61ae809d036206bc1338c5319ba1ada05ac07f0915027636880bd013a38a413a824106b21a5204ec6d1013a38a4339409d813a02f436881b1035a06bc6b181f90a7215040b9816b050a1b6436e82d71a9a0aac35b859b0dd9028607a8e2a813b02f40ca80b908061b4405a81ad035e157408280a1041203dc15a8c9d02c6358c0fc854708e6027469d823f0df503de36880bd020a)))) (q (q (q (ReplayFast.packedGroup 6 0x1adc1838da11d1615940b4816b02da0d3c73d869f098213542198497058a093463681f903ae1536545854d14e51ade19e8da10d6e006423785110d7235b41cc81a9152d1ae66d08e7a8d6f1ac408f82f70d6b06a473846b3857e12e422a46b196de1abe2fa8b008d5b209c23d88108d5322f465e4649857e1922353c98119591a960c181f1074116b635285ad0ff51a961d388e686e324341d589771bed03ee1cf839901f60dc2351c5470a82128c23e4635867e18d41a2437b86f6300a12ec7d710b2097443446a18b2e256a34fc565182e130421d816d08a91a5e5cc869716e20e1c5c8469d909213b4292469b95d22b32292c5a9001e1494424469987fe0cbc02f80a68d2f0e141c18b728d2b081c422458d906a1dd41ac883e823f37f443c8dfd0b1a047a349c4dd0a15003e0078b3086d7013c6f840d781ae05041b5469184c63982111c3b7044502861d480a08b3b0f6c2ce45058536141233cc1911a19004e2cb80128987165c261449f893e19e227ac35b1929017e27a805e8b2f38a400c405d830a017224ec93700c1114e0c28d1688030a6c200406d835601b2228c18f0b2d0b7e1048e6e81a70b7c06944178522105a149c29309391036229840c80df01bc2fa845081af039406b836a850708dc55f412382460a0a347c3810d1d01be5a58be116822f7c0378be28d1b1a34557445195f21144595415182a22fc2347c38515e505465928b4117c605445a5468d86ee2ada330c661156919ee24b867a8cb321bc30ec25f0fb912161288e330915093632c81ad0499029e01280a70909074e0f088a903a511ae182846a8a1738cc285439d88220e72141c01f0c3a0a0a345c0df03051a261138bb28d0f1f0c12f88028d0b1a1414a828f116d1a16415828910411a0e445829b101518760e8861d050118862f68ddd0c411a064128e848cff2f2433ec5f5162d04ee149813a8cf71254071467984f6087233bc21504c90d961b283fe8ceb05c403e848a8ce70dbc0d946718506048c2d3827e8cdf1f74437825d10b519b644087e10752222a2fdc3e507c6203a1ebc3d71079114657b8b27165201be228806f068e17ec6d1466b911630bc439466995fe15345ac466194fa08d4572465f831a1dca32cc4dd04a105360b5814c8c430ee43104657860e30c4636465587da330a1b3c3ed1b290bee17d83671ac113ee14284f789ee13ea29fc5470a721382232c53f08ca1372328c4fd1be519363bd825b0ea5180619086008c9313741294647809a070a321c1f104a9161661585848c830eac1d387b48c730f7446445b587ae16d231bc1910eb113ee27d843a800302fc000463587863652310c41101c5137625e843a89a3117c12944c5898a134412944cb817e295a0bfc4cb09ba094a068c16d02fe03422aec16b19cd147e2af851e8237070c08d848b030504a62ae81288c3b086421d461b8a220b82306c19f019d182e72185028c0f0ee421d460381b200922fbc55f096214722f9c4f90aed17b60b6817f019d175e047834100f607821e5c4f9079510b60ae842d0bad1776220844515e90576061802d02ba172a2ebc0c300d636042e5439b81fe0e6a2e5c02d1291171e24183b88b8b2cac2d7cbfd045e2eca2d3c3b9043d15de22f832685b7113c16d43d189f20f422b4c2371539154655a8227154915361188227169d049e09381230049088e1118a788a930eac63e454380a201340c1453b86ae1d82299c3b118d1146e1ce80fb01d512ce259851b15d60e1c568451b86f60df456c44b395aa2bca250c18302360aba22cc2bb1306102c1dc84588107020c680449b8106169a24cc0830ad10ab604182ac871f020c1c74491810614ca038c08300e1115604184548113020c044448f8106240a217c0831b9d10460418498881f020c248440d81063a22205c0831d510ee6041849a871b020c6a0436b8106340a18cc08318810b8604184b2858f020c60c42c581061282157c0831825035604180d484a7020c2a841838106060a07bc189052a0b1c07b41a983520eac73b41a98fb20e943ee41818a2213820bec083027e304a0b7c48705890556217831882a730946d1411f86ba21da076c11512bd024e15283fe810705bc04985771b36020c08f83a30b5d020e041816f012615dc0768d9b02a903b60b780930aee366c076808306f22542076c16f02a6024c2bb89a912de251c0a780d901da00ec0c0416f82de020e26a808282df054c049857702de05f44bc89ab12a203640d48a131ade24846db890904a603b4096837713ae0ccc50e89f908820304001425380760ddc4eb41a989be020a0bec08302fa06a426f89be83530de40b7417d82de08dc2eb8237124a054c4ac817781b2362a0b7c16f12d6281411b89ba82df0d841b58c0d02a9020e08f816f136a020c4d6823712b9020e0bb808303c2047c0a9899f126a03640498d6f0aed05de08f80930aee146c49a4083823e257449a8153133e09dc2a4817d1a56094c6cb89af01b215344c781d503ae24444d9808311f200d40258501197905be08f8153133e05bc24b80930aee12bc28c85c682df047c0a9899f092e06c404985770a8605dc6c78d93050612bc0e8855482a7047c0a9822d045625e426a895c82a7082c08f815302de24d426a83b882df024c6cd857682a7054c0b7896082a7047c26a89ac823f) (ReplayFast.packedGroup 6 0x24c233845700f638fc1838061011306840d481bd165501ee12b890d033e01ec12f88730efe21c4434855309ea11dc3048488806b00bc05480bd1c7e004c13282bf0992136c0bf8093006a1a840448307195a0c840e940bd81260dc40094035861e00bc01a80a88157198424b8550806b004c04986a106e206841328307005e02241978cad063a32bc0748ae3006a008c74340a9978e17d458a40938d6200be186802e80f7157c00c830f0a2210ec25684e0805f0c3c0174079897e1f7a032c2bb01ca066c06b82d0806b11c40f081e5054a35ca017c079060e00bc2148035002601940558cad0b52003c65e8901042e039419785670d2230cc0b48061035219fc48c864d06ba250203cc02f085200d40328567186605a429b86b480cb00bc01a8cc9005e10a408f402f849a17b471f8ddd005e1aac0cc8ca3002601941838cad063a0d140f081e5012635ca032c24d00ca018c2f68e3f1bba00bc3558199006a004c19183070d42241c28185470a720c84270835f004a125c72e402f864609340098327005e097401783451c7e019403186a1002610ec0f081e500f6365431a8d9b004a02f41f88615043201e2017cd4f00ca018c3508e3f006a004c22b843b0152125c01740a99c7e0c1c03086a100260cbc0d4853f012a02a465e8c6d07320412193c24d006a38fc18380611a9e0c960d4867e8647093471f8d4f060e018435a425d88c60782126c24d033e368412e8a72849b16a4009824d10920c8c1a281e108c636540e580bd07e201e2191c013065e15bc08f424d801e16a40098323023e36842b083451d16159432a83ed02da116c0db83a904990c8e00985a9065e3a6422b8019006a1a5c21d835f0aaa125c3f98d591b420ac42a64303867a2a2a10bc1e108c60c0a0cfc307195a212201ac4df0026085c15d85671c4a00d40cf860d014a0c1c71f8ddd0d56018426a84c9061a05fc6258327063213e401081a91b6e0c92142c29d1ae505fe22d84d0806b085c13182bb002616a4007803509ae0c2c1d8817f1b420a14353831d06da0c8c18142ad8576169c10d8657043d00d610b8307001e16a41318013050a1a9c01a831f063a0c0c195832f09aa0ab450880e112661a3c33343258ce624ca156c36d03650a1610b8013023e18941b3832f03c1035e0a082ac815702ac3064035801e0aec01a80e500ce066c02380d706a614e4646421784ca12e40098307050a38fc0318065084e085a142c26509be0c3426a8013050a1ae2191c32f09650a1618385a9109232b408f83b30aca10841f683a883a732f40e94217842e022603280631c7e377426a84db09720afc19180a5064a01ec044843b06d232f41238c9f0a82210c142836503b90dc626f8265060e30c418684d509b616a40078849195a0ea46db81b30ce60f0c499842106e1085e4838cad1bae11f465e8025042e09521b4c2bf1bca171c12a4323897200941d485f3064610ec1b48916879f0c3473d43a98aee292c205417f88b6117c0bf43999bba0afc0748caf0112029429583ce867b29cc11a8a9c84bb17d4547424d8b4e0fd2009c30f0025056e6d08153959e17d453e41198f5e21ca017c57f0499004e01781a10025033e07481b280270c3400940a78816070a037c1cb0561017e581815b16a5004e19f802f002617b4664840d067a0f542b3819f05ae0aa4155829d183a075c14384c904ae32f44b484671c7e0c1c0308e5900ae120c12984e300de19b402f85530a0e196c32e85930ba2168406780a710b6202c62a8862819f1f643e98d250fa1029e1d4858f100d017e44487df075222cc475883918aa22ea009c501014e004c350802f060e3964031806500be02a635084671c7e17b42de80a90da60e8433f87e704ba046473c405f8c16140c65f8de5067a11c402f40a989920e6413240a780261a84017804b0d5232f4054843b019e01940cc81531d0607740538ccd06cb11c41584153805e32f405480cf0332019435480130d4210ec636804b06c9004e00983070a02054a02fc1cd004a017c1ff4501805e0c1c71f806103510e661d0825509b61034303424d8fce09741ab866e802700bc65e80a9019e0664636804b00ca0cfc19e801308e209341b2c0e90209093665e80a9019e066402581ad1d061a62082ce3f193e14040e6862109b604120dec5f517c5054e5c38b0316e22dec5c08b3d02a6255a017c30d0d3e0c1c0078019005e10a46d08849067e3a4419e856107da11bc745843b0a2205a40b5839f06da06cc26a8497049a31b40fc81d703961a045568a79044e2a82017c69f060e006419f833d1b4211c423785450a2206f426a84cd1ada124c1cc802f109206a457081c786a2047a017cd4d186600bc1ff41bd80321a7c183833f037a1514238833d1b42003c0e385670d7a35341b286bf069e05ac16b81d7035201ba35fc019067e11bc288833d08e2071c2b384e11a9a0aec2a283ff09f20c647218cdb0436047c6e8453b8ec614ec3ad465799b6390a1b2c365072d071e42486bf1862018413281790a7e07fa0decda1067e1a7c00c81bd197a195c0f385450d7e133420781a91d06246c5438ad3038e294a35fc673035224ca03bc34f069a32b40b5817900ed1a462b384b90d211af625c856704c6260c35984e10d77125c21d41d383a6095235bc8a904411a7e186833f0032)) (q (ReplayFast.packedGroup 6 0xb04206854506223a2c2b780e9009e059c0b5832f007a01f40904031812e11c406a8c4f0992006401885451d1605a410c4031812e11c406a8c4f0992006429a843b1d1605a40b581f90396050c018839881ab313c00c83111d1630f40b38381079d025e06a809701aa026c06a81db003e08b415d84df09aa136c26484550a8a023c04c8121033108b606a81db003e076423884df09aa136c26482650d6610ec047809902420f24188848b06d60866424814386da050a090c52705f5035640b80d4818703140618a1f0bea288a06ac4df04ae11c406a82bb081a135426d84c904c604820ccc0e9064104866a680e9007a006421d812103520bec00e831105ee047c1568dd08243086409040779ae601da080c3570f55035626f881708e203540eb819904ca136c359810109aa08b434b4101909207ec26181011c6a05220ccc0d504ca1354123819907ea366c34b422d9b3639ea0ccc4db04ca1acc12380d5057e212400c84d5033224cc33381f7870a0f0a0ccc4db09aa03a40a78141028e0b8c0fb806681ab03540cc826509b61acc116438189ee0a02116c3811ce106660ee80d508e2099426d86b31092072c08081499092349c0d48219023e0efa06ac4db04ca1acc1238c15099213540ee81990d2e39ec0748311029203546f8419980320afc42481f3045a06640d443cf8d020e62098c13114a10f2618882fb009d0f1e5b38b8d046e2c021e2cad9078717d454142199ce208642fa84cb14650486090875282cb05940fc43bf8efa1e2c20b8786877b1efc1ee87b8876f1a5442e439d833a0fe462f407380e6083a0abc3f902ad0e66074882e82872d945b6838516d103560da8927039607340f981f104a6050c0c180d5078d0e06132810103510dee144880086e30d3c05981c086cb2c1c2fa8b7685bf008c05483650ee60b7c41f42559b5203ac24580d904a90db613282550cee1a021abc35706ba1e921b4c35b11810d9e29d87ef06b61fea179c48304a502be05782f285cb0d5c3b841438292050c0c140ff80fa03fa171c2e305c90c8e5ce8a6e85c70b8c1b3838706450d9e171837b17e50b964ce82e517ea0ddc60243658c7223421afc84107ba20ea1acc5f517590cf607089710cc90cc653c85f5158108b6198833d045a264a19ecbb704562cda198cbdb174a08bc58e43278b1a1dcc1ad883286470df45f443218ce6088a168c35d074a0eac3ae42c589f20f4a142c3e91015097606c842e849b307c534424990de0a5c44541218f161e1c09087668433292405f8a6c82771e1c3b3878b02761df210bc91d0efd083e4528e650edd07a6731833e83a705e433a41bd830e1d820d0c19503161d420cfc419174e1454678809f1095066e1538044833310ec293839c82ff026401e412b802e04aa0a8ca8b02a22a5a082c105173d05f61958310819706bc07240c9961603240658b6c82b728845218b5a82570054095854282a705a463241518206289a0a2c43b01f7117423082c68107020c07d413f846e2efa022c945008904165e9822f162903ee58f8df900c1039626684c105c2103c25740dd88f231aa06bc22915f5032e11a8afe81932c2c5ac40bd9ab230ac39f40ab88fa0d32054c02307c60f5a016cd5900590296656883081270de453f4085810a024c3df835b11bd024e1ab835d0f65020e1d88c3080df0ec40304067882210ea031cbe7045e2ea2025c56d1b3901261ab83be808f139c2ce403386ee2b1a009c1150779003e00980971b42003c009807f061a039a007c013001e025c00c400f8026003c01980cb019203540314033801e004c019806f00cd003e00980970106004c183830f061a00cc03380490096003c26684d500c2011c71282d303aa076c0d481510bea2a02023c0130066019c025804909aa0e8402388490d3a24340fc80ab095a25140ea8aad013600c2007c0130066019c023804b0092003c0418307061e0c3426684d5098201841d08e5b01261ad4712819d0ade0fdc19881b7069e0b140fc80ab03aa1a043344093802600cc033830d061e012418380611d161ad2041c0130066020c06580670152029400980330106032c033800f060e0c3c0b48061061a06cc3398c63096a2c34049856709c20b3c05e409380260c3c019852504ca14fa041c013012e004c0498033010605f4183830f002600cc033804900c2020c007830d036619cc1b683c9078a0cec0ed80bd876e20ba055c0130066072c64840a9828a198a052c30f079d022e29d835d0b81018e031808a812705cc064849a80df01bc33140898a8e1192042c7c111de0d64470407b81ba1a2a037c033027e05140414065835a09242504035806a1f72022c7d104b21f5201ac7c30fa6166c3f040319046083c14d8030805f078403781e4805b29bc1584013861a022401a860d014a307403d8035005a095c664802d005e003c2d48019006a095c009832f00ca054a016c013005e0224197802d178e0c3c054402d80260cbc01a8c1d197a0c3c0498307005e004c0548bdd164229ac59f802d008a07a45a48285010902a62fa8b2d07022caa022c0450896176c22284d517cd0226017815a80f7085c0094035861e0c1c01a8e3f00c200bc044403580f60d1401a825701260c1c0178013033e36840f0866118e60d9c26080fb035202ac540407b861e00d40098313005e) (ReplayFast.packedGroup 6 0x16042e5832b1761000e1028bbb017e01fc0018bad00ae0c241998bb71772040c5da80cd1742105426d84210f0d000e5888447000604b40748aaa840b02fc5888029088239fc2dc85830102076e003865283a70a6c14b8802838f2a342b48a72838301ac5848ceb19c506f62768e5682af031c28a808c803f007c0ab419f804607920ccc041024903260648a7a82b730ac6ac8d30814b056c052417f822a315a0bec0f304b619e2052c3ad05ee0f34052835282b70bdc29c8547075a2282010c00f01990046008802101d5056671986bb049d055e258851e8293081473682ec82770fbc2124125805216ca06ac17301a904663468ab881ff0cd417440e59ce60c62071c4f30a3d00f6092803c811b0494046818d0f5503560bc80e3015d030e0c281bc8153219442382070ef90236092803d0fd502160ca819e80e730c42c2406181aa37bc1ae8368807b065431b40339b9a1f22018c55114f900b62fa8aae804711c400780a9004600cc0eb8019005a0b647458e9102ce11bc2a285110062106a016c0a9004600cc0ed828708ce00642a28073005a14fc24b80c302b628940228c21035100b6039803303ae076c01180a900321514072811f18760ad4424803d09261254030802d0352021201ec0a90066075c61d80ff00e621240ed802308de006418180e9029e023401e80450d260bbc35a40ff845a37c40be40e580e600cc0eb81db004602a4237801901ca07ec4248b5b0d62011419582ef03a5039600c81b50862249c07f80830352039408c40738066076c01180a908de00642a285110552159c6a484e102ce05a4074849505160b140d4807282332ff45958235179d03fe2ec836b049638b450d40c382321e1a054c0230066076c143846707460c2418784d30766030c07f8659023202a4358836506ba12ac44640c385520a74074813b0cc2030c18141318bf60a14445403d807a056c3c341198f161ebc3a940ff82b61e2c3c383e3042d02a6486825f0231018614383d51b3605443ea87530fbe334c3ee403198b60ac2011c03309aa008c154803106120c04019832b001e076c0eb8019004610a419982ef01d2066451281a901fe0182039ca25033100ce2388032807b2d7c5ae841516b500ce03980a9007a006400781b7042212bc0ac81e3092e00cc1958333066e0bbc1e5835103ba0734242804502b604c407489df06ae047c5e841319d1e083a019c03d095e01cc24b82c10152006401980e9013607742698131054e07cc072413181d2277c257849703c6084402281310016070c693811f163104c61908324806700f40db801902b212bc007807302fe04c401981d9011e0f22019c131001e00f40bf84af092601cc24b86310152078c0db801902b208440ee81cd090a0bec02280330d4e0c442358157001e052454540338d0200ca098c4d3007901ce054803d095e078c24b81c1109201145ac8afd04562d32019c07300662ef2064c37714fd02a626a803c810b28941ab8b9080e72f041268072807b11c401e80190062008c19b832b11aa313c2b380e906660b5c0b3816b06020f441a78085015100f601e8092815304c40548ae2807b071c00c803d012a11bc2a2851104320a0c171403d838e078c0748da90612026c0ee80c910921bcc01e81cb0cca036419141c788de0cbc00c85110836078c0648849038e04fa193c80b07561f0a162c32f058a0ffa10cc03b0ae60864075430b90520a3c45a41d383a60e8217fc0931b3e1bca08ecd3f012502ce0598cfa811b023408e42a185421fc217cc5970a690b960078816835b06c4301411b835a046a16fc56708b10a2e1d8849c810b08cc6918084815302a41af41998ece1e1c6e587528243066409042839c5a1bca0ccc2f9033103fe0b8817901fd08ce2c6832706ba16341728326826304c4571420f82b6083c556421f820628b20d0c1910341037e10f821d01be31820e0c4bd01f90536103879e812705340498a7904662a0a0a6caad050629da09fc13f12fe08cc11a8b1a827f25fc09f8b14812708c411a8acc80fb087c091821c80f701ec10d40738a9e1db43d1828b0eed01560498a8280470cf40188471065601cc0eb81db0382119c19982ef004601f416f811f003208b41748a5f06160bfc02a814d069d0b7e03e81c100e611c4018832b06660ac4654896d153101f6238803108ce070403981d706560ccc011807303ae119c143807d1876047a011ca93050e01f45718023054637443328ae506fa2b7a011c287056232a461d8ae301520b7c011883f08ee20ca19ec3811d3501ce0e0838100e6137c174407389be11c4018833703ba07041c08e8f00e621241b6833d04450e06199803086e30824467436d8d362b22116c3511be20dc2098c13115890706018832b00760ccc00c830901d23a4426482650ae603ac28d8255002e07041a881a9023e08b203ec07d0fca1ebc3ca43578b6a0ef2190c4bb0a350ab6210855d084508b65fd8bfd06fa2fe2018c00f006101ce34081cb00e5086606c84a2833302bc1a9406380c62c820a1c1cd02c9048601280af0c01040674880e881ab04043d640a582d6305a04bc855111a081c3c5407d8f3a1e62027c4c3199a059201ec305014900c626f80311d22025a018c81709aa00642388097006200f42148545109203a41fa8677056100f60eb81db012e))) (q (q (ReplayFast.packedGroup 6 0x11346b483b512ae17bc2fc831b00d6302c52e41439b360f1a05aca93016a2c040a1818316b5050e58084d7171a050c01d8b6f070e2e246cd823716cd060e11a85331719050e6b580b59526050c5c68b850306050c0bb80b483070dfc5b7414389ae2a4c5808b5b0d5e2dbc01d814282bb089c5a84143844e36245a8414182862ad2095c3a100890316074800280b72c141178b5480af015c522867d061a2f2202bc0570cfe2f3c52283011796010c58b802916ba0314102805b085611042ba8bd50ada0952045c08b06cd02ce0a081470305000611a800080ef32b403b403981360782016c12b0385009614c820080072ad40168aaf00062934012832d156500960168aaf0006293401c831302ba2aec1848ab9060210545588347004a3a6c43b40259cb202cc6eb834d069e0064012847d02e605e433d853e82bb00b45578003066a2932001c003145200b41868aae800729dc545802d155e000c2208abd06562acc216834706022ac2001ca8b005a2abc0ae8ab30656000c55e402d85d600b453b41c989560a2a0afc3e50391001e1d3815e800703042208ddf0ca616e4003800284cf03d4708425585ea0d1c1958bcc832b203440287671016065402442218076125c6d283fd095d083e12a82be83630b6c35b40e181c2168a0c5c3710ed103e6143808901df083c42440898112200c147885e81130a541bd401d892e09dc49d801d031501c6172851700e2146424b81b1054a088410e80ef003a099c1a04071854a34f424b82210556075410e80f9002e37b40d88269065a270c044824108fa02740d2807084d3125c110801d0a3203bc10e81b10676099e289850f081614241d4409d83ce027427640238046346205dc0230175090e01185708483144c2878252847f142418c4211835a12120f5c2fb038507262ac8e0d1c9d06fe12381be822f0b8421d4023822e36b401185f504d9008e08b826b00460c041594023847e0acc184830d03d60a340e485ff0bfa188c30282dd04ce0ca413e8023025a0ad41ba82428047008c202840307d60dd427f82110485008e011824104d609a413a82431816045a13ac37f066a0aca134c27d04d20902011c241004609f4134c38705660c241c181ea804709040118269065e090c136831704ea099a18bc409062d09d61178274865f0dfc1598379061207aa18bc43d062d008e197802284eb16ec13a4331875e1594234432f84820ce419b82b3070e09f20e4c409080e0722115c57f00890816021820482ab01ac0aa411983263282064c119019208ac1138aa8837306e43b74325864a2ba414542f394ee0a2c1178a9e842b19241798de109da085427d432595da0a2c1be8ae6864703a40b74005800a123a072c00501c901ee002807a85e70014179425d800a0972095c0050255032e00280ca81f7001407d4067800a019a18cc00509890c3e002861a85f700142a1411b800a046a176c005071d0ba6002849080e3001403842e1800a103a16dc00507710b1e002838c8583001418c42bd800a0b8215dc005058d0abe00282ae84a700141294183800a060a142c00503e612620a2c005035e051210fc28f02dd037e06f8c788287087c570400d801a050a107c1cb03bd050e00e814283d319844be803083b7156410741d98416260a0b7c1d915822b140f48acb03b62b0c2268a79061a28ac0b78a8c83b70764560832d03b22b0452781db061a28aa0edca7903d22b2c73f81e9159629e422085b90b062b1406081db184d008e010802283d30cc4011800f1ba507662fa8a78833f08c41128a74809f072c027417b8412337a0b6c4471609039e220812480670764726803281a30b94424400581ce0c340cf817b0a7a05b42a582c105760c04184839f000a034460b8792833f24ac4aa819f131a36b448780e7124e13544cd8445061a23dc4ca80410509067e0f4898b12a624aa066c0cd033d07a6113895483730a3c3cf40e78372039c03f85ed0046039c03f82bd058207a20dcc2db0372255216dc2bb1b5a17b41608848815f02bc1a742bf94c203045c54255817e031453841bd821e31820c8c43305b5062e0d781bc82ff0f7c0bf408d87c6064201ec08d082600f2061c18b0185019615f80648023004412a42e3857a19c216fc2c10d490b6e21c82fa85af06bc16f40838762020a0eec4e707b20eea066c1e5019a07720c8c19107560e52162c07f19a10ad601d8bc483b306140c381890eb1033600780cc83a7074c4398295101d03360ec80cc8553183c0d6428b878a0ad41458a2f06022b6c0218ae5153a03145418029040a016c21585750ada0aa215ac30115b62b941458a2f153a2a0c02185dd04090aa617a83470551012e01481a71b4e16c41ad804a85530cac56e412582060492145ca83061a17d456c4001844e0002142c0c10ca505562fc856d00860d1c0aa82f484a305e41288646850710fc16d424f876e1dea126c82d06e21dba0dcc5f50371092e172802280e701cc1b7422d83ea0782064c0c9150108ae064822715460ddc553421987aa0b9c442421781b210dc695420f87560d52102c0c50ca500065ab820514ca003c0008a40840b08140078a40840b2d5c5888205175e010c1078bbb066e0d62107cb110882194c0628bb4840b2c4418083588007160c613400196220d640018205177602fc58880010af2) (ReplayFast.packedGroup 6 0xade172877e856b0b943be42ad85ca1d5a152c2e50f2109c6172878084c30b943ad423d85ca1e9211ac2e50ec908c617287bc844f0b943d6421f85ca1e1a10ac2e50ea90806172876083bb0b943c541d785ca1e6a0d7c2e50edd069e1728750833f0b943b5419385ca1dca0c8c2e50f2d062e172875882cb0b943d3415f85ca1eaa0a6c2e50f0903f6172875e81cf0b943d4401985ca0062008c4b90021039618981dc81c7062c10f814c80270d8400940dd87d2043202ec2b700b902fe0b7819f000502ee28e849f0a45020e0e5881d1cd1018e1068259051209c46b34055851e02ea029c3790515013e02a8a80809b0ac4340816e809301142a380fc807f0a940714029835e039427b8ce0804303740248896803f137410a400b8016007c0108051009a0a4a010c02106122cac01484d5126216ba014c0210612015c595802902861a22014c309046a2ff2010c1010602020c0d4401f8016007c184803b1b360c346c2803f00ae00840148a2503ae175c100864c807f007c6c28d9b0ae6008400c802903ae00fc02780e9032636a4729404f807602d442481051202369201fc30900760ab40068301073606a2014c24b03c1007e184830109aa09dc2e283090ae60e5c08081a88017057c005801f1a4d002e15f830502be0b9400c800b05fa2b3c01b801f001a0be40c8843a803f2c8415f8007003e2f1c26a8c3d00c5007e05a82bf060e291c1258be5088200a40d385b70baa16e42bd830517c6040c15e846d04122cfc11e8260801700fc15f830517c6092c5f28307148e002c5f384d5178e039c590400b816a0afc1838a4700a6057c005801702ca013c01f824b17ca129421e8b210ca602fc53581d501362f5c0f1801f0d01066601b81ac82bf02d417288491642057c11a8231044e2f9c5678bd7115e2ea20afcbc7049613545ff8b21057e0b9405a83071be2291c59f8199056a0e8c6d380bf14d6026c42480070852081c4b1815f0ffd0ad615a82be83332c8412584d517fe0afc1838a471be2066459f42bf8522137c0078311178e134c5f3823516410af667a86530206010c5f1830517b90ad61828be2856713d46968c46855f0a5c3f04223863e394a101c0371ad505361018893029a080c45c41a383462b3a0f1c1e3019b033415782b309be098c1118c2b03650ace2b38c8e855f13540f140cd855e03340f184d509be098c1118c2b06490abe1258c3e819b36b406642a185421f2412c87c68543097c12d881a853f12b404e82bc8523003c188423b909202d210cc40b086107de074814e83b30a7c67441a383ee2b820c3c7670f0e0f9c3c5414f853605ba09dc0c30342197a02ec0f30045001e3ef805d02762174079825b1b3222242b28007050e0a6c14b880d191a21c2003c05d0fbe04ec42e80f304b63664444800710e2061c40683f9000e21c402e87df02762174079825b1b321894444400780ba1f7c09d885d01e6096c6cc88890586155c0ec845104ca20341d180031aaa0f540a7800682771f7c02e8291034621c40ec880d05420ecc09d41d984be12ac6a285e50b9e08ec2f1863f0bd216842ab83e9086a0764086413b854215943ef805d034621c46a285e30c7e0a442558d55027608620d1c2a1034630d2148c2a100ba0a6c148880d073a2192150c05d0fbe222404686330bd63514438823f10ca0a74150829b11622032150c7df00ba023431985eb1a8a21c411f8865053a22c4191423f895613a414885d2800f01743ef82e50f12063430f85e90c5e023444485e30c7e179430b8bc307de221417384a50662001c43f405d911a34f43ef880d00ba21c42a489c31111017644682ab047e059c69e880d030e37dc3ef82e50f120c8c14788651aa6319c42982b9013e065c42e8c2b01e6096c02e8913110908fe4468d3d101a061c44483e51bee158c3ef82e50dd20b5412b8263064621741478e2310ca047c23884f3047e0a820ecc50509ca18ea0c3cc4f0fbe0ecc155829d10ca22340d182e50f12061c21183d518aa38c40ec885c84fb0454136424d84fa337a0ddc4b50945005600580150376142a0c5c18b04990aa623b85591a5d062e0c5881484071e3c44a82030f410a4e0598662847b08f458f428d852e350a0dbc3b11835041608281b70b7d08a6179828b046a08a20bdc17b04fb380465a400983de00240f6417f82fe14b4133414b83be052c0f0427b8602375a05bc29b016d099e1d38266832312ec0c8419b84ae066a114c22914e909de01b8d8884eb198c01b82a884db337c14c8cf3027109ae01d82ae81af314c62340018892000406b8b0684d30fa4149425d8efa217c104886484ab05e43214037849600dc01d81e51b360d12117c567032e260c205827b04b9088631e8ad6836f000408240af9cb200640574101876604020c9c0e91a7a06da0c1c1930412060a102c3b105f9080625c850a8307155c16582e682bb0d3405780d90d4503566d681e4815702ac1a78495092e03520a1c49702b902d605a8a92824b34f407440b5960202d45c38143170a0ddc1ba837916de2e245c6833306020c345c58b7914721104021812509aa2d6a0a1cb0102862d6c11a822704622e345a88b67092a057603884ae8287050c26a8b8d171202d41c18b868287050c58084d516b635b40ae818316dd0576580822102b9060e0ba8b7f1716)) (q (ReplayFast.packedGroup 6 0x146401681e30fd900b62568019013a1f3c1ea801908e61f741038d46803f0fdc01682951a7a007c01984ad0032027417083d500c200c401787ec806300b414a801f075621ba017c7eb03161f8c2ac801a805b34f41fb8326803f14640f140198a32143418c8eaf0a1a157c12984b705da0c6420585191a7a007c14482950032207c40c82590059007e286831905da34f42af840b0a32006412984ad00fa12dc00f830a805b015c1d283f70d09007e07480c5044a0a84554828f074e1fa200dcc5308390066205825305c6074417a4017800a0212008c36302c9002e01b80ea800b00140688567000e01e400881850016235c16982d9012e0a7418d855301520f9c0b184870b35002e00280d10022095c131824f0016129400b828705560a7404b852f0151005e00280d100f2098c12780f304ae00440038c4f06361564649400b800a034446a80e90496002c0028011029e05bc04b828f007e02a2008c00501a2001c46a87ff040e0af2005c00501a20aac0e48096800b0014005801b0022132400c401189aa0012005c00509aa03a4008800b0496088400b81a280370044005800504c61354066801b0a8211fc00f81b3006e085c0dd8310803f001426a800711aa0044005824b003e088424381a2803f00dc5e2401b8ace001413182c1019a0b3c66d88d505fa00b417c8067000a004400584d511aa033a00cc2651a7a0cc412581c9006e09dc04d814b01d6095416381e48023137c002400b8036001400582630972092c00f83310032067474884d7039200dc0bb80111af2052c12a80648033001c002800b04c60c1c01783a3074e00641808c30805f00140058263060e001c164801f049600bc03f80f90662006c12b83011c72006407a83e9010d007e4e1801b800a137c1808015000e0014005826305ca156418382571862028400c400b803e001426a84db06020bac125801504ca235466d80cd059e002c01881e1066a006a018c03d1ba1007e0028e2504c9006e5718dd10176056c4b6401990d6082416a4017890e001a00accad023d003610d80170385001600c8d27000a240466d82d90d22047c00681e904ea0412006c97d01d200c2002c01905f2001400a8547001a056402280c4801b0054006853e802b0c1c002801903f607fc0e281cb02f20e84095800701120974164818900aa0824710400d860e001412583b301d20724001833104be19643438007007e076c42f4005803e131c0028d3d06620064006801b008a00540cd401b860e007c69e83310032020c00d819d04ba02e401c401b803e131c0028d3d06620064006801b054e005600a81990391006e00f8d3d066200640418d2700a207ec0fc847301620814003825d0172006c2a984e910ae086c10e82451ac221aa028c01f09b200640418d27007a006e003825d01720adc42b801b041a2e7a01ec07b03ea0ba200fc0051a7a0cc400c808305f214fc0fd81ff038a05cc0b5817905be0bd46ab803d060e001c12e801f007308fc437401f80c6082415f4005803e13342698d3d00320be418881171b0e1254183819b03ea015c00183a7075600dc0028321033a21f200fc01903f205e4125812b0296000a00cc075049600642b38c3302d205ac00f828503e6075401c8051002e06c411440518032007c0f982d7038500e611782930385007e00c8567186605ac0b482d919b6235c480800f00ea30ec08f8035003e00dc149860f0131007e08f801f09a6198200fc11f028100661258039050a078400f809b09820064142807505620ccc15d809d0286316c0b8822b0005007e01c82851876130400c84cd00ea092c01b814b0562198c19981270386029c23f801e8073092c02881e1007200dc0a5808f0cc6026610881c30332094201cc24b00a2078401c808f013100e61258051187600e411481e100fe157c01f832f043219941ea84c708360c24330830700c208cc37581290c390266125807500a200e411481e1056209e404c816b03fa151c20d81a4813308a40f5809909d5014603a81d503e207cc0e781cd04960c3c198802f039200dc059814700a2046a03ac24b03c603bc03a81df050a0bfc04986f3023a12d401b80150359094625c82508433025429f821903f50b964ba821e85930af4104880284df36a472980e881730e8c00383070412031469e8331052e02e470f821e8173001c2ad820907460ebc05c82d483130af415b82bf0226156c0c482c9041a09ba108c1f903fa070c2a38210853f052c07440e385ca038a11dc2e50475006600c829e82770b9409d4333803213da0c3c2e5030d0976172825c82bb00640ae40ab803202aa0c0c019030103e617280f881df0b94077419585ca065208bc019022d06e617281b8803f006400f403385ca00ca093c019024d093e172824e86630b944a5415785ca055a197c0190bed00f6172803c81870b9406140a985ca02a2030c2e500c1048600c812086570b94320407985ca01e204bc2e5012d0c6e172896281170b9404542d185ca0b4218bc0190a4d068617281a080cf0064033423385ca08ca08fc2e5023d0c3e00c830e8623006421d430785ca243217ec01909f10bee00c84b085eb006428842f385ca1e32173c0191c4d0b8600c847c85bb0b9470b41a585ca069216dc2e50ec50b56172878285970b943bc42bf85ca1dea15ec2e50ecd) (q (ReplayFast.packedGroup 6 0xfa409c8453094e12a413485990b3e186432283b31c2a08ec436848d03ce01041e04031856e001c4e180110abe092c43782871a7a15641ae8803004e03b4436401f808600c400f88728063010c01f803110de13f43ea82b7000e32cc70e886906260eac1544031800e0adc01f886f06ba001440183e7006236fc434403f807e010e00382b7008621bc1ae80168087010c1ce8802808721b44e1887309ce001c2a982b70faa063408a8400806732b411d40138026270c11a805503160b6c0218033009203f427381a7022a156c200401380aa0c1c10080550316014402181a70026009464c80470469004e10080550316014402480fd0086069c16d808b00ae08d40088287193a31d42f483a305a2177c022801311b1015e12584ff049a0e441ff82c480ab0154712820080ab012407e803d046a139c16d85530086069c08a81a10801014602480fd0086069c1ed83e10402270c11a40498086069c16d8049003e08d42a98051053600fc10080c301160c741918273055a011414e82d1031639e4641405180a208047128043034e007c11a829b05b6012410a818b00660522028c01f046a01240288043034e062c73c802480a3007c11a8043034e03a414d859b02de0a741564049809208d400fc4f10496007a024c049007e0802024c413009232ac04540498086069c024802500a2062a024c0510092062a028c043034e336c2cd82ac80930b0c183404391aa0c1c02189df11aa34f411a818b052e0122021cd3d046a23544ef804280930b6c10083e3193231d40458e9f05a1010e16d8e7900a2062c10083e31932327463a808b0bd20b4402485df008603f2028c297031501261f988f0808311d406940138626004a013c003099d00260f7804100d2009c0044047850e0042022c53702f2329a021c3b10a6e236417b817906c203941a7403f87da3a6a01ec2ab002100e60cd81f3009100c60038553047632ac1a8886d0626011a016c00710160d7415e400d848e0032015c0af01b60572011c24b053d003e011800f1479008e016830516fa008c015402d80462a6c0168dad068900b65c9802316ea2a6c018802d067d00c66da8a9a80470c045be80b500460cd41948a61041e2e0c013815500d615f4040402395360c245c9803b172e008c7488bc50061008e05a8a9b061200e408f80db06020c2401d80af063a0c7c13d8023146d00e65c9803186ea2e3a017c00705aa0d7443e402d870a0ddc5cd8175171d00ae0218b7500562e6c22185f1160a2a6c02d823701b22dac614820e8057010c26a84d316c22e4c081816d005500066c480008043000c0104023862e0b9a004c06d0902027c089811100110086125832e803f000c2af8df480330d8c6638528802334f4002800301d2071a001c55f0022092c00182fb0a41000e26a84c1095a01c4120809d00320494001401989aa235a001c0490005005e00280b48023004428c8d3d064500461fb802d003e00640088021095a0b8469e8233000a04ec04e83d5094a13fc4058805000e005c0ca82a90ab207043084021895a0064170811f003200840028011005a34f409d801f08e614641ea80390062001c0088019003e00b4010828f007212b41708519040e00f401f885b004637840178862807f096c1a1403d813e0ae469e813b003211cc28c85910b2a17242c581ed03de031c0e281b5025e00bc011824301e622aa01ccd3d027612b404e8851095a027428c83d5083218ac2c9817d032e2112011c26302a60e82010c011005a34f409d801f095a006404e82e108e614641ea84a509fe008414a828f00c2008c20c862b0c4e164c30b86130c1218640be838906c200e444f8893111e225c1598dc506260bc40488923113605fc44c403986c21064313860901d2027c018820701c60bcc461834b08f60bc418989230122232a018c09f083218b42c586270b9207b428a81c51b85008e256801905c213fc2528d3d07aa11cc04e801f005a0044010829500c204ec28c88a30da61a1444e802302ae161c2c485c909de07b409a81c50379008e27f84a51a7a0f5400c8473095a0b8404e801f005a004401082950d0a0184074812f07e20384011866f006206dc462403187e21b7c4644023813a227415c82e1114604ec062805d0046135c45680f5183621aa010c13b04663a1c010882b1026228c41f828904be156c08585ab0c96046402c856a80433a1c20c862b0c4e18b430986090b160e2c01c8827105a008435681c119e10046016801f095a006404e82e108e60f5469e84a5006200440d7823303263a1c01cc25f0c9d004609d829502be089c03081b9054a08f42ac84191bd6028c315862703ae3754309860905e20e241a4836106260244491801101cd00c6256801905c209c40168d3d003e12b400c82e10a320f5401882b5051e00e2018c02d1a7a04ec00f84ad0032027417083d5006200ba01cc13b0466064c20c862b0b2605f40cb819e8063047c0e28005006208c40ec8190806300140e2803119d20b2a018c5cd0c5e382c10f402f8a1a146425680df04fe3184109826302ce0c52016c01f095a006404e82e108e60f5469e84a509fe00b40d3821504c20b6c14780a3000a0fdc0458201018610642ac8c6b0c4e18442e4860919d20a0c1a4402d87ee007c2568019013a34f401687cb0f9a22fc3e2402d852a) (ReplayFast.packedGroup 6 0xc0028263000100160038015001e0014001801111aa08fc40040078006336c005829d002a001c0078553000a004400482dd0026003415e802d00360f5405e896c802b0014004800311aa202a007c013000a203c006c8d5000500160098005001a219c1478013000a0034433811300120774003888b06ba1564096813102790036009800500120774003888b06ba1564096801105ba000c66d801d0015001614d8007002200240028003002604b40c382dd043e0eac2a98c770c5213bc48282b5053a0c8a002c0050022002416e8003000e02d408f835d001e002c00a809f0019005608781150226220c431831d09fa0a741408d071c5a0242007ccdb1876218c0e28268801b004c0048007016a0d7408f801105ba0ae400681390b32090c07880f50a6e00ba006c12d0d0500267128003802a004c0e98009002e003400880190026003c00f8007031e001465285e70c8a17a42ef85e50c2e15942ad83b31d3638541ea880909ce000c1ad880506a202941898cf7100d000e0038003091a201429880a504ce201a00fc011002600640068017001e0014004856507663a6c70a83d5016a001c0c78ca50bd216842f2859306b6007c13e8874803f063c0038351014a0c4c0bd887b021a030400f400f901e001c0c78005194a17a42d08565001d002600981d3002e00342b28005002200640c78013000e32942f485a100420024007c3b31d3638541ea8137110d0026010800b000e00640c78005194a17842e48c4d035617a42d085e50b2611e42b2824b07663854007823b089e0d6c01186e310ea09b406e80a50012007c43d40238bd2168405b40218aca0064003880f07663a6c70a83d5101212ac0c14017801a159400280130766005415e81dd00323854020814c802b277c006c005002600440068017111600644058cdf0bd2168414c861d016e220c00a80e9009900562f085c90bca173c10f8007002a194410584ab0471005e00c825f0032063c00382cd0bd218bc00b808d03b900360028013001a092405a800d0032004c003835d052e0772006c019002600440038021001a0d746a181dc801b008408f8023074606a417b800d0521008e010809b023e1964009888b000e0064008818f194a17a42ef85e50b26092c011800d067d008e189831d1106139c1ee83c102c20422010c007003200440c78ca50bca185c0098021185e19ac011803f006200cc18e887d05e20e4c4414023800e0064617818f194a179c32280228043004c00881a9000e00640c78ca50bce191401880211116008e00188768043001c0c78ca50bd218bc2ad841e802b07140e58c4d0015004e008803d1a7a006412f80070ab6270c16e800500260b342f4862f0a9200b420f40138abe270c12580270032202c07b88828023004446a8011002a001c00980230fba0d7466d803d0069004600c8021050e00441574021860e0064003801300461f741ae8c9907aa008401187dd060e001c009835d003232641f187e08047270c3f080051c4a159400c89df07661f0c70a80410fb50076098801a802f04c46234015807a3894005800700261f7446a85fb01ad002e00a885100161f3a00ac0150032005c3ff87cf000a34f41468854802f0b2c003835d000a00941f28855008e326200ac567007a353442a80050596001c1ae87ff004a00642cd8847053a07da005c005138638942b283b310aa00644ef8e150ffe09f4427400388ee170a000c00500020c0c00184d3001a361c25784950191000601b80050002092c01180fb019603a404d800b03ca0b1c116826e801b0c3400680150612092c1808017003a15bc19a81e0803b00140a882ef016a092c045830303c20cb40554017804600560068015000a0bbc0008302802b0054006830906020c3400280cb016a007400b80e91516054401c8429053a01dc0454017800a02d474882a300ee047a00ac00d049600540ef8145092e035405f4015801a00441848301012a005400b8cad1cd218c409989710052059c0b88e8b00de0dcc4b8826b07fe0c9200bc00d0612025400a81230a7e078c12581df03a2060417781210aca005a00ac24b0602005403b81de802b00340f1830904960c0400a8c3f0add005600b8015027d00a60068093061200340f1816b1d16005c05880ad007606b43794017823e08ea006c01709aa0c24002800d00be05dc54b400d89921354006800506120c04014805307ea01cc54a40298076080c28d81010b59003600284c909aa0c24180830d005232b4006803b0406146c6c480e90202026c1fd85a501160304195400d86020c241258005001e1354186802b00e60a2c548843d01fe289c454800d150a012c027402b800a13541fa4029805600a41258005001e1354180830d0516289c54883f5087a06fc542804b14e500a612580e91b5200a40a5402b800a1354184824b0602010c01d802b01d209ec1968222808703fc0f0807711520fd2020ccdf0bd2168414c83e9026d00fe1a8823a80630bdc019401f81ea0e9c08340198032277c43787d5003e217c00c83ab006221cc20b82b7000e0d744ef886e8033007c42f803110e613a43ea82b7000e200c3408113106e21bc01f835b10d202946e3813910d60064436403f800e0adc3ea801f10be00c443988030d0220dc4378565022613a42a9818d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19092 : (runProg 6 (evenMask 217) (s19092,get4 s19092 0) p19092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h10 h20 h26 h42 h76 h82 h86 h88 h90 h100 h102 h104 h106 h116 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u100 Z2681 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2687 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2690 100) 116) 124)
  have u84 := (R u124 (R u116 (R u100 Z2693 100) 116) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19092 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5061 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1181,Z6660,Z1181,Z1181⟩,⟨Z2401,Z7833,Z2401,Z2401⟩,Z3661⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5302 u20 20) u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1496,(R (R Z7048 u10 10) u82 82),Z1496,Z1496⟩,(R u127 Z2852 127),Z4006⟩,⟨⟨(R u79 Z557 79),Z6010,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z3195,Z4456⟩,⟨⟨(R u79 Z755 79),Z6290,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u42 Z2147 42),(R Z7541 u88 88),(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3375,(R (R Z4776 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5134,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1286 u90 90),Z6719,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R Z2501 u104 104),Z3741⟩,⟨⟨(R u15 Z309 15),Z5463,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1530,(R Z7096 u10 10),Z1530,Z1530⟩,(R u113 Z2958 113),(R Z4072 u76 76)⟩,⟨⟨(R u79 Z648 79),Z6100,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1901 102),(R (R Z7250 u82 82) u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3227,Z4540⟩,⟨⟨(R u79 Z793 79),Z6408,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2241,Z7577,Z2241,Z2241⟩,Z3456,(R Z4846 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5189,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1356,Z6817,Z1356,Z1356⟩,(R u49 Z2548 49),Z3826⟩,⟨⟨Z366,Z5728,Z366,Z366⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7118 u10 10),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u124 (R u116 Z3099 116) 124),Z4148⟩,⟨⟨Z703,(R Z6146 u10 10),Z703,Z703⟩,⟨(R (R u102 Z1974 102) u104 104),Z7357,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u127 Z3254 127),Z4680⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z6532,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2319,Z7638,Z2319,Z2319⟩,Z3517,(R Z4902 u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z5252 u20 20) u84 84),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z1419 u20 20) u60 60),(R Z6957 u88 88),(R (R Z1419 u20 20) u60 60),(R (R Z1419 u20 20) u60 60)⟩,(R u113 Z2744 113),Z3880⟩,⟨⟨(R u65 Z452 65),(R Z5836 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7153 u10 10) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u124 Z3120 124),(R (R Z4234 u20 20) u84 84)⟩,⟨⟨(R u15 Z731 15),(R Z6192 u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2083,(R Z7510 u88 88),Z2083,Z2083⟩,(R u127 Z3293 127),(R Z4747 u76 76)⟩,⟨⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z6600,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2358,Z7743,Z2358,Z2358⟩,Z3614,(R (R (R Z4936 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5068 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1202,Z6675,Z1202,Z1202⟩,(R u63 (R u15 Z2421 15) 63),Z3680⟩,⟨⟨Z275,(R (R (R Z5307 u20 20) u84 84) u120 120),Z275,Z275⟩,⟨(R u26 Z1501 26),(R (R Z7082 u10 10) u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R Z2880 u52 52),Z4026⟩,⟨⟨(R Z588 u10 10),Z6028,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z7215 u82 82),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z3202,Z4482⟩,⟨⟨(R u15 Z761 15),Z6348,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u42 (R Z2159 u10 10) 42),(R (R Z7548 u88 88) u104 104),(R u42 (R Z2159 u10 10) 42),(R u42 (R Z2159 u10 10) 42)⟩,Z3393,(R (R (R Z4781 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5142,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1292 26),(R Z6736 u10 10),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R Z2505 u104 104),Z3759⟩,⟨⟨(R u79 Z334 79),(R Z5507 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u86 Z1540 86),(R Z7102 u10 10),(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u42 Z2982 42),(R Z4098 u76 76)⟩,⟨⟨(R u79 Z660 79),(R Z6108 u10 10),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1955 102),(R Z7267 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u63 Z3233 63),Z4626⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6432,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2249,(R Z7590 u104 104),Z2249,Z2249⟩,Z3463,Z4854⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5211 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1375,Z6843,Z1375,Z1375⟩,(R u49 Z2608 49),Z3831⟩,⟨⟨Z380,Z5743,Z380,Z380⟩,⟨Z1629,(R Z7123 u10 10),Z1629,Z1629⟩,(R u124 (R u116 Z3106 116) 124),Z4172⟩,⟨⟨Z710,(R Z6154 u10 10),Z710,Z710⟩,⟨Z2001,(R Z7446 u104 104),Z2001,Z2001⟩,(R u127 Z3258 127),(R Z4698 u120 120)⟩,⟨⟨(R Z1048 u22 22),Z6547,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2339,Z7647,Z2339,Z2339⟩,Z3536,(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5260 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1452,Z6977,Z1452,Z1452⟩,Z2764,Z3886⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z5859,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7159 u10 10),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z3128 63),(R (R (R Z4242 u20 20) u84 84) u120 120)⟩,⟨⟨(R u79 Z743 79),(R Z6210 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2128,(R Z7517 u88 88),Z2128,Z2128⟩,(R u127 Z3300 127),Z4753⟩,⟨⟨Z1130,Z6627,Z1130,Z1130⟩,⟨(R u42 Z2367 42),Z7754,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3618,(R Z4991 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5091,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1242 26),Z6687,(R u26 Z1242 26),(R u26 Z1242 26)⟩,(R u127 (R u79 Z2447 79) 127),Z3708⟩,⟨⟨(R u86 Z285 86),(R Z5440 u120 120),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u26 Z1507 26),(R (R Z7086 u10 10) u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2940 113),Z4034⟩,⟨⟨(R u15 Z619 15),Z6056,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z7226 u82 82),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z3215,Z4496⟩,⟨⟨(R u15 Z765 15),(R Z6359 u88 88),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2209,(R Z7557 u88 88),Z2209,Z2209⟩,Z3432,Z4802⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5167,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1299 26),(R (R Z6750 u82 82) u88 88),(R u26 Z1299 26),(R u26 Z1299 26)⟩,(R u49 Z2524 49),Z3763⟩,⟨⟨(R u79 Z343 79),Z5639,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1549 u90 90),(R Z7109 u10 10),(R Z1549 u90 90),(R Z1549 u90 90)⟩,Z3018,(R (R Z4110 u76 76) u120 120)⟩,⟨⟨Z691,(R Z6122 u10 10),Z691,Z691⟩,⟨(R u102 Z1959 102),(R Z7278 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u63 Z3241 63),Z4634⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6472,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z7611,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3488,Z4877⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5218 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1390,(R (R Z6894 u10 10) u104 104),Z1390,Z1390⟩,(R u49 Z2719 49),Z3866⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5749,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1653 u88 88),(R Z7131 u10 10),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u124 Z3110 124),(R (R Z4194 u20 20) u84 84)⟩,⟨⟨Z717,(R Z6168 u10 10),Z717,Z717⟩,⟨(R Z2027 u104 104),(R (R Z7494 u88 88) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3263 127),(R Z4733 u76 76)⟩,⟨⟨(R u86 Z1058 86),Z6556,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2345,(R Z7669 u104 104),Z2345,Z2345⟩,Z3575,(R (R (R Z4924 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5265 u20 20) u84 84) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1469,(R Z7020 u104 104),Z1469,Z1469⟩,(R u102 (R u86 Z2799 86) 102),Z3980⟩,⟨⟨Z512,(R Z5883 u10 10),Z512,Z512⟩,⟨Z1765,(R Z7166 u10 10),Z1765,Z1765⟩,(R u127 Z3153 127),Z4328⟩,⟨⟨(R u79 Z747 79),(R Z6218 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2134 u106 106),(R Z7526 u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3325,Z4760⟩,⟨⟨Z1167,(R Z6639 u104 104),Z1167,Z1167⟩,⟨(R u102 Z2382 102),Z7761,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3633,(R (R Z5033 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5115,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1280,Z6700,Z1280,Z1280⟩,Z2476,Z3733⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z5458,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1516,(R (R Z7091 u10 10) u88 88),Z1516,Z1516⟩,(R u113 Z2952 113),Z4046⟩,⟨⟨(R u15 Z634 15),Z6082,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1894 u38 38),(R Z7237 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3222,Z4512⟩,⟨⟨(R u79 Z786 79),(R Z6388 u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2236,(R Z7563 u88 88),Z2236,Z2236⟩,Z3451,Z4812⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5180 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R (R Z6799 u88 88) u104 104),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,(R u113 Z2538 113),Z3810⟩,⟨⟨Z353,(R Z5660 u120 120),Z353,Z353⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7113 u10 10),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 (R u124 Z3051 124) 127),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z695,(R Z6128 u10 10),Z695,Z695⟩,⟨(R u102 Z1970 102),(R Z7309 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u127 Z3250 127),Z4646⟩,⟨⟨(R Z940 u20 20),Z6500,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2304,Z7629,Z2304,Z2304⟩,Z3495,Z4894⟩⟩,⟨⟨⟨Z152,(R (R Z5239 u20 20) u84 84),Z152,Z152⟩,⟨(R u26 Z1395 26),(R Z6946 u88 88),(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R u113 Z2733 113),Z3875⟩,⟨⟨(R u65 Z440 65),Z5828,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1657 u88 88),(R Z7136 u10 10),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u124 (R u116 Z3114 116) 124),(R (R Z4206 u20 20) u84 84)⟩,⟨⟨Z723,(R Z6184 u82 82),Z723,Z723⟩,⟨Z2039,(R Z7501 u88 88),Z2039,Z2039⟩,(R u63 Z3272 63),(R Z4740 u76 76)⟩,⟨⟨(R u86 Z1112 86),(R Z6575 u104 104),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2351,(R Z7717 u104 104),Z2351,Z2351⟩,Z3591,(R (R (R Z4931 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5289 u20 20) u84 84) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1479,(R (R Z7042 u10 10) u82 82),Z1479,Z1479⟩,(R u63 Z2815 63),Z3998⟩,⟨⟨(R u79 Z550 79),Z5984,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u100 Z1798 100),(R Z7197 u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u127 Z3164 127),Z4428⟩,⟨⟨(R u79 Z751 79),(R Z6232 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u42 Z2139 42),(R (R Z7532 u88 88) u104 104),(R u42 Z2139 42),(R u42 Z2139 42)⟩,Z3353,(R (R Z4769 u20 20) u84 84)⟩,⟨⟨(R Z1176 u88 88),(R Z6652 u104 104),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2389 102),(R Z7818 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3642,(R Z5050 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5062 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1190,Z6671,Z1190,Z1190⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7836,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3663⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5303 u20 20) u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1497,(R (R Z7052 u10 10) u82 82),Z1497,Z1497⟩,(R (R Z2855 u115 115) u120 120),Z4008⟩,⟨⟨Z585,Z6011,Z585,Z585⟩,⟨(R u100 Z1848 100),(R (R Z7210 u82 82) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3198,(R Z4458 u120 120)⟩,⟨⟨(R u79 Z757 79),Z6310,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u42 Z2148 42),(R Z7544 u88 88),(R u42 Z2148 42),(R u42 Z2148 42)⟩,Z3378,(R (R Z4778 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5135 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1287,Z6721,Z1287,Z1287⟩,(R Z2502 u104 104),Z3746⟩,⟨⟨(R u15 Z320 15),Z5484,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u86 Z1534 86),(R Z7097 u10 10),(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2961,(R Z4076 u76 76)⟩,⟨⟨(R u79 Z656 79),(R (R Z6102 u10 10) u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1905 102),(R Z7251 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3228,(R Z4542 u120 120)⟩,⟨⟨(R u79 Z794 79),Z6410,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2242,(R Z7581 u104 104),Z2242,Z2242⟩,Z3458,Z4848⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5191 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1357,(R Z6822 u104 104),Z1357,Z1357⟩,(R u49 Z2549 49),Z3827⟩,⟨⟨Z369,(R Z5729 u120 120),Z369,Z369⟩,⟨Z1606,(R Z7120 u10 10),Z1606,Z1606⟩,(R u124 Z3100 124),Z4158⟩,⟨⟨Z704,(R Z6148 u10 10),Z704,Z704⟩,⟨(R u102 Z1975 102),(R Z7398 u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u127 Z3255 127),(R Z4682 u120 120)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z6534,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2326,Z7639,Z2326,Z2326⟩,Z3519,(R (R (R Z4904 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5254 u20 20) u84 84),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u124 Z1427 124),(R Z6958 u88 88),(R u124 Z1427 124),(R u124 Z1427 124)⟩,(R u113 Z2745 113),Z3881⟩,⟨⟨Z455,Z5853,Z455,Z455⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7154 u10 10) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3124,(R (R Z4235 u20 20) u84 84)⟩,⟨⟨(R u15 Z734 15),(R Z6194 u82 82),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u42 Z2084 42),(R Z7511 u88 88),(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u127 Z3294 127),(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R (R u86 Z1126 86) u88 88),(R Z6603 u104 104),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u42 Z2360 42),(R Z7749 u104 104),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3615,(R Z4955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5069 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1235,Z6676,Z1235,Z1235⟩,(R u127 (R u79 Z2437 79) 127),Z3684⟩,⟨⟨(R u86 Z276 86),(R (R Z5309 u20 20) u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1503,(R (R Z7083 u10 10) u88 88),Z1503,Z1503⟩,Z2883,Z4028⟩,⟨⟨(R Z589 u10 10),(R Z6030 u10 10),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R u100 Z1859 100),(R Z7216 u82 82),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3203,Z4484⟩,⟨⟨(R u15 Z762 15),(R Z6350 u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u42 (R Z2162 u10 10) 42),(R (R Z7550 u88 88) u104 104),(R u42 (R Z2162 u10 10) 42),(R u42 (R Z2162 u10 10) 42)⟩,Z3395,(R (R Z4783 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5144,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1293 26),(R Z6737 u10 10),(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u49 Z2509 49),Z3760⟩,⟨⟨(R u79 Z335 79),Z5594,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u86 Z1541 86),(R Z7106 u10 10),(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u42 (R u26 Z2984 26) 42),(R Z4100 u76 76)⟩,⟨⟨Z669,(R (R Z6114 u10 10) u88 88),Z669,Z669⟩,⟨(R u102 Z1956 102),(R (R Z7273 u82 82) u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u63 Z3235 63),Z4628⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6448,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2255 42),Z7592,(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3464,Z4855⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5214 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1381,(R Z6864 u104 104),Z1381,Z1381⟩,(R u49 Z2610 49),Z3832⟩,⟨⟨Z390,(R Z5744 u120 120),Z390,Z390⟩,⟨Z1630,(R Z7126 u10 10),Z1630,Z1630⟩,(R u124 Z3107 124),Z4176⟩,⟨⟨Z714,(R Z6156 u10 10),Z714,Z714⟩,⟨Z2002,Z7448,Z2002,Z2002⟩,(R u127 Z3259 127),Z4706⟩,⟨⟨(R u86 Z1051 86),Z6551,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2342,Z7655,Z2342,Z2342⟩,Z3540,(R Z4917 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5262 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1464,(R Z6994 u104 104),Z1464,Z1464⟩,(R (R Z2776 u22 22) u38 38),Z3951⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z5861 u120 120),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1712,(R Z7162 u10 10),Z1712,Z1712⟩,(R u63 Z3140 63),(R (R (R Z4244 u20 20) u84 84) u120 120)⟩,⟨⟨(R u79 Z744 79),(R Z6212 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2130 u106 106),(R Z7520 u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3317,Z4755⟩,⟨⟨Z1142,(R Z6631 u104 104),Z1142,Z1142⟩,⟨(R Z2372 u38 38),Z7755,(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3619,(R Z5008 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1273,Z6688,Z1273,Z1273⟩,Z2454,Z3710⟩,⟨⟨(R u86 Z287 86),Z5443,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1510,(R (R (R Z7088 u10 10) u88 88) u104 104),Z1510,Z1510⟩,(R u113 Z2943 113),Z4036⟩,⟨⟨(R u15 Z621 15),Z6062,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1871,(R Z7227 u82 82),Z1871,Z1871⟩,Z3216,Z4500⟩,⟨⟨(R u15 Z766 15),(R Z6362 u88 88),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2211,(R Z7559 u88 88),Z2211,Z2211⟩,Z3434,Z4807⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5168,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1301 26),(R Z6759 u82 82),(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u113 Z2534 113),Z3764⟩,⟨⟨(R u79 Z344 79),(R Z5640 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7110 u10 10),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z3037 63),(R (R Z4112 u76 76) u120 120)⟩,⟨⟨(R Z692 u10 10),(R Z6123 u10 10),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u102 Z1967 102),(R Z7283 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u63 Z3247 63),Z4636⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z6488,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z7613 u104 104),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3489,Z4882⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5219 u20 20) u84 84) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1392,(R Z6896 u10 10),Z1392,Z1392⟩,(R u113 Z2727 113),Z3868⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5751 u120 120),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1654 u88 88),(R Z7132 u10 10),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u124 (R u116 Z3111 116) 124),(R (R Z4196 u20 20) u84 84)⟩,⟨⟨Z719,(R Z6170 u82 82),Z719,Z719⟩,⟨(R Z2028 u104 104),(R Z7496 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3266 63),(R (R (R Z4734 u20 20) u76 76) u84 84)⟩,⟨⟨Z1075,Z6562,Z1075,Z1075⟩,⟨Z2347,(R Z7672 u104 104),Z2347,Z2347⟩,Z3579,(R (R (R Z4925 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5267 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1470,(R (R (R Z7039 u10 10) u82 82) u88 88),Z1470,Z1470⟩,Z2806,(R (R Z3982 u20 20) u84 84)⟩,⟨⟨(R u15 Z518 15),Z5954,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1787 u36 36),(R Z7169 u10 10),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u127 Z3154 127),(R Z4360 u120 120)⟩,⟨⟨(R u79 Z748 79),(R Z6220 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2135,(R Z7527 u88 88),Z2135,Z2135⟩,Z3326,Z4764⟩,⟨⟨Z1168,(R Z6640 u104 104),Z1168,Z1168⟩,⟨(R u102 Z2383 102),Z7762,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3635,(R Z5043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5116,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1282 u90 90),Z6711,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2477,Z3735⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z5459,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1519 26),(R (R Z7093 u10 10) u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u113 Z2953 113),Z4048⟩,⟨⟨(R u79 Z645 79),Z6083,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1896 u38 38),(R (R Z7241 u82 82) u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3223,Z4524⟩,⟨⟨(R u79 Z787 79),(R Z6398 u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2237,(R Z7566 u88 88),Z2237,Z2237⟩,Z3452,Z4827⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5183,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 (R Z1314 u10 10) 26),(R Z6801 u88 88),(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,(R (R (R u113 Z2540 113) u114 114) u115 115),Z3813⟩,⟨⟨Z356,(R Z5695 u120 120),Z356,Z356⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7114 u10 10),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z3056 127),Z4138⟩,⟨⟨(R Z696 u10 10),(R Z6130 u10 10),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z7313 u88 88) u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R u127 Z3251 127),Z4648⟩,⟨⟨Z960,Z6512,Z960,Z960⟩,⟨Z2316,Z7632,Z2316,Z2316⟩,Z3496,Z4897⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5243 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u26 Z1397 26),(R Z6947 u88 88),(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R u113 Z2738 113),Z3876⟩,⟨⟨(R u65 Z441 65),Z5831,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7144 u10 10),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u124 (R u116 Z3115 116) 124),(R (R Z4208 u20 20) u84 84)⟩,⟨⟨(R u15 Z726 15),(R Z6186 u82 82),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2040,(R (R Z7505 u88 88) u104 104),Z2040,Z2040⟩,(R u63 Z3273 63),(R Z4743 u76 76)⟩,⟨⟨(R u86 Z1122 86),Z6582,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2352,Z7726,Z2352,Z2352⟩,Z3593,(R (R (R Z4932 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5298 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1480,(R (R Z7043 u10 10) u82 82),Z1480,Z1480⟩,(R u63 Z2826 63),Z4000⟩,⟨⟨(R u79 Z551 79),Z5990,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1800 100),(R (R Z7202 u82 82) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z3165 127),Z4438⟩,⟨⟨(R u79 Z752 79),Z6242,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u42 Z2141 42),(R Z7534 u88 88),(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3357,(R (R Z4771 u20 20) u84 84)⟩,⟨⟨(R Z1177 u88 88),Z6654,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2390,(R Z7823 u104 104),Z2390,Z2390⟩,Z3644,(R (R Z5051 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5065 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1191,Z6672,Z1191,Z1191⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7839,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3665⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z5304 u20 20) u84 84) u120 120),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1499,(R (R Z7054 u10 10) u88 88),Z1499,Z1499⟩,Z2874,Z4018⟩,⟨⟨(R Z586 u10 10),Z6016,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z7213 u82 82) u88 88),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z3200,Z4466⟩,⟨⟨(R u15 Z759 15),Z6330,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u42 Z2150 42),(R (R Z7546 u88 88) u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3380,(R (R Z4779 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5137,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1289 26),Z6726,(R u26 Z1289 26),(R u26 Z1289 26)⟩,Z2503,Z3756⟩,⟨⟨(R u79 Z328 79),(R Z5496 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u86 Z1535 86),(R (R Z7100 u10 10) u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2965,(R Z4080 u76 76)⟩,⟨⟨(R u79 Z657 79),(R (R Z6104 u10 10) u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1907 102),(R Z7252 u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,Z3229,(R Z4544 u120 120)⟩,⟨⟨(R Z810 u76 76),(R Z6423 u104 104),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u42 Z2243 42),Z7583,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3460,Z4851⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5209 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1364,Z6824,Z1364,Z1364⟩,(R u49 Z2550 49),Z3829⟩,⟨⟨Z372,Z5739,Z372,Z372⟩,⟨Z1617,(R (R Z7121 u10 10) u104 104),Z1617,Z1617⟩,(R u124 Z3101 124),Z4166⟩,⟨⟨Z708,(R Z6150 u10 10),Z708,Z708⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z7400 u88 88),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u127 Z3256 127),Z4690⟩,⟨⟨Z1023,Z6538,Z1023,Z1023⟩,⟨Z2328,Z7642,Z2328,Z2328⟩,Z3524,(R Z4906 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R Z5255 u20 20) u84 84) u120 120),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6970,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2750,Z3882⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5856,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7157 u10 10) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z3126 63),(R (R Z4238 u20 20) u84 84)⟩,⟨⟨(R u15 Z741 15),(R Z6196 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2121,(R Z7512 u88 88),Z2121,Z2121⟩,(R u127 (R u124 Z3296 124) 127),(R Z4750 u76 76)⟩,⟨⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z6610,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u42 Z2361 42),(R Z7752 u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3616,(R (R Z4963 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1236 26),Z6682,(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u127 (R u79 Z2443 79) 127),Z3686⟩,⟨⟨(R u102 Z282 102),(R (R (R Z5311 u20 20) u84 84) u120 120),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1504,(R (R Z7084 u10 10) u88 88),Z1504,Z1504⟩,(R Z2884 u52 52),Z4030⟩,⟨⟨(R Z591 u10 10),(R Z6034 u82 82),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z7220 u82 82) u104 104),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z3209,Z4490⟩,⟨⟨(R u15 Z763 15),(R Z6354 u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2191,(R (R Z7551 u88 88) u104 104),Z2191,Z2191⟩,Z3397,Z4800⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5145 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1295 26),(R (R Z6741 u10 10) u104 104),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u49 Z2510 49),Z3761⟩,⟨⟨(R u79 Z340 79),Z5604,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1542,(R Z7107 u10 10),Z1542,Z1542⟩,(R u124 Z2992 124),(R Z4104 u76 76)⟩,⟨⟨Z671,(R Z6118 u10 10),Z671,Z671⟩,⟨(R u102 Z1957 102),(R (R Z7274 u82 82) u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u63 Z3237 63),Z4630⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6452,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z2273 100),Z7596,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3465,(R Z4856 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5216 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1388,(R Z6889 u10 10),Z1388,Z1388⟩,(R u49 Z2706 49),Z3854⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5746,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1631,(R Z7127 u10 10),Z1631,Z1631⟩,(R u124 (R u116 Z3108 116) 124),Z4186⟩,⟨⟨Z715,(R Z6166 u10 10),Z715,Z715⟩,⟨(R Z2024 u104 104),(R Z7489 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3260 127),(R Z4712 u120 120)⟩,⟨⟨(R u86 Z1052 86),Z6552,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2343,Z7662,Z2343,Z2343⟩,Z3542,(R (R Z4918 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5263 u20 20) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1465,Z6996,Z1465,Z1465⟩,(R (R Z2778 u22 22) u38 38),Z3955⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5865,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7163 u10 10),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u127 Z3151 127),(R (R Z4250 u20 20) u84 84)⟩,⟨⟨(R u79 Z745 79),(R Z6214 u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2131 u106 106),(R Z7521 u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3318,Z4756⟩,⟨⟨Z1153,(R Z6634 u104 104),Z1153,Z1153⟩,⟨(R u102 Z2376 102),Z7758,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3620,(R (R Z5009 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5099 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1274,Z6696,Z1274,Z1274⟩,Z2465,Z3718⟩,⟨⟨(R u102 Z288 102),(R Z5451 u120 120),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1512 26),(R (R Z7089 u10 10) u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u113 Z2946 113),(R Z4038 u120 120)⟩,⟨⟨(R u15 Z622 15),(R Z6075 u104 104),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1892 u38 38),(R (R Z7231 u82 82) u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3220,(R Z4502 u120 120)⟩,⟨⟨(R u15 Z767 15),(R (R Z6374 u88 88) u104 104),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2212,(R Z7560 u88 88),Z2212,Z2212⟩,Z3436,Z4809⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5169 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1303 26),(R Z6793 u88 88),(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R u113 Z2535 113),Z3765⟩,⟨⟨(R u79 Z346 79),Z5657,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7111 u10 10) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 (R u124 Z3045 124) 127),(R Z4120 u76 76)⟩,⟨⟨(R Z693 u10 10),(R Z6124 u10 10),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u102 Z1968 102),(R Z7285 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u127 Z3248 127),(R Z4638 u120 120)⟩,⟨⟨Z917,Z6492,Z917,Z917⟩,⟨Z2295,(R Z7617 u104 104),Z2295,Z2295⟩,Z3491,Z4890⟩⟩,⟨⟨⟨Z139,(R (R Z5221 u20 20) u84 84),Z139,Z139⟩,⟨Z1393,(R (R Z6903 u82 82) u88 88),Z1393,Z1393⟩,(R u113 Z2731 113),Z3873⟩,⟨⟨(R u65 Z434 65),Z5824,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1655,(R Z7133 u10 10),Z1655,Z1655⟩,(R u124 (R u116 Z3112 116) 124),(R (R Z4202 u20 20) u84 84)⟩,⟨⟨Z721,(R (R Z6178 u82 82) u88 88),Z721,Z721⟩,⟨Z2029,(R Z7499 u88 88),Z2029,Z2029⟩,(R u63 Z3267 63),(R Z4736 u76 76)⟩,⟨⟨(R u86 Z1110 86),Z6567,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2348,Z7680,Z2348,Z2348⟩,Z3585,(R (R (R Z4926 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5287 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1471,(R (R Z7040 u10 10) u82 82),Z1471,Z1471⟩,(R u63 Z2811 63),(R (R Z3984 u20 20) u84 84)⟩,⟨⟨(R u15 Z519 15),(R Z5960 u10 10),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1788 u36 36),(R Z7172 u10 10),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3162 127),Z4422⟩,⟨⟨(R u79 Z749 79),(R Z6230 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u42 Z2137 42),(R Z7529 u88 88),(R u42 Z2137 42),(R u42 Z2137 42)⟩,Z3351,(R Z4765 u120 120)⟩,⟨⟨Z1171,(R Z6647 u104 104),Z1171,Z1171⟩,⟨Z2384,Z7765,Z2384,Z2384⟩,Z3639,(R (R Z5044 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5127,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1283 u90 90),Z6712,(R Z1283 u90 90),(R Z1283 u90 90)⟩,Z2478,Z3738⟩,⟨⟨Z300,Z5460,Z300,Z300⟩,⟨(R u86 Z1528 86),(R (R Z7094 u10 10) u88 88),(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u113 Z2955 113),(R (R (R Z4054 u20 20) u76 76) u84 84)⟩,⟨⟨(R u79 Z646 79),Z6088,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1899 102),(R Z7243 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3224,Z4532⟩,⟨⟨(R u79 Z788 79),(R Z6399 u88 88),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2238,Z7567,Z2238,Z2238⟩,Z3454,(R Z4835 u120 120)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5186,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1341,(R Z6804 u88 88),Z1341,Z1341⟩,(R u49 Z2546 49),Z3817⟩,⟨⟨Z359,(R Z5706 u120 120),Z359,Z359⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7116 u10 10),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3057 127),Z4142⟩,⟨⟨(R Z697 u10 10),(R Z6136 u10 10),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z7315 u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u127 Z3252 127),Z4674⟩,⟨⟨(R Z964 u84 84),Z6514,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2317,Z7633,Z2317,Z2317⟩,Z3498,(R Z4898 u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z5244 u20 20) u84 84) u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1400,(R (R Z6952 u88 88) u104 104),Z1400,Z1400⟩,(R u113 Z2739 113),Z3878⟩,⟨⟨(R u65 Z446 65),(R Z5832 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7151 u10 10),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u124 Z3116 124),(R (R Z4210 u20 20) u84 84)⟩,⟨⟨(R u15 Z727 15),(R Z6188 u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2050,(R Z7507 u88 88),Z2050,Z2050⟩,(R u63 Z3274 63),(R Z4745 u76 76)⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6588,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u42 Z2354 42),(R Z7734 u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3595,(R (R (R Z4933 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z244,(R (R Z5299 u20 20) u84 84),Z244,Z244⟩,⟨Z1494,(R (R (R Z7046 u10 10) u82 82) u104 104),Z1494,Z1494⟩,(R u127 Z2846 127),Z4002⟩,⟨⟨(R u79 Z555 79),(R Z6003 u104 104),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1817 u115 115),(R (R Z7203 u82 82) u88 88),(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u127 Z3166 127),Z4440⟩,⟨⟨(R u79 Z753 79),Z6246,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u42 Z2142 42),(R Z7537 u88 88),(R u42 Z2142 42),(R u42 Z2142 42)⟩,Z3372,(R (R Z4772 u20 20) u84 84)⟩,⟨⟨(R Z1179 u88 88),Z6655,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2394 102),(R Z7826 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3645,(R Z5053 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5067 u20 20) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1192,Z6674,Z1192,Z1192⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7845,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3668⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5306 u20 20) u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1500,(R Z7077 u10 10),Z1500,Z1500⟩,Z2875,Z4020⟩,⟨⟨(R Z587 u10 10),Z6027,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z7214 u82 82) u88 88),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z3201,Z4472⟩,⟨⟨(R u15 Z760 15),Z6336,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2153 42),(R (R Z7547 u88 88) u104 104),(R u42 Z2153 42),(R u42 Z2153 42)⟩,Z3392,(R (R Z4780 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5140,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1290 26),(R (R Z6734 u10 10) u88 88),(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R Z2504 u104 104),Z3758⟩,⟨⟨(R u79 Z331 79),(R Z5503 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1536,(R Z7101 u10 10),Z1536,Z1536⟩,(R u42 Z2971 42),(R Z4092 u76 76)⟩,⟨⟨(R u79 Z658 79),(R Z6106 u10 10),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1923,(R Z7260 u82 82),Z1923,Z1923⟩,(R u63 Z3232 63),Z4552⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6430,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2246 42),Z7587,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3462,Z4853⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5210 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1369,(R Z6841 u104 104),Z1369,Z1369⟩,(R u49 Z2551 49),Z3830⟩,⟨⟨Z377,(R Z5740 u120 120),Z377,Z377⟩,⟨Z1627,(R Z7122 u10 10),Z1627,Z1627⟩,(R u124 (R u116 Z3105 116) 124),Z4170⟩,⟨⟨Z709,(R Z6152 u10 10),Z709,Z709⟩,⟨Z1978,(R (R Z7404 u88 88) u104 104),Z1978,Z1978⟩,(R u127 Z3257 127),Z4696⟩,⟨⟨(R Z1046 u22 22),(R Z6543 u104 104),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2331,(R Z7645 u104 104),Z2331,Z2331⟩,Z3525,(R Z4908 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5257 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1447,(R Z6975 u104 104),Z1447,Z1447⟩,Z2753,Z3885⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5857 u120 120),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7158 u10 10),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z3127 63),(R (R Z4240 u20 20) u84 84)⟩,⟨⟨(R u79 Z742 79),(R (R Z6207 u82 82) u104 104),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2125,(R (R Z7515 u88 88) u104 104),Z2125,Z2125⟩,(R u127 (R u124 Z3297 124) 127),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨Z1129,Z6616,Z1129,Z1129⟩,⟨Z2364,(R Z7753 u104 104),Z2364,Z2364⟩,Z3617,(R (R Z4988 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5072 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1241 26),Z6686,(R u26 Z1241 26),(R u26 Z1241 26)⟩,(R u127 (R u79 Z2446 79) 127),Z3689⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z5432,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 Z1506 26),(R (R Z7085 u10 10) u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,Z2912,Z4032⟩,⟨⟨Z618,(R Z6046 u88 88),Z618,Z618⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z7222 u82 82),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z3210,Z4494⟩,⟨⟨(R u15 Z764 15),(R Z6356 u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2203,(R Z7555 u88 88),Z2203,Z2203⟩,Z3399,Z4801⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5147,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1297 26),(R Z6747 u10 10),(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u49 Z2514 49),Z3762⟩,⟨⟨(R u79 Z341 79),(R Z5605 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u86 Z1546 86),(R Z7108 u10 10),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R (R (R Z3016 u90 90) u106 106) u114 114),(R Z4108 u76 76)⟩,⟨⟨Z679,(R Z6120 u10 10),Z679,Z679⟩,⟨(R u102 Z1958 102),(R (R Z7277 u82 82) u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u63 Z3239 63),Z4632⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6464,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u124 Z2274 124),Z7604,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3467,Z4858⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5217 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1389,(R Z6890 u10 10),Z1389,Z1389⟩,(R u49 Z2707 49),Z3861⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5747 u120 120),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1644,(R (R Z7130 u10 10) u104 104),Z1644,Z1644⟩,(R u124 Z3109 124),Z4188⟩,⟨⟨Z716,(R Z6167 u10 10),Z716,Z716⟩,⟨(R Z2025 u104 104),(R Z7490 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3261 127),(R Z4726 u120 120)⟩,⟨⟨(R u86 Z1053 86),Z6555,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2344,(R Z7668 u104 104),Z2344,Z2344⟩,Z3566,(R (R (R Z4922 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5264 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1468,(R Z7017 u104 104),Z1468,Z1468⟩,(R u102 (R u86 Z2789 86) 102),(R Z3976 u76 76)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z5870 u120 120),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z7165 u10 10),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u127 Z3152 127),(R (R Z4252 u20 20) u84 84)⟩,⟨⟨(R u79 Z746 79),(R Z6216 u82 82),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2133 u106 106),(R (R Z7524 u88 88) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3320,Z4757⟩,⟨⟨Z1154,(R Z6635 u104 104),Z1154,Z1154⟩,⟨Z2378,Z7759,Z2378,Z2378⟩,Z3632,(R Z5032 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5101,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1277,Z6699,Z1277,Z1277⟩,Z2475,Z3719⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z5456,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 Z1513 26),(R (R Z7090 u10 10) u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u113 Z2947 113),(R Z4040 u120 120)⟩,⟨⟨(R u15 Z630 15),Z6079,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1893 u38 38),(R Z7233 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3221,Z4510⟩,⟨⟨(R u15 Z768 15),(R Z6382 u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2230,(R Z7562 u88 88),Z2230,Z2230⟩,Z3437,(R Z4810 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5179,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1306 26),(R Z6794 u88 88),(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R u113 Z2537 113),Z3774⟩,⟨⟨Z349,Z5659,Z349,Z349⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7112 u10 10),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 (R u124 Z3050 124) 127),(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R Z694 u10 10),(R Z6126 u10 10),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u102 Z1969 102),(R Z7286 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u127 Z3249 127),(R Z4640 u120 120)⟩,⟨⟨Z936,Z6494,Z936,Z936⟩,⟨Z2303,Z7626,Z2303,Z2303⟩,Z3493,(R Z4891 u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5236 u20 20) u84 84),Z141,Z141⟩,⟨Z1394,(R Z6912 u82 82),Z1394,Z1394⟩,(R u113 Z2732 113),Z3874⟩,⟨⟨(R u65 Z437 65),(R Z5825 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1656 u88 88),(R Z7135 u10 10),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u124 Z3113 124),(R (R Z4204 u20 20) u84 84)⟩,⟨⟨Z722,(R Z6182 u82 82),Z722,Z722⟩,⟨Z2038,(R Z7500 u88 88),Z2038,Z2038⟩,(R u63 Z3268 63),(R Z4739 u76 76)⟩,⟨⟨(R u86 Z1111 86),Z6568,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u42 Z2349 42),(R Z7690 u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3589,(R (R (R Z4929 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5288 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1478,(R (R Z7041 u10 10) u82 82),Z1478,Z1478⟩,(R u63 Z2814 63),Z3992⟩,⟨⟨(R u15 Z531 15),(R Z5974 u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 Z1796 100),(R Z7183 u82 82),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z3163 127),Z4424⟩,⟨⟨(R u79 Z750 79),(R Z6231 u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u42 Z2138 42),(R Z7530 u88 88),(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3352,Z4767⟩,⟨⟨Z1174,(R Z6651 u104 104),Z1174,Z1174⟩,⟨(R u102 Z2388 102),Z7770,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3641,(R Z5047 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5132,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1285 u90 90),(R Z6714 u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2479,Z3739⟩,⟨⟨(R u15 Z308 15),(R Z5461 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1529,(R Z7095 u10 10),Z1529,Z1529⟩,(R u113 Z2956 113),(R (R (R Z4056 u20 20) u76 76) u84 84)⟩,⟨⟨(R u79 Z647 79),Z6099,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1900 102),(R Z7247 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3225,Z4536⟩,⟨⟨(R u79 Z792 79),Z6404,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2240,(R Z7571 u104 104),Z2240,Z2240⟩,Z3455,Z4838⟩⟩,⟨⟨⟨Z88,(R Z5187 u120 120),Z88,Z88⟩,⟨Z1355,(R Z6805 u88 88),Z1355,Z1355⟩,(R u49 Z2547 49),Z3823⟩,⟨⟨Z365,Z5727,Z365,Z365⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7117 u10 10),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3063 127),Z4146⟩,⟨⟨Z702,(R (R Z6143 u10 10) u104 104),Z702,Z702⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z7355 u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u127 Z3253 127),Z4678⟩,⟨⟨(R (R Z965 u84 84) u115 115),Z6516,(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,⟨Z2318,(R Z7636 u104 104),Z2318,Z2318⟩,Z3500,Z4900⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5247 u20 20) u84 84),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u26 Z1406 26),(R Z6954 u88 88),(R u26 Z1406 26),(R u26 Z1406 26)⟩,(R u113 Z2743 113),Z3879⟩,⟨⟨(R u65 Z449 65),Z5834,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7152 u10 10) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u124 (R u116 Z3117 116) 124),(R (R Z4212 u20 20) u84 84)⟩,⟨⟨(R u15 Z730 15),(R Z6190 u82 82),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7508 u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 (R u124 Z3291 124) 127),(R Z4746 u76 76)⟩,⟨⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z6599,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u42 Z2355 42),Z7736,(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3613,(R (R (R (R Z4934 u20 20) u76 76) u84 84) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5300 u20 20) u84 84) u120 120),Z247,Z247⟩,⟨Z1495,(R (R Z7047 u10 10) u82 82),Z1495,Z1495⟩,(R u127 Z2847 127),Z4004⟩,⟨⟨(R u79 Z556 79),Z6007,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1846 100),(R (R Z7204 u82 82) u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z3177,Z4448⟩,⟨⟨(R u79 Z754 79),Z6280,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u42 Z2144 42),(R (R Z7539 u88 88) u104 104),(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z3373,(R (R Z4773 u20 20) u84 84)⟩,⟨⟨(R Z1180 u88 88),Z6656,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2397 u106 106),(R Z7832 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3647,(R (R Z5058 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19092 ok19092)
