import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s35298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 1098959680723976212) (lf 57349)) (node (lf 466983) (lf 6862999522521609830416) (lf 466983) (lf 466983)) (node (lf 120410416439435) (lf 12482723894) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 1099000915765919782) (lf 7584211047) (lf 7584211047))) (node (node (lf 1006739467) (lf 3187075) (lf 93464394432554) (lf 1006739467)) (node (lf 131954281660588) (lf 9297969746852769595420) (lf 131954281660588) (lf 131954281660588)) (node (lf 64327672078421) (lf 119859653066816) (lf 64327672078421) (lf 64327672078421)) (node (lf 138554908754148) (lf 1004423676470984774) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10182981046450943836164) (lf 927836092177694764) (lf 9003074058645175894072) (lf 10182981046450943836164)) (node (lf 12953526453) (lf 7084360466799689891884) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 138552827412566) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 1044926382142177288) (lf 1056863) (lf 1056863))) (node (node (lf 120957017759898) (lf 13825761358) (lf 134155988795480) (lf 120957017759898)) (node (lf 680003) (lf 6862999539014284247086) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 93464864047116) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 93464394285068) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3408215) (lf 1098959680724205588) (lf 1204363)) (node (lf 102815948431499) (lf 837748701165731856) (lf 102815948431499) (lf 102815948431499)) (node (lf 16040714383) (lf 16107044918) (lf 16040714383) (lf 16040714383)) (node (lf 1657395039200723052) (lf 127558315556914) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887652997286160605188) (lf 878287698908119056) (lf 1044936280565547058) (lf 9887652997286160605188)) (node (lf 133603213615283) (lf 837755300651417628) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116066455) (lf 1008911877701107776) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515480) (lf 115455096979538) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 5838921751) (lf 864790095440904244) (lf 15569977404) (lf 5838921751)) (node (lf 1126004372998013082) (lf 7379535393577343860780) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794719) (lf 1008923970718318676) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 828737104132898824) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 1008919579315667022) (lf 1319055) (lf 1319055)) (node (lf 1026930679425286276) (lf 131953073193006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 122610311200780) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522857) (lf 15569747980) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 9002812839971183280166) (lf 10000343173)) (node (lf 4094009357) (lf 123154966773776) (lf 4094009357) (lf 4094009357)) (node (lf 131956429406352) (lf 109963645616186) (lf 131956429406352) (lf 131956429406352)) (node (lf 17248952553) (lf 111057050353724) (lf 17248952553) (lf 17248952553))) (node (node (lf 7600842263877932630150) (lf 774708756574732316) (lf 1062977067354521650) (lf 7600842263877932630150)) (node (lf 4094074901) (lf 113260167282716) (lf 4094074901) (lf 4094074901)) (node (lf 103972048137830297584173128) (lf 1008916274136907848) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16846315707) (lf 134148203995224) (lf 16846315707) (lf 16846315707))) (node (node (lf 101165137297544) (lf 119857706909750) (lf 9002956971651933814852) (lf 101165137297544)) (node (lf 68723839311917) (lf 7600959372857044434988) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101304993) (lf 1135024762164019286) (lf 15101304993) (lf 15101304993)) (node (lf 8657969217) (lf 9002893888271801679880) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830161) (lf 1080983770423492698) (lf 6509830161) (lf 6509830161)) (node (lf 118211393151111) (lf 8855274923874838855732) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255266859) (lf 945837291984273428) (lf 8255266859) (lf 8255266859)) (node (lf 3309875) (lf 127558113525772) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 1044950573411614758) (lf 11208417415)) (node (lf 16040452263) (lf 774704905868115996) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954113218) (lf 8855446063959214129210) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 107764958036036) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422740499) (lf 1008895937198424092) (lf 891813887195267128) (lf 3422740499)) (node (lf 65424633258023) (lf 981870488727535644) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 117661569302606) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 74770817318920) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 12886237248) (lf 1062977068696698950) (lf 14698373275)) (node (lf 1564859) (lf 927836086876094508) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 74773166751752) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 747678904554258444) (lf 3227913) (lf 3227913))) (node (node (lf 827437) (lf 702640712344371216) (lf 827437) (lf 827437)) (node (lf 15638012103) (lf 119858847760436) (lf 15638012103) (lf 15638012103)) (node (lf 13429788193594314407980) (lf 105014501015590) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178821) (lf 801722101559345172) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3359055) (lf 1044942875622146068) (lf 155655)) (node (lf 162731479318536) (lf 810727103401459728) (lf 162731479318536) (lf 162731479318536)) (node (lf 1053962173196812426) (lf 12885426230) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449927727) (lf 105014769680426) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 3391869) (lf 882798991359115306) (lf 11476787339)) (node (lf 1466419) (lf 10469425180) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 138551351017536) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980596) (lf 1062958370959122502) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10182981059645553156100) (lf 981879287706239020) (lf 990899676335603772) (lf 10182981059645553156100)) (node (lf 67624059232307) (lf 8043591158634331406380) (lf 67624059232307) (lf 67624059232307)) (node (lf 12839366271999406669852) (lf 131956428636256) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974959) (lf 7231889363602151653384) (lf 974959) (lf 974959))) (node (node (lf 270359) (lf 1597524) (lf 1099008067020685420) (lf 270359)) (node (lf 1728707) (lf 9297969756748374245422) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611204) (lf 12818284556) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522845) (lf 97860561813516) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3211609) (lf 9003074038853966594068) (lf 1597587)) (node (lf 6862972516324592599178) (lf 7600923328666862616592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16174932169) (lf 8053751862) (lf 16174932169) (lf 16174932169)) (node (lf 202318730371182) (lf 882810542673657912) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 3154255887) (lf 837759150552727568) (lf 990889780730888242) (lf 3154255887)) (node (lf 8929061900174174208146) (lf 864776895999770652) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553853078) (lf 1135012667536113728) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259286072) (lf 127558315819090) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14429642899) (lf 981891933230809140) (lf 1062970465587003452) (lf 14429642899)) (node (lf 35738222026781) (lf 8264979109117012951084) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 1008926169741606996) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 9002839845076273135624) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 119857706909780) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768226848834) (lf 837768490630168628) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131957033582820) (lf 129755190755340) (lf 131957033582820) (lf 131957033582820)) (node (lf 3309867) (lf 107758045659148) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3514795) (lf 8707691956389057855526) (lf 1105927)) (node (lf 11068532865973856059404) (lf 9298086833846011674640) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 50033618231379) (lf 113262180548666) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 120952655151164) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 878300893853155356) (lf 945857082320977976) (lf 10035172900632860393480)) (node (lf 93091568025198314593337364) (lf 123155772080156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 8043744296414825070664) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 1099000919389798492) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946378259) (lf 864793393975787578) (lf 1098986069003272260) (lf 1946378259)) (node (lf 68723570810909) (lf 8265042159511796252716) (lf 68723570810909) (lf 68723570810909)) (node (lf 942181) (lf 12818571352) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 945830694444744712) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953329821) (lf 123158389522528) (lf 12953329821) (lf 12953329821)) (node (lf 8486430125394151096454) (lf 864790090139303988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 990873288258060308) (lf 15906726091) (lf 15906726091)) (node (lf 3473719) (lf 134155988795404) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3506545) (lf 1098969576328855590) (lf 1122313)) (node (lf 8781505959233624260750) (lf 7084333436405832597532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 1135009369001230394) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159669) (lf 1004423676336767044) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10403094675) (lf 89620667629596) (lf 8117513249515194957880) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 1080949680529866780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 13825409102) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 1062924286097981448) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537050976269) (lf 1008911880586788928) (lf 1098989367538155594) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 963864884029325356) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990819) (lf 127556167729160) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 127553281097740) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 6641602564839673528336) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 138550545711156) (lf 13490495625) (lf 13490495625)) (node (lf 139104127639725) (lf 891817740720455718) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293509) (lf 828743699323617300) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 945837291514511380) (lf 1138821)) (node (lf 58827831894059) (lf 864770297587744784) (lf 58827831894059) (lf 58827831894059)) (node (lf 43435743043599) (lf 105561169854518) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194287) (lf 127554758107178) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 3359103) (lf 127554758049834) (lf 13624500363)) (node (lf 32439150206995) (lf 85769960472604) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327135043605) (lf 1080969471202066496) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 111057050468426) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 94568939716652) (lf 127556636950588) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 837764092583657516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 138554572243056) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 801715504489578504) (lf 2105595) (lf 2105595))) (node (node (lf 221207) (lf 15033720928) (lf 221207) (lf 221207)) (node (lf 11953868501719538221060) (lf 105564793733166) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577798375) (lf 108858027065356) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 945857082320945164) (lf 3178789) (lf 3178789)))) (node (node (node (lf 73733) (lf 3391835) (lf 7453250308979743342630) (lf 73733)) (node (lf 8633913991695749628042) (lf 9298023783451228373008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174932113) (lf 7379562422871689527354) (lf 16174932113) (lf 16174932113)) (node (lf 16175194349) (lf 122607895248952) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956871) (lf 13087408144) (lf 882803389405626418) (lf 9731956871)) (node (lf 4094074931) (lf 9298023790048298139676) (lf 4094074931) (lf 4094074931)) (node (lf 66526426882133) (lf 119860189937736) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615675) (lf 120952655151192) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416376969) (lf 1080962874132160564) (lf 891820484265033796) (lf 12416376969)) (node (lf 68723570860085) (lf 7379562415175108132908) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 123153356161108) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 990866690986704904) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 10939727956) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 98961684086836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957033566408) (lf 860278798225293332) (lf 131957033566408) (lf 131957033566408)) (node (lf 3408175) (lf 127556636950540) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 990883183661121574) (lf 4764803079)) (node (lf 25841409253391) (lf 9298239956233342550032) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 131953878499386) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 15571083324) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971768328) (lf 10940022812) (lf 1062950674377441336) (lf 1224996691971768328)) (node (lf 134702591025301) (lf 7896134290838605381660) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825607806998102042) (lf 9298122893429356281928) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68727329366109) (lf 134155989409908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 102265520816186) (lf 1099005865581510724) (lf 10537361555)) (node (lf 95509714816837451367415836) (lf 113261241024556) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1925349) (lf 105012487749640) (lf 1925349) (lf 1925349)) (node (lf 1157563658807279808) (lf 127552476348424) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1843361) (lf 1135039058432458864) (lf 1843361) (lf 1843361)) (node (lf 48933166964805) (lf 900818887158333492) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250187) (lf 1062930883168428052) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 7231871355800711905300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3252619) (lf 1099005863568244774) (lf 9740205138888510980100)) (node (lf 12953444497) (lf 783712105122873372) (lf 12953444497) (lf 12953444497)) (node (lf 48933972369429) (lf 8043681241621995257920) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306044981) (lf 1062957277017636932) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14161207443) (lf 878300894926897196) (lf 127555697573944) (lf 14161207443)) (node (lf 66524279136309) (lf 783720896786710572) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 15033172052) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975724) (lf 7231790284410349322248) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127537679366701088780) (lf 1135012670153392192) (lf 1062964968028831826) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 1135001672419541036) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 1062924286098661384) (lf 7852630117) (lf 7852630117)) (node (lf 3440913) (lf 828753594659684364) (lf 3440913) (lf 3440913))) (node (node (lf 30239724199943) (lf 8264916043329066860560) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 963869282075836468) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 122606687289382) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227975) (lf 1044936278552281108) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 9002956945263654748180) (lf 1138823)) (node (lf 10994736881380184383498) (lf 79172890705936) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16040714443) (lf 13825065014) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 882810542271004722) (lf 16040911023) (lf 16040911023))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 1062977066817650730) (lf 80999653353768227677749252)) (node (lf 11289920815357227335731) (lf 102265050841116) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 103367511432038939215052822) (lf 8855401031261475225664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 127558315753546) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 13087653934) (lf 115454627168316) (lf 810733704834072708)) (node (lf 138001260044443) (lf 94563637575724) (lf 138001260044443) (lf 138001260044443)) (node (lf 138553499295962) (lf 9298122896727891165262) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105535) (lf 9002812823478508863496) (lf 2105535) (lf 2105535))) (node (node (lf 778255) (lf 1335416) (lf 778255) (lf 778255)) (node (lf 125907571875973) (lf 900815588623450158) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 12818513932) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 107756703416332) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 801731997163995174) (lf 4630618117)) (node (lf 7315234859) (lf 900799098364952592) (lf 7315234859) (lf 7315234859)) (node (lf 16175079569) (lf 8265006138411358617658) (lf 16175079569) (lf 16175079569)) (node (lf 16175177961) (lf 1098979471933562936) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892706443) (lf 1008913528579162128) (lf 990889780731117618) (lf 13892706443)) (node (lf 7852171315) (lf 8265042150715703230492) (lf 7852171315) (lf 7852171315)) (node (lf 53332287332425) (lf 138551887888456) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980599019) (lf 129755190755416) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416458889) (lf 102265520603190) (lf 945863679793578052) (lf 12416458889)) (node (lf 35738221977645) (lf 8265006130714777223212) (lf 35738221977645) (lf 35738221977645)) (node (lf 106390194929471084095537184) (lf 138546787582036) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034801) (lf 7748515291257270468616) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 1008923977362178134) (lf 2214830097) (lf 2214830097)) (node (lf 127008023060679) (lf 7084387492795500675124) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742795) (lf 882810540257738772) (lf 7315742795) (lf 7315742795)) (node (lf 3522863) (lf 120952453791756) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 882796792335859750) (lf 11208302727)) (node (lf 11745452199) (lf 7379472334386467536924) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020456222074355730) (lf 963872580610719802) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 909834889686761540) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 927848736091652124) (lf 882806687940509752) (lf 1204243)) (node (lf 134152566751380) (lf 85769960718364) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003542139083) (lf 1008916275747618888) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419804) (lf 666607512983797768) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 1080971125435793466) (lf 127556637098054) (lf 12550627475)) (node (lf 516155) (lf 123156845821996) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 891787499385962504) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 9003001974662858768392) (lf 3252619) (lf 3252619))) (node (node (lf 1400995) (lf 6641530507245635469328) (lf 1400995) (lf 1400995)) (node (lf 1477229061188665352) (lf 9298059832039456702516) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1941613) (lf 860285396503117862) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 6789167512429386874900) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13490004101) (lf 3449251) (lf 828755793951522858) (lf 13490004101)) (node (lf 16174817453) (lf 7379508363183486566428) (lf 16174817453) (lf 16174817453)) (node (lf 64327135158341) (lf 9298059838636526469184) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434528969722038816768052) (lf 909835982755938374) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1220629) (lf 900814494413422636) (lf 8707854095871248138296) (lf 1220629)) (node (lf 4362543157) (lf 783720898799976492) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605909) (lf 119861129461846) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609204256988) (lf 1044916486537379848) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506840682645) (lf 963880284506996808) (lf 9003074072938827055186) (lf 121506840682645)) (node (lf 1597507) (lf 9298167914032467279916) (lf 1597507) (lf 1597507)) (node (lf 958565) (lf 105013292728332) (lf 958565) (lf 958565)) (node (lf 3178773) (lf 1062940778772611084) (lf 3178773) (lf 3178773))) (node (node (lf 126455515504802) (lf 7084333429808762830864) (lf 126455515504802) (lf 126455515504802)) (node (lf 12175328513094792527882) (lf 8265105214304626065460) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135037413930598572) (lf 127558315458598) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3424585) (lf 81369766526996) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90117) (lf 3260747) (lf 7748515297854340235284) (lf 90117)) (node (lf 319497) (lf 7379508356586416799760) (lf 319497) (lf 319497)) (node (lf 1053962173398212802) (lf 1008908577555300406) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 93464864194602) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885787659) (lf 3219847) (lf 990885382684377130) (lf 2885787659)) (node (lf 131953073684624) (lf 837755296490635292) (lf 131953073684624) (lf 131953073684624)) (node (lf 51133264076821) (lf 123158187999296) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135041812513980596) (lf 127556637941830) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10182981059645553156114) (lf 927848737165393964) (lf 891820483057057852) (lf 10182981059645553156114)) (node (lf 12886417588) (lf 7379508371979579588652) (lf 12886417588) (lf 12886417588)) (node (lf 68725987057693) (lf 123159932829786) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 8707610875103090622472) (lf 1007735) (lf 1007735))) (node (node (lf 120956816408724) (lf 13826023502) (lf 1099008059235991640) (lf 120956816408724)) (node (lf 1614019) (lf 7379508373079091216430) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 105015306240012) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 990885382684229644) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3424599) (lf 9003001981259928535060) (lf 1335435)) (node (lf 129205167038635) (lf 8264979093723850162192) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532684431) (lf 983094) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657395039200723052) (lf 1099000916571226162) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1171471) (lf 774708755769425936) (lf 9002839868166017318962) (lf 1171471)) (node (lf 837768498751226002) (lf 9297996768450533867548) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108007568553951430) (lf 9298167925027583557696) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259515448) (lf 122609640079442) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237139) (lf 12080930868) (lf 129749620555836) (lf 1237139)) (node (lf 9224227823600260169882) (lf 102266124582956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 1080981565829988436) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 8117396129536604045320) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 1080977173353726030) (lf 1564833) (lf 1564833)) (node (lf 125357547602052) (lf 11677925422) (lf 125357547602052) (lf 125357547602052)) (node (lf 132506789404873) (lf 15570821132) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162411) (lf 129749620326412) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 828753594928267302) (lf 13221568645)) (node (lf 7315365933) (lf 131951059927056) (lf 7315365933) (lf 7315365933)) (node (lf 1080987069697294480) (lf 900822185693216826) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1974505) (lf 12818513980) (lf 1974505) (lf 1974505))) (node (node (lf 1187857) (lf 878296495806578716) (lf 1099005864373551154) (lf 1187857)) (node (lf 7852236853) (lf 10469670940) (lf 7852236853) (lf 7852236853)) (node (lf 12691792317210438565960) (lf 1080973869248577608) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16846250203) (lf 134155384815704) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165808402568) (lf 123156241842230) (lf 990899676335767620) (lf 101165808402568)) (node (lf 68723839311901) (lf 900814489111822380) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 1008926171352268890) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 1044943974328483848) (lf 8657838145) (lf 8657838145))) (node (node (lf 6510092321) (lf 1080987066810892384) (lf 6510092321) (lf 6510092321)) (node (lf 127008023044231) (lf 9297996781644673400884) (lf 127008023044231) (lf 127008023044231)) (node (lf 7181262891) (lf 105013293285396) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 1062970465587003404) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3441009) (lf 9002956955159259398182) (lf 13355901063)) (node (lf 96218744414351) (lf 9297933718055750565916) (lf 96218744414351) (lf 96218744414351)) (node (lf 981902380672499858) (lf 1008908579166224442) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056519836713138) (lf 107758515585092) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422773267) (lf 1008913529384468508) (lf 1044943977549709368) (lf 3422773267)) (node (lf 93694038668630720082395158) (lf 8855446047466539712540) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407855771) (lf 119860592590926) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245789) (lf 882780298318807048) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8043618171440365453450) (lf 12885450816) (lf 1099005865715728454) (lf 8043618171440365453450)) (node (lf 1564847) (lf 8043708252224643252268) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 122604674023432) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 828743699054886924) (lf 3178765) (lf 3178765))) (node (node (lf 434181) (lf 8264843985735028801552) (lf 434181) (lf 434181)) (node (lf 13490512009) (lf 123157382692916) (lf 13490512009) (lf 13490512009)) (node (lf 13429788191944845590572) (lf 122606687060006) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3195205) (lf 801722103438393364) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3440975) (lf 8707745989688981749780) (lf 155659)) (node (lf 1400875) (lf 7896017190651223769104) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 105558753935414) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 93464864423978) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 3416479) (lf 1044942877098541098) (lf 13624270987)) (node (lf 32439284441139) (lf 85767544553500) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 927847081992372288) (lf 64327672045637) (lf 64327672045637)) (node (lf 138554908639412) (lf 1098987168514957382) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10537312403) (lf 1008900885470511148) (lf 127556502716476) (lf 10537312403)) (node (lf 33539064422427) (lf 8264952087519248678956) (lf 33539064422427) (lf 33539064422427)) (node (lf 105181121531399715726983196) (lf 15033368672) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 974943) (lf 1044928581165465608) (lf 974943) (lf 974943))) (node (node (lf 270351) (lf 14362894422) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 102266258800686) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 6375833612) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 127555294609420) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 6567806593440074252326) (lf 7158066364012550996100)) (node (lf 8633913991695816810658) (lf 7896071233846752313360) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13893181585) (lf 117655797940278) (lf 13893181585) (lf 13893181585)) (node (lf 202318730371180) (lf 882806688410271800) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 5301739535) (lf 864780748316999696) (lf 127555294691378) (lf 5301739535)) (node (lf 1089973376418857106) (lf 8265006121918684200988) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 113263120072776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125068344) (lf 1062964968028889170) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14429642887) (lf 1008905283517022260) (lf 1098999263142838332) (lf 14429642887)) (node (lf 68723839311931) (lf 8855274919476792344620) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 119854821228628) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 882780298319200264) (lf 1958079) (lf 1958079))) (node (node (lf 1564827) (lf 123156241842260) (lf 1564827) (lf 1564827)) (node (lf 98530627489893313900199942) (lf 864790088797044788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110461640) (lf 129749620613132) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375405) (lf 127556502716428) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 9002839861568947552294) (lf 1006706695)) (node (lf 15906218155) (lf 1008885487811330064) (lf 15906218155) (lf 15906218155)) (node (lf 47834460741651) (lf 12482936890) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679219) (lf 122610311200828) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224988445433233416) (lf 89620667088924) (lf 101160975827000) (lf 1224988445433233416)) (node (lf 101716973740181) (lf 131951865233436) (lf 101716973740181) (lf 101716973740181)) (node (lf 67626206978123) (lf 8265105225299742343240) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 129757942898796) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 12483584058) (lf 1044956072983101508) (lf 3959660571)) (node (lf 68723570745373) (lf 8855337969871575646252) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 74773166129160) (lf 942187) (lf 942187)) (node (lf 17248952545) (lf 1044950571398348808) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813469) (lf 1135030262339436640) (lf 15100813469) (lf 15100813469)) (node (lf 8486466154191170060422) (lf 9298023803242437673012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 127556167827476) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 6567788569145960087572) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1140924423) (lf 3539313) (lf 1044956070969835558) (lf 1140924423)) (node (lf 12953444525) (lf 95667980976156) (lf 12953444525) (lf 12953444525)) (node (lf 51133264076883) (lf 109964048269376) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867093) (lf 127556503724100) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 1134996726765027356) (lf 1044950574619574328) (lf 12013707411)) (node (lf 1515577) (lf 9298239962830412316700) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 138552290541646) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 6124985639985762959368) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237020685) (lf 1008911876090257472) (lf 1044956073385754698) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 1008900880974118956) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1597603) (lf 127552476405768) (lf 1597603) (lf 1597603)) (node (lf 3326221) (lf 1098959680723648524) (lf 3326221) (lf 3326221))) (node (node (lf 3691372583) (lf 774698304369164304) (lf 3691372583) (lf 3691372583)) (node (lf 128106595131529) (lf 927840484922605620) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091621) (lf 945860936248999974) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342661) (lf 7231952420594004721684) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 8117513229723985657876) (lf 1204357)) (node (lf 10994520702001000833034) (lf 9664118800) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12322920488879339945998) (lf 13422362678) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943823) (lf 127558315491370) (lf 16040943823) (lf 16040943823))) (node (node (lf 909820593553129611) (lf 3383707) (lf 1062942977796276266) (lf 909820593553129611)) (node (lf 63225878454323) (lf 1134992876326273052) (lf 63225878454323) (lf 63225878454323)) (node (lf 1761367) (lf 105561170018368) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 990902975072010314) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147990677) (lf 1135001675037114412) (lf 111056580591676) (lf 12147990677)) (node (lf 102816351084699) (lf 864785690750533676) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977949) (lf 16912449656) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 7231925392399170682888) (lf 2105591) (lf 2105591))) (node (node (lf 221199) (lf 15033983072) (lf 221199) (lf 221199)) (node (lf 11953940559313576148996) (lf 864786791604420654) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 111057050353676) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 990893079265738764) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 1044928583178731558) (lf 4630585349)) (node (lf 1417261) (lf 109960827043856) (lf 1417261) (lf 1417261)) (node (lf 16175079625) (lf 105565599039546) (lf 16175079625) (lf 16175079625)) (node (lf 16175194345) (lf 127556168122424) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 927848735286345744) (lf 1044942877635412018) (lf 11745239183)) (node (lf 33538661834773) (lf 109961632350236) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348809) (lf 123158724870216) (lf 53332287348809) (lf 53332287348809)) (node (lf 8255135803) (lf 15570821208) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805747849) (lf 1135006073083625524) (lf 1044943978355015748) (lf 10805747849)) (node (lf 33539064438813) (lf 105564659515436) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555800609) (lf 1135030259721961556) (lf 53332555800609) (lf 53332555800609)) (node (lf 8658067569) (lf 127552476119048) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826967) (lf 13087211604) (lf 1826967) (lf 1826967)) (node (lf 118211393167559) (lf 963869282075590708) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 1004400583371014164) (lf 1925227) (lf 1925227)) (node (lf 3440943) (lf 115454627168268) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 127554489384998) (lf 4765048839)) (node (lf 11142112669538808283150) (lf 1134986279257047056) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102157552558725185994768402) (lf 12483231802) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 129749620613180) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187983) (lf 10469531676) (lf 1098979471933276216) (lf 1187983)) (node (lf 101167217918100) (lf 963856087936303132) (lf 101167217918100) (lf 101167217918100)) (node (lf 121510733439179) (lf 8265123239698251857992) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 134155988795487) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 981886984287633466) (lf 9003074065242245660740) (lf 10537361547)) (node (lf 95509714830349899516968988) (lf 11543412780) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1990885) (lf 122604673794056) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1062924286098604040) (lf 3162371) (lf 3162371))) (node (node (lf 15100813457) (lf 1135039060579942512) (lf 15100813457) (lf 15100813457)) (node (lf 40136939708425) (lf 7896107282434980642868) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 1098983322371915796) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 747678907909849108) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9731907719) (lf 3375481) (lf 9003074048749571244070) (lf 9731907719)) (node (lf 16174817455) (lf 810733698457960476) (lf 16174817455) (lf 16174817455)) (node (lf 51132995625029) (lf 8265042170506912530496) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305913909) (lf 1062957271447494724) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013756563) (lf 94568939175980) (lf 1062950674377670712) (lf 12013756563)) (node (lf 4362543159) (lf 6862972516317008347180) (lf 4362543159) (lf 4362543159)) (node (lf 53332555817045) (lf 16107044948) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606975708) (lf 7305577260705321746440) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280084) (lf 13423108168) (lf 1098993765584666706) (lf 85837127663781805736280084)) (node (lf 12953526433) (lf 8265105209906579554348) (lf 12953526433) (lf 12953526433)) (node (lf 7315693637) (lf 1098983321566609416) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 91263491948556) (lf 3457297) (lf 3457297))) (node (node (lf 56628540203047) (lf 774698308798349328) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 1008905279020630068) (lf 58829979639883) (lf 58829979639883)) (node (lf 9298240007368016167084) (lf 1004423674323501094) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3260743) (lf 8707691946493453205524) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 990873288056700948) (lf 1204359)) (node (lf 102816082665643) (lf 1134986279256506384) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893197967) (lf 688182) (lf 13893197967) (lf 13893197967)) (node (lf 16040714415) (lf 105015306551346) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 1099005863836680234) (lf 9887652990688889487364)) (node (lf 11289920813158069854226) (lf 837755298235498524) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 135804116164807) (lf 963875881427320896) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 1062960569982378058) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 98966985687092) (lf 127557442355260) (lf 1237015)) (node (lf 855786745484361882) (lf 1008900880973873196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123160135155868) (lf 8265123242996786741326) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056439) (lf 828737102253850632) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 1597560) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125357748953282) (lf 113261375242286) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577781959) (lf 6376062988) (lf 16577781959) (lf 16577781959)) (node (lf 3375401) (lf 115454224334860) (lf 3375401) (lf 3375401)))) (node (node (node (lf 172037) (lf 3342685) (lf 7231925408891845099558) (lf 172037)) (node (lf 33538124898317) (lf 113259361976336) (lf 33538124898317) (lf 33538124898317)) (node (lf 131956429406408) (lf 8855301948771138011194) (lf 131956429406408) (lf 131956429406408)) (node (lf 17248952557) (lf 1099000916973879352) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222791) (lf 1080971122617221136) (lf 127555294920754) (lf 11745222791)) (node (lf 4094107701) (lf 8855337961075482624028) (lf 4094107701) (lf 4094107701)) (node (lf 66526963769429) (lf 927851480038883400) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599003) (lf 129749620613208) (lf 16980599003) (lf 16980599003))) (node (node (lf 828750302433935496) (lf 105564055535670) (lf 8117513256112264724548) (lf 828750302433935496)) (node (lf 35738221977629) (lf 864785694508711980) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450695200) (lf 8265123247394833252438) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 882780299661443080) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346525) (lf 117660831383638) (lf 4362346525) (lf 4362346525)) (node (lf 118210990497927) (lf 7379535397975390371892) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742763) (lf 882786897200971796) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 15569977356) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 1044942876830105638) (lf 13355786375)) (node (lf 11745452175) (lf 94568469331996) (lf 11745452175) (lf 11745452175)) (node (lf 133605361377491) (lf 1008908577555513402) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 909834883244310596) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 89620667334684) (lf 8117450199120411656248) (lf 1543675923)) (node (lf 134152768102548) (lf 1134992876326518812) (lf 134152768102548) (lf 134152768102548)) (node (lf 121510733373595) (lf 1080973869785677896) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 747672307484426248) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 102265521111098) (lf 1062958370959065158) (lf 14698111123)) (node (lf 516151) (lf 131952938975276) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 909801897895477256) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 1062977064535949320) (lf 3285391) (lf 3285391))) (node (node (lf 1466531) (lf 6862891436130552741904) (lf 1466531) (lf 1466531)) (node (lf 1477229061188648968) (lf 113261777895476) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 68727060930605) (lf 801731999512805414) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506497) (lf 765693304540315668) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13490069641) (lf 3473785) (lf 7453313361573549899818) (lf 13490069641)) (node (lf 16174653585) (lf 98966515908636) (lf 16174653585) (lf 16174653585)) (node (lf 46734814781461) (lf 113262583201856) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676543674628493180980) (lf 945864779774967878) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004465171) (lf 900827139401121836) (lf 9003002001051137835064) (lf 29139004465171)) (node (lf 66524816023605) (lf 8264925065921484406828) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398294557) (lf 123159664394326) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 9002677715489687502856) (lf 1056891) (lf 1056891))) (node (node (lf 87971467575444) (lf 1008916280780783688) (lf 127558113525848) (lf 87971467575444)) (node (lf 565315) (lf 1080958476622889004) (lf 565315) (lf 565315)) (node (lf 827461) (lf 81370235961356) (lf 827461) (lf 827461)) (node (lf 3277077) (lf 1098969576328445964) (lf 3277077) (lf 3277077))) (node (node (lf 1035923583015338118) (lf 95667175669776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328519691862294538) (lf 8855446060660679245876) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135039063399366828) (lf 1062954526560845862) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3490121) (lf 990873288056471572) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 882786896731209748) (lf 155653)) (node (lf 3825524745) (lf 98965710602256) (lf 3825524745) (lf 3825524745)) (node (lf 981897982089117834) (lf 1135009369000722486) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 882810541734133802) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 3309947) (lf 127554757820458) (lf 5033271307)) (node (lf 131954281660560) (lf 864776894657511452) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327403610181) (lf 131954281152576) (lf 64327403610181) (lf 64327403610181)) (node (lf 138554908754100) (lf 127556637155398) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10182981059645083369476) (lf 107213927120940) (lf 945863679390810172) (lf 10182981059645083369476)) (node (lf 1531963) (lf 98967589650476) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 14630715482) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 9002758780282980319240) (lf 1007727) (lf 1007727))) (node (node (lf 120957017759892) (lf 1335380) (lf 1062977070173093980) (lf 120957017759892)) (node (lf 1630403) (lf 98967723868206) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 105015708942348) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 127554757672972) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3490135) (lf 1062977065341255700) (lf 1597579)) (node (lf 129204227498123) (lf 9297996761853464100880) (lf 129204227498123) (lf 129204227498123)) (node (lf 8781650092016033906830) (lf 16912449590) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 202317723713644) (lf 101161445589048) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1140973579) (lf 810737552788455440) (lf 882803388063383602) (lf 1140973579)) (node (lf 1089973376486105250) (lf 7379562406379015110684) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 999917328870719638) (lf 1080969471739166784) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950812216) (lf 127557443248210) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237127) (lf 13087703092) (lf 134148203937852) (lf 1237127)) (node (lf 35738222026805) (lf 837764094328520748) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 117655797940308) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 1044936277746974728) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 1135020368882270286) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 138550143057966) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 15570034700) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244331) (lf 134148203708428) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 828753596807315494) (lf 13221666949)) (node (lf 7315234829) (lf 9664659472) (lf 7315234829) (lf 7315234829)) (node (lf 131956429357200) (lf 8265042167208377647162) (lf 131956429357200) (lf 131956429357200)) (node (lf 2105585) (lf 6376063036) (lf 2105585) (lf 2105585))) (node (node (lf 9346855575561) (lf 878297595318222876) (lf 9003074055346641010738) (lf 9346855575561)) (node (lf 64325524299797) (lf 117658213859356) (lf 64325524299797) (lf 64325524299797)) (node (lf 12691900407449987498068) (lf 109959216529480) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16846250171) (lf 127558113550428) (lf 16846250171) (lf 16846250171))) (node (node (lf 101165808386184) (lf 131952334995510) (lf 127556502880324) (lf 101165808386184)) (node (lf 33538661785629) (lf 7896107278036934131756) (lf 33538661785629) (lf 33538661785629)) (node (lf 843877) (lf 9298167939321234718810) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 8707754990291166740488) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319069) (lf 1080987068958376032) (lf 1319069) (lf 1319069)) (node (lf 8486466157489772093634) (lf 7379562419573154644020) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040960235) (lf 81370236518420) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 1098999263142838284) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 127554489614374) (lf 13356032135)) (node (lf 131403384971407) (lf 6641611578635998052380) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089988771729391762) (lf 9298167921729048674362) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 122608700555332) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 1080953531236483100) (lf 909828285704781880) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 1008892086491807772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407790235) (lf 123159127523406) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180253) (lf 74772696367112) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1286173) (lf 13087801408) (lf 990902974870650954) (lf 1286173)) (node (lf 1581121) (lf 8265069181109560524844) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 990866691188293640) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 882786895388639244) (lf 3244301) (lf 3244301))) (node (node (lf 827445) (lf 8855139796094808195088) (lf 827445) (lf 827445)) (node (lf 128106595147913) (lf 131953475846196) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788193594314358828) (lf 882810541465698342) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3227973) (lf 1044932980017348628) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 9518817189505810874372) (lf 3457359) (lf 9002893894868871446548) (lf 9518817189505810874372)) (node (lf 32438747504683) (lf 8264952072126085890064) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 1008911876090232886) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 990885382885965866) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 3506557) (lf 8707773023381373927466) (lf 11476885643)) (node (lf 30240126951443) (lf 981870486713974812) (lf 30240126951443) (lf 30240126951443)) (node (lf 51132995510293) (lf 963875879145603136) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 945866978798223434) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 1008913530458210348) (lf 1098986069003108412) (lf 12147925139)) (node (lf 67624059232299) (lf 8855247897879028072492) (lf 67624059232299) (lf 67624059232299)) (node (lf 12839492374438441861148) (lf 138553498501216) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 909407) (lf 8707628889501600137224) (lf 909407) (lf 909407))) (node (node (lf 516129) (lf 14631067738) (lf 516129) (lf 516129)) (node (lf 55531042054213) (lf 9297996778346138517550) (lf 55531042054213) (lf 55531042054213)) (node (lf 6912794663) (lf 107764957872140) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 1098976173398310924) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3293529) (lf 765703200144965670) (lf 1089541)) (node (lf 8633859947400709554314) (lf 8265006115321614434320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16175079631) (lf 123153356161078) (lf 16175079631) (lf 16175079631)) (node (lf 132507192107241) (lf 909828286174543928) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 864770297789153296) (lf 1098976173398392882) (lf 5301985295)) (node (lf 1482805) (lf 8855301932278463594524) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 13422461000) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056315) (lf 1098993770618060882) (lf 2056315) (lf 2056315))) (node (node (lf 10134659209) (lf 1008913530995081268) (lf 129757942218812) (lf 10134659209)) (node (lf 33539064504365) (lf 837764096744439852) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 1135026961187029076) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 891787497708158984) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 123151745450051) (lf 1826971) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 900818886352879668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 134153237331980) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457325) (lf 1098986069003108364) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 882796790993616934) (lf 1543577607)) (node (lf 15839109290) (lf 79172890951696) (lf 15839109290) (lf 15839109290)) (node (lf 50033618214931) (lf 117660227125306) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 15569772604) (lf 8255332403) (lf 8255332403))) (node (node (lf 1224996691971784716) (lf 837759151358033948) (lf 990893079265771576) (lf 1224996691971784716)) (node (lf 134702591025331) (lf 10469965852) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357961242) (lf 8855401035659521736776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084797) (lf 129757942218847) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107144219) (lf 13087752250) (lf 9003002007648207601732) (lf 6107144219)) (node (lf 95507501207548606221221916) (lf 900814491527741484) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13060808272824844976194) (lf 1004400582565707784) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17248952513) (lf 9002956938666584981512) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319057) (lf 1135030264486920288) (lf 1319057) (lf 1319057)) (node (lf 8486466157489704943750) (lf 109963242962996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 127553281712148) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 6789149498030877360148) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133315338247) (lf 3277173) (lf 9003001991155533185062) (lf 40133315338247)) (node (lf 11745468561) (lf 783712102706954268) (lf 11745468561) (lf 11745468561)) (node (lf 48933972369477) (lf 900825484228100160) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867061) (lf 127556502937668) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 1135014318951071772) (lf 9002956965054864048184) (lf 14161191059)) (node (lf 35737953558581) (lf 1134992876326813724) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029609626) (lf 14362001492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 6789068426640514777096) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569877) (lf 1080969474624847936) (lf 990907372917162066) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 1080958476085788716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8929278100447367282850) (lf 127558315212808) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 765703198936973324) (lf 3375377) (lf 3375377))) (node (node (lf 3691307015) (lf 7084324422609508073488) (lf 3691307015) (lf 3691307015)) (node (lf 15638012041) (lf 927840487338524724) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091565) (lf 105014501244966) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162439) (lf 828743701202665492) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3195219) (lf 1044950572203655188) (lf 1335429)) (node (lf 10994736881380318609451) (lf 79170474786832) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 12322920488879339913230) (lf 109956800512054) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943791) (lf 1004403883919212594) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944059559947) (lf 3408255) (lf 8707854088174666743850) (lf 15944059559947)) (node (lf 32439284424723) (lf 7084387479601361141788) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106587207) (lf 1135012667535818816) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 127556906377290) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925125) (lf 1135014320024813612) (lf 127556905418812) (lf 12147925125)) (node (lf 138001260109995) (lf 900814488306368556) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 963883575726997582) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 1044932979212042248) (lf 2105583) (lf 2105583))) (node (node (lf 778267) (lf 16107462768) (lf 778267) (lf 778267)) (node (lf 97926681115941660810297348) (lf 109962840309806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 115461539381260) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 127555697311756) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 8707628905994274553894) (lf 1409392645)) (node (lf 4094009387) (lf 900799095949033488) (lf 4094009387) (lf 4094009387)) (node (lf 15101141137) (lf 864793388674187322) (lf 15101141137) (lf 15101141137)) (node (lf 1974511) (lf 127555697631288) (lf 1974511) (lf 1974511))) (node (node (lf 13892722831) (lf 107212048072720) (lf 9002893911361545863218) (lf 13892722831)) (node (lf 64325524299827) (lf 900805693018800156) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526963769431) (lf 131954818023496) (lf 66526963769431) (lf 66526963769431)) (node (lf 114248065300118170422165562) (lf 15570034776) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 12416458901) (lf 1135006070465912884) (lf 8707755023276515573828) (lf 12416458901)) (node (lf 68723570860077) (lf 864785692092792876) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313249) (lf 131949449314388) (lf 70925010313249) (lf 70925010313249)) (node (lf 8658067553) (lf 1062924286098374664) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564815) (lf 138551552344148) (lf 1564815) (lf 1564815)) (node (lf 127007486189767) (lf 1008905279020384308) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449976939) (lf 1004403881905946644) (lf 7449976939) (lf 7449976939)) (node (lf 3457327) (lf 127557442355212) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 1098969576328626214) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 6641602571436743295004) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438002440724053245970) (lf 138550948364346) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 134155384815676) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187977) (lf 13087506460) (lf 7305793459875714990136) (lf 1187977)) (node (lf 134152768102578) (lf 1008892084881096732) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003542139091) (lf 981894677983346760) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 134155989672052) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 1008908582051905594) (lf 945864779305205830) (lf 12550643867)) (node (lf 1564735) (lf 117659287601196) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 882810539452432392) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 1098953083654438920) (lf 3187075) (lf 3187075))) (node (node (lf 15101075617) (lf 138549404860536) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964745) (lf 8265042163909842763828) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 1099000914557960212) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 1044926382947483668) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490004103) (lf 3408249) (lf 1044932981493743658) (lf 13490004103)) (node (lf 16174669969) (lf 6862999529118679597084) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045651) (lf 8855337980866691924032) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329169461) (lf 1098986074036666436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161240211) (lf 837764099630121004) (lf 1098979471933505592) (lf 14161240211)) (node (lf 66524816023607) (lf 7084333445201925619756) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 983124) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606910172) (lf 7748299118475156291592) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663781805736280076) (lf 13423370312) (lf 9003002015344788996178) (lf 85837127663781805736280076)) (node (lf 17248559289) (lf 963864886311043116) (lf 17248559289) (lf 17248559289)) (node (lf 893029) (lf 1098953083654496264) (lf 893029) (lf 893029)) (node (lf 3490065) (lf 909818389160312844) (lf 3490065) (lf 3490065))) (node (node (lf 56628540137479) (lf 9297933711458680799248) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175328519692063694914) (lf 1080962874132299828) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1080994218402152620) (lf 127556167974950) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3293511) (lf 9002839851673342902292) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 127553281654804) (lf 1335431)) (node (lf 96218878664843) (lf 7084387473004291375120) (lf 96218878664843) (lf 96218878664843)) (node (lf 16040714439) (lf 14362001462) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 97862910935090) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887652997286160605194) (lf 3539327) (lf 828760191998033970) (lf 9887652997286160605194)) (node (lf 11289920815357093109778) (lf 8264979100320919928860) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 118211661586583) (lf 8265123235300205346880) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259798) (lf 1098989367538212938) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3691175955) (lf 837768497676632116) (lf 1098993765584617532) (lf 3691175955)) (node (lf 1126004372998078634) (lf 94566053494828) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138553297944732) (lf 9298239990318203011150) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056431) (lf 7231952413996934955016) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 16912769148) (lf 1319067) (lf 1319067)) (node (lf 109964384813188) (lf 11677630510) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577781927) (lf 14965997580) (lf 16577781927) (lf 16577781927)) (node (lf 3424553) (lf 5906071564) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 7453286337776762372134) (lf 4630683653)) (node (lf 59927477723179) (lf 9664364560) (lf 59927477723179) (lf 59927477723179)) (node (lf 123159128375440) (lf 864793391090106426) (lf 123159128375440) (lf 123159128375440)) (node (lf 17248952557) (lf 107764957872188) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706439) (lf 107212048367632) (lf 1098976173398622258) (lf 13892706439)) (node (lf 3825639445) (lf 900805695434719260) (lf 3825639445) (lf 3825639445)) (node (lf 66526426865737) (lf 963880277192114248) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980598971) (lf 134148203937855) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970997764232) (lf 1335350) (lf 1044950575424880708) (lf 87970997764232)) (node (lf 68723839311925) (lf 9298023798844391161900) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450662432) (lf 1008923972329013334) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658034753) (lf 1044942874816839688) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830173) (lf 1008926174237950042) (lf 6509830173) (lf 6509830173)) (node (lf 127007083520135) (lf 102266661453876) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449960491) (lf 891794096455729172) (lf 7449960491) (lf 7449960491)) (node (lf 3227955) (lf 129749620555788) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 8707745999584586399782) (lf 11208351879)) (node (lf 16040452267) (lf 774704903452196892) (lf 16040452267) (lf 16040452267)) (node (lf 120410953375891) (lf 102262635135034) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 945863686705791044) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 107212853379100) (lf 1044942878038065208) (lf 3422724115)) (node (lf 31339772796967) (lf 963856090218020892) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139035) (lf 1135017065582624840) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 765686706262343688) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 1135009371618508858) (lf 1098987168514900038) (lf 12550627467)) (node (lf 516143) (lf 11543707692) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 945830694914506760) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 1099005861554978824) (lf 3293443) (lf 3293443))) (node (node (lf 434221) (lf 7084252365015470014480) (lf 434221) (lf 434221)) (node (lf 13490512069) (lf 12080283700) (lf 13490512069) (lf 13490512069)) (node (lf 110016824881924623630630956) (lf 1004400584578973734) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522881) (lf 1044928581970771988) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900799099506311300) (lf 3506553) (lf 1044936280028676138) (lf 900799099506311300)) (node (lf 16174817425) (lf 810733700471226396) (lf 16174817425) (lf 16174817425)) (node (lf 64327135158293) (lf 12885590080) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576181) (lf 108858027212870) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801187861) (lf 11544059948) (lf 1062977067757174840) (lf 46732801187861)) (node (lf 8120639541) (lf 810742494550982700) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605853) (lf 131955757547606) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 747672308961034248) (lf 1056887) (lf 1056887))) (node (node (lf 990879889489084564) (lf 109964249989192) (lf 1098999263142838360) (lf 990879889489084564)) (node (lf 581699) (lf 1135001672419835948) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 105014500835340) (lf 15906709733) (lf 15906709733)) (node (lf 3293461) (lf 828755793682972684) (lf 3293461) (lf 3293461))) (node (node (lf 126455045701766) (lf 9297942718657935556624) (lf 126455045701766) (lf 126455045701766)) (node (lf 99740291233317385788735498) (lf 9298239976024551850036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1098983323579875366) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 127553281425428) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90119) (lf 3342667) (lf 8117450179329202356244) (lf 90119)) (node (lf 466953) (lf 7600869285471334072336) (lf 466953) (lf 466953)) (node (lf 1053955576127045770) (lf 900825483422728246) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960495) (lf 882798991828877354) (lf 7449960495) (lf 7449960495))) (node (node (lf 5033517067) (lf 3375485) (lf 1062942977796046890) (lf 5033517067)) (node (lf 131954281644176) (lf 900805692213346332) (lf 131954281644176) (lf 131954281644176)) (node (lf 48933972254741) (lf 12885884992) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416615604) (lf 127558315720774) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 83418980840616371454885892) (lf 963864889196724268) (lf 107758045659196) (lf 83418980840616371454885892)) (node (lf 33539064487979) (lf 810742496564248620) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441861204) (lf 138553095848026) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007711) (lf 6789167505832317108232) (lf 1007711) (lf 1007711))) (node (node (lf 270363) (lf 688195) (lf 1099005867192123484) (lf 270363)) (node (lf 1663171) (lf 810743596075876398) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 101161445556236) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 1062942977795899404) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3178841) (lf 1099005862360285204) (lf 1335443)) (node (lf 102816082649227) (lf 105562780467216) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101190345) (lf 123151745450038) (lf 15101190345) (lf 15101190345)) (node (lf 1657395039200723052) (lf 122607895019576) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140973575) (lf 89619861782544) (lf 97862440943666) (lf 1140973575)) (node (lf 1089970077883973778) (lf 105563585773596) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1108007568553951382) (lf 9298239982621621616704) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872496543863466033208) (lf 127557442461778) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1761431) (lf 107214463991860) (lf 127558113525820) (lf 1761431)) (node (lf 35738222026797) (lf 8043618180232095678508) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 1135024762163740756) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 8707691939896383438856) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 117658683621460) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 8265069182209072152622) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992019110461640) (lf 15571083276) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260715) (lf 945863679390810124) (lf 3260715) (lf 3260715)))) (node (node (node (lf 107762072748165) (lf 3490145) (lf 1044936279760240678) (lf 107762072748165)) (node (lf 59927477723149) (lf 138548129792016) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728595) (lf 9298059835337991585850) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 14965997628) (lf 1990771) (lf 1990771))) (node (node (lf 18143082815497) (lf 810737553593761820) (lf 882806686598266936) (lf 18143082815497)) (node (lf 7852171285) (lf 119857237147676) (lf 7852171285) (lf 7852171285)) (node (lf 1794139) (lf 1135017065582329928) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 127558315901020) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 138549404860470) (lf 1062957271447437380) (lf 1269787)) (node (lf 68723570810925) (lf 8043681230626878980140) (lf 68723570810925) (lf 68723570810925)) (node (lf 876645) (lf 1135026961187274842) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 1044946173351772168) (lf 17249050849) (lf 17249050849))) (node (node (lf 10805813393) (lf 123156242038880) (lf 10805813393) (lf 10805813393)) (node (lf 7896134315035445444742) (lf 105565196386356) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846266603) (lf 122605479329812) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 129757942218764) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 1062940778773020710) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 6862972507520915324956) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089990970752647314) (lf 9298239979323086733370) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306159701) (lf 990899676537126980) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10134659219) (lf 1080971123422527516) (lf 945857082723811384) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 9298167905236374257692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 131955220676686) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 127552475725832) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537319477261) (lf 927847087293972544) (lf 127556905533514) (lf 33537319477261)) (node (lf 70922862567457) (lf 927836089292013612) (lf 70922862567457) (lf 70922862567457)) (node (lf 1990851) (lf 1004423672310235144) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 81369766199308) (lf 3260685) (lf 3260685))) (node (node (lf 1315106070263595012) (lf 9297861653864642740240) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 15638012101) (lf 12080578612) (lf 15638012101) (lf 15638012101)) (node (lf 139104396091627) (lf 882796792805621798) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260741) (lf 9002812830075578630164) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 1044943975133790228) (lf 1106053)) (node (lf 32438747488267) (lf 9297969740255699828752) (lf 32438747488267) (lf 32438747488267)) (node (lf 61028197556295) (lf 1080969471201902646) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194319) (lf 127556168007722) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 3539325) (lf 990885382684606506) (lf 13624369291)) (node (lf 63225610018867) (lf 1008892084880850972) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327672045589) (lf 1008911876090396736) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 111063492919370) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626131) (lf 1080971124496269356) (lf 108857557303356) (lf 99516339626131)) (node (lf 94905178124558541550665754) (lf 9297969755648862617644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441811996) (lf 16107110512) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457138689183988937637950) (lf 6789203534629336137736) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778273) (lf 14631329882) (lf 778273) (lf 778273)) (node (lf 11953940565910847266882) (lf 7379562416274619760686) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040927463) (lf 107758515421196) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 101159096745996) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3359067) (lf 7231889380094826070054) (lf 872488965)) (node (lf 8633913990596238000266) (lf 864770301345923088) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15101190289) (lf 138546787582006) (lf 15101190289) (lf 15101190289)) (node (lf 16175194349) (lf 105015709204536) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956875) (lf 10939924496) (lf 7748515314347014651954) (lf 9731956875)) (node (lf 3825639475) (lf 864776898415689756) (lf 3825639475) (lf 3825639475)) (node (lf 48934106603593) (lf 117661166649416) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389615707) (lf 120959097602136) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416376981) (lf 1080962877555081268) (lf 134155988795452) (lf 12416376981)) (node (lf 33539064504349) (lf 9297996777246626889772) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 1080987063388209236) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 74772696760328) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 123158389325908) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 12080037940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957033582792) (lf 134148203995148) (lf 131957033582792) (lf 131957033582792)) (node (lf 3359023) (lf 108857557303308) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 91265371176998) (lf 2617319431)) (node (lf 1433647) (lf 1134986279256752144) (lf 1433647) (lf 1433647)) (node (lf 63228026183699) (lf 123157785346106) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 15570821180) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784712) (lf 864780749122306076) (lf 127555697344568) (lf 1224996691971784712)) (node (lf 134702322573461) (lf 138548935098396) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357895706) (lf 963880279473832008) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558077) (lf 129757943160940) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6107389979) (lf 927848738104918074) (lf 1062977068562481220) (lf 6107389979)) (node (lf 95509714830349899919687724) (lf 9298059827641410191404) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1892581) (lf 860288693024784392) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 990866690986934280) (lf 17248821441) (lf 17248821441))) (node (node (lf 1581217) (lf 131954482544752) (lf 1581217) (lf 1581217)) (node (lf 1646665) (lf 7600959377255090946100) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 127558315311124) (lf 16040943787) (lf 16040943787)) (node (lf 3277117) (lf 747678906030800916) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4899086345) (lf 3309941) (lf 1062977066549215270) (lf 4899086345)) (node (lf 16174669997) (lf 8264925057125391384604) (lf 16174669997) (lf 16174669997)) (node (lf 64327403610195) (lf 7896107289032050409536) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306045013) (lf 127558315704388) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12013723795) (lf 810742501865848876) (lf 990893079266000952) (lf 12013723795)) (node (lf 3825655861) (lf 6641611587432091074604) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956382669815962) (lf 14630469716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 666607515668217864) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 1080971125838446656) (lf 127557442404434) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 94566053740588) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876069) (lf 1062954524547579912) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 801731996492808204) (lf 3408145) (lf 3408145))) (node (node (lf 6912663591) (lf 94567664025616) (lf 6912663591) (lf 6912663591)) (node (lf 1044945627757707400) (lf 9298086853637220974644) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127590573) (lf 91265841168422) (lf 139104127590573) (lf 139104127590573)) (node (lf 3211591) (lf 8117396136133673811988) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3227987) (lf 8707809040083765051412) (lf 1597573)) (node (lf 10994736874783114616842) (lf 1008885487811084304) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13893198023) (lf 109959216431158) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 122607492366386) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740957921293) (lf 3441023) (lf 9003001993354556440618) (lf 24740957921293)) (node (lf 63225878470707) (lf 7379535384781250838556) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038939215151126) (lf 8265105220901695832128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 127556905590858) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 11678277678) (lf 1098989367538040892) (lf 99516339626117)) (node (lf 138001260109979) (lf 11543167020) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218653) (lf 1008919572671791182) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 8707664918298619166728) (lf 2105567) (lf 2105567))) (node (node (lf 188431) (lf 16107724912) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 7600959373956556062766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 115455096930316) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 1062950674377408524) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3539291) (lf 9002776811174164250662) (lf 106501)) (node (lf 3020251149) (lf 7896107262643771342864) (lf 3020251149) (lf 3020251149)) (node (lf 16174882961) (lf 8043645209526441345082) (lf 16174882961) (lf 16174882961)) (node (lf 16175177961) (lf 127558315606072) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222795) (lf 981891930814890000) (lf 1044943977147056178) (lf 11745222795)) (node (lf 3557187605) (lf 7896107269240841109532) (lf 3557187605) (lf 3557187605)) (node (lf 66526426882121) (lf 13422755912) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599027) (lf 15571083352) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416360585) (lf 1135014320561684532) (lf 909834882774548548) (lf 12416360585)) (node (lf 68723570860061) (lf 8043645201829859950636) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695256) (lf 1135039055815114836) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658067521) (lf 1098953083654209544) (lf 8658067521) (lf 8658067521))) (node (node (lf 8191210140627507527822) (lf 1008923975214694486) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 1135006070465806388) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255283307) (lf 122605479100436) (lf 8255283307) (lf 8255283307)) (node (lf 3506479) (lf 1098993765584617484) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3260781) (lf 7748515307749944885286) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 7084324429206577840156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020455122562727954) (lf 7896134307331279798330) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 891820484734795844) (lf 16443662515) (lf 16443662515))) (node (node (lf 1319057) (lf 927831143905607708) (lf 7748515317645549535288) (lf 1319057)) (node (lf 1098979476296319124) (lf 1080949679992766492) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733439131) (lf 8855446071655795523656) (lf 121510733439131) (lf 121510733439131)) (node (lf 68726792364093) (lf 1099008059235991647) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 1080966176089964602) (lf 1044950575559098438) (lf 14698127515)) (node (lf 532543) (lf 119858310889516) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 882780300131205128) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 1044956068956569608) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 138551552344184) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 8855337974269622157364) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 860280998456541222) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 9002758786880050085908) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9731907717) (lf 3424633) (lf 9002812842170206535722) (lf 9731907717)) (node (lf 12953428113) (lf 7084360458003596869660) (lf 12953428113) (lf 12953428113)) (node (lf 51132995624981) (lf 900825486644019264) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389300) (lf 1098986069003329604) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161436819) (lf 864785697394393132) (lf 1044956072177795128) (lf 14161436819)) (node (lf 8120639543) (lf 95669054717996) (lf 8120639543) (lf 8120639543)) (node (lf 53332555816989) (lf 16912449620) (lf 53332555816989) (lf 53332555816989)) (node (lf 1139548161054703836) (lf 666607517547266056) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506572230805) (lf 109962102210632) (lf 1099005866521034834) (lf 121506572230805)) (node (lf 1153027620231119008) (lf 1008900882584829996) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564549) (lf 1099000913752653832) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 127554489204748) (lf 3522833) (lf 3522833))) (node (node (lf 95668720124038) (lf 6641611572038928285712) (lf 95668720124038) (lf 95668720124038)) (node (lf 12175256455500754599946) (lf 1135006070466052148) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135039063399415980) (lf 127554489671718) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3342663) (lf 882786895388966932) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1062930883168370708) (lf 1597575)) (node (lf 129204361732267) (lf 102264245534736) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893165199) (lf 15033172022) (lf 13893165199) (lf 13893165199)) (node (lf 1974385) (lf 127556168073266) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997285959254020) (lf 734172510832263184) (lf 7748461271151486107698) (lf 9887652997285959254020)) (node (lf 102816485367955) (lf 8855274910680699322396) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164759) (lf 8855446067257749012544) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528305946681) (lf 115461539430482) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691175943) (lf 878304193998700596) (lf 120952453791804) (lf 3691175943)) (node (lf 1126004372998078618) (lf 7084387488397454164012) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138553499295900) (lf 981902372551442516) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056415) (lf 7305739390291907379208) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 16913031292) (lf 1319063) (lf 1319063)) (node (lf 1026930679425286276) (lf 123156980039726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 120952655151116) (lf 15503777959) (lf 15503777959)) (node (lf 3457321) (lf 120952453562380) (lf 3457321) (lf 3457321)))) (node (node (node (lf 565253) (lf 3375457) (lf 1044932981225308198) (lf 565253)) (node (lf 59926403964941) (lf 117657408552976) (lf 59926403964941) (lf 59926403964941)) (node (lf 131955221397648) (lf 9298023806540972556346) (lf 131955221397648) (lf 131955221397648)) (node (lf 1974509) (lf 107758515421244) (lf 1974509) (lf 1974509))) (node (node (lf 13892968591) (lf 1134996725959720976) (lf 9003001997752602951730) (lf 13892968591)) (node (lf 7852204085) (lf 9298059818845317169180) (lf 7852204085) (lf 7852204085)) (node (lf 66526963769417) (lf 981894675970031688) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846315739) (lf 134153237332056) (lf 16846315739) (lf 16846315739))) (node (node (lf 101165808402580) (lf 1597494) (lf 8707809066472044118084) (lf 101165808402580)) (node (lf 35738221912093) (lf 109962706092076) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821469) (lf 1080981566367072342) (lf 17248821469) (lf 17248821469)) (node (lf 8657969249) (lf 8707745983091911983112) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346513) (lf 1008926176385433690) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 837768492375031860) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 909808494965243924) (lf 8255266891) (lf 8255266891)) (node (lf 3277107) (lf 134148203937804) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 9002893904764476096550) (lf 13355835527)) (node (lf 11745419407) (lf 8855211860285916020764) (lf 11745419407) (lf 11745419407)) (node (lf 133605092909203) (lf 1135009369000935482) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 945863680263340100) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 981874339434151964) (lf 9002893914660080746552) (lf 5570207763)) (node (lf 30239992635415) (lf 8265123215508996046876) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 13825114190) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 828737101985054728) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 1135014320964337722) (lf 1044956073117319238) (lf 14698111115)) (node (lf 1581247) (lf 138550008840236) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 105012487979016) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 9003074032256896827400) (lf 3318163) (lf 3318163))) (node (node (lf 368645) (lf 85771570872336) (lf 368645) (lf 368645)) (node (lf 110514274869385) (lf 117659824472116) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429734148749317144620) (lf 860288695038050342) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3547567) (lf 9002776801278559600660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3539321) (lf 8707691958588081111082) (lf 1138699)) (node (lf 105564794618000) (lf 8855247889082935050268) (lf 105564794618000) (lf 105564794618000)) (node (lf 51133264076869) (lf 117660629778496) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104664461493) (lf 990900776048754758) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182836931262867980292) (lf 13087637548) (lf 1099005864776204344) (lf 10182836931262867980292)) (node (lf 8120705081) (lf 6862999537914772619308) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 14362280022) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056879) (lf 747672310840082440) (lf 1056879) (lf 1056879))) (node (node (lf 990879889489084564) (lf 1135017068199903304) (lf 129757942218840) (lf 990879889489084564)) (node (lf 614467) (lf 810743594062610478) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 105014769303564) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 93462515236876) (lf 3326229) (lf 3326229))) (node (node (lf 1035923583015338118) (lf 810727101388193808) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 864793387331960886) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 1098969576328912934) (lf 7584211051) (lf 7584211051)) (node (lf 3195211) (lf 1062930883168141332) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p35298 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45d2961c7130e361bba960c37b007a0414423839488cb19842325291a5222abc550832714c14afe0a9817aa57b1d142f686f0a57714b434d83b909514ae629691ad25361a6c25452b7a002447423d910ca56b074409f446581ee1192959cacd2563140468552af8a421d0c29c921d06dd4ab61c385d50ad94a469488b3b06522cb2955c55d003e07f2954c52903a21d1c2a1431f86c20c7a09dc19d034e04ea953c1d10a853bae77e8eeb02d23b6a952c1c5034e05fa951c0ed08cd4a8694b929aa53f0aac0158227253b0574190529b80b207f294cc52b0a5a118294bc59d0b321cb294ac21b06394a4e238847b1e754a46199833f1879317656c8c5d0652324a947c38901da1192946c6bd063d314e6438acd0652314a1bbc74906ed46861c484648e4b1c9c39291a0a517075c2ca81f8a5130d7c0e78376a3ab02a41ad86050e7e489431487afa3aa1eba943c0a904ad0c861b08320a50b0d8435e8320a50705540c052818baa0244117527f8a2e111293ec083042549ee30c86150ad90e461bd8390a4f3020c10c527787de10741e6527594662acc04b8b3ea2b345648a247a3847e1e8a8acc3d322b149ce39986dca4e3049c253480586fe170c4029268a4df00e4933526d833a069c09e526b86c2194c32b831ca4d3021c10c52678ae60e5a3d1c5730b760dec041803904321e8c1cb47e9907a1fa2932c19d034e050a907c0df00760b1c23e91e923cb4794082477d907a1df28c5c1db024a03bc0fe855b054d211e3f5877f8fa21dfa3c1c5590ab61b2216bc743065206ec0a78359107e21044238893111621243e587830fb6483c0b9918b051203e417582d6a35b167c8d6526381fa05ca930c57d0b2a48ca92fc4bb0a7149761af874f03aa0dda92dc7490de94966302835d0152095292bc8891116218292ac5210e7e14ea929c5710da6178a928c5750b76020c9058217249f474c3c8524d870a14bc29683cca49709a404580bf080d492604382168f7722043dd524796b2176c68641458af215d48a941418282067c0a2524581ee11a2173c35b05cd48661ab9218a48700cc1c95241870a017c05f83cc83f7075c032826103f548fe0ab8153080948f644987aea477210491cc88b0f0548de0e79235824e050a90bc691242d48ce35c86b70ad948c60eb81faa35b075c8d6522f8ba2101c20180230d7e15b2916c35f06ed48ae2bf85a8a453064c06652278c0a18a2912c60503d6095a911c5150ded48862be85c90be9487e29081c3243214ec90ec7db24372124423521983860dc290bc35b03d6181412b819705d1483e359814f061d18361b086c50c1a1cb28fac52b06c21b1c396439f808a0e7a879c66101ee0a9a0c2c6510d0d060e0c1819d030943962a6920f0bc50ebe2c68053075d21560e681428eb315bc878857d21e615fc87a858121b200fc3ac90cb0ebf0b0c12181e68eb3432c3cb875f0fd21e4c3ac885521e2160486c837b007e15fc87a857d21e615bc3698243072e178c8fa85b921c948568fe8792a3eb124424584791fda43bc87380ed23e9484e36885e2a4231d543f051f58aaa154c23c91f4a41f214c440884ca41b1b44247867aa41700dc12281e6a41316e42ef5207858608d40f352058b7608fc2ef52038da61782900c1c5027d47fe3f291fd90e221528fdc2c323f31b4c33d51f381aa10fa3d1d1f30f451d6e3ad886d0cf547de06a807ca3eb439c26984668ffb1ff48f9c8810fc147c600c801100f947be3fe88810f2147b6099812d036d47ae23e80df020d47a62bc82c703cd479e08391e58f2a1dee42e877a8ec71ff44408762a3c71aa43e2889310e5478635d84eaa3b70e1c8ed45e58b2a01840fe45e18bca151c2f051df826a04bc0db51dd8b72178a8edc5d50122101a8ecc6c50639039e07480e7036d1be6297861b08490e761c1839c8def1bdc38886f8a353076c16791a88feb20f43fa51d78e1e18a444891d59126217a3f6c8810ff91d563aa87ec8fdf001415a87eea3a722043d151d1804204621d1c5850745473e2dd8216a39b049c0db48198eb620623f7c3070c960a723dfc75b0f7d1d5e3ab87eea39720044388816a3930e0c1d051c787060e8a402c3f9100a1ea28e2c5e30ffa220442951c38e6618a28e0c58107060f9c1cf51bf8706161c1d151bd8c8616aa8ddc0eb023120163af88048f7b1ef43d2c8710f4946e60768118a36f03448dac8450ee7219c3b945fb825204ac01545f78bf615442fb51b3824a048c01551b18d76055c27551af8152033a8d6c06503f930de3e58893110d0dbe1ab836e9823022412d82308d170b2c07582a68193025c06446858d16154c3424b3785f20bf41778c10964f2cdc19c8325164e2ca42798b24966f46b461b832d166e13cc59c4c37987213cc61b51ad966a0cb461a51aba35611ac23f90d6a357436423990e6a35303ac32b82a6a34f067c0d38180a34b054c0ab8408a3471c6438b91a182ee05e40db519f834206a40c05195858643ea0ffc1d70ab607fa8c9d195233e464a7c4cf8905723e928cfc2bf055e42b28cec7190e2208841905195857646528cdc4491315466638c871102aa0c7a88bc389070e445c88e912b232f13244c75193a326465616182b12145464e84e82b921a5464602e8061036d463e236847f20254636018803b006e3b628c5c1c306d9) (ReplayFast.packedGroup 6 0x48542f1523b837a48ea99ec193046e0c4299dd23d04a94ce60b086c709d918ae39184a88c4b18ac37f8624a66f06ec99ac74106dd4cce3ba87daa6631d0c1b7523ba5e648ec0ba52c78e864b1a997c0ab08254cb62bf85aca657219431453298d7613b2993c603074e1052435c7dd10d54c9698d853ca647015c03e5321829a1abc22484cca63f180c314531d87524c6e90d8868a63320243b653178c16095a98ac59525354c4e06793118eee18a2983c7730f094c0e40c87e6a5c706bc0a152e190da210296dd2f325a746d406752c786de1f6c90d83a880af015402b81b6a57300343c652a18afa16a2914d22902e946de8db92f2a53f066c4285295819a189c3bbc77710d54a1e2be92c8a4cf0ecc25452618156033a92fc0f70cc20aa2928c13d2497003c00d8118a4931b742b886dea487076c94f426786c6099a16bc4f705ad48be0eb9306a43f075c95c52178d1e4b82909c1d7254148361c3924aa40f0bdc90b51fb89764b4a8f4cfd3258d46be39d925e913b15c4906489b8af247ea44cc5712425225e1ab921e819306e4064489586c24c0a449c52b25c5222e29192da900b021c402488986ba4a1a441c363252922060eb926090f30dec9334871848a4942433c37b248521262e19248907b00ec8f448358af2481a3efc387245d0dc61ab837084ab0d7412a43fd86fe0ff229dc1bf235d0ea6290853a86fb0df41d442e986b60ba212bc35d04ad094e1ae825287f30dfc1fc42e586b60b92171c35b05c50db61ab836c86d70d5c1b5436986ae0da21c9c37b07250e3e1bd838e872f0dec1cb4455870211521d5c37d07550eb61be83ac87630df41d844518702114222cc38108b1114e1c08452899f148c26744138a4e104a3eec7df0fb91ee63ef87b88f431f7c3d047778fbe1dda0cdc84903351e1e4248786901f212440747fb909220d23bac8490ee91f4642487fa8f331f443cc476b8fa21daa006c83d001920b641e882c8ed320f43b4481b907a206a432c86710c92036433880c8f6b219c3da47ad90ce1eb23cfc8670f3d1f0e43c87c2904721e441147f990f21fe2436c88b111120c644588308f9b222c3e6484d912621323aec8930eb920be449882e903f224c40f4809912620223e5c8930f951f1644987c490bb2174436483990ba20e2415c85d10551f3e42e87ce900321c4400476590e21d92414c88310511536440854c8ea722043a948139102204a387c8990e1d224644e870e910b2254387485191361c3a427c8970e1d2136448870e8d6b221435a454d909a15323c7c8510a991e36427854c83371e3c0cd478b8f1a066a3aec78b033500363ae800c8ea71d4c006475f8ae21d7a987c045238d0c3e1ac830e86230d6418844d18a461342266c5230999125e29284968933149424c44158a4e10521fbc37f07ed0fee1bf83fa87eb0dfc1fa44578702115a29cc5210a7114de2908536a31f121c8c743a387060e8a97bc52b25ed4bb60e192eca5b30d8496c43a187060e828f0c52b23c10dde1af8376a54f14a4953529b83ae4a6a938c52d24e14ab60ec92aca51b0d8494652a387124a8a986c30125114bce0e09254a4331d0c90c52698b8649a291fc387247d49163309244a41715d490543af86fa0eba1cfc383073d47661b091d8a36314548d8426986c609a2212c52f084908a60ec8228845b0764116422b83b208aa273c52b09cd0e6e1c1839a88170e1c2054405870e1012201c38708051a2e0ed868a88c30e24230432386c20c8a18ec36106390c6e1b0831a83fb075c0fe41f983ae07e2117c1d9045d30460ec8c108547076c15142a783b60a9a234c38908d1118e1c4846283ef075c0fb43cb870a0f2a255c52d095512a629684a8894f14b425342ab83b60aaa152c1db05490aa60ed82a88463076411843cd870a0f321e4c38507910f161c283c4878f0e141e34407870e101a204c3870811119e1c48466894714b425144a58a5a12922a1c5290a8513be29584ee89d714ac27544e98a5613a2276c52b09d946961c391a4a5570e14979529987124a62940c1d9250115ae2b592aaa1e7076c87945e583ae1792985c045237d4c2602e9230a60f46b40fe859507dd07ee2cf81fa9fa33f447eb9069090e417a423c84707294c162ad86828f3b21e43ce52b9824e4ae409e4825909220923e3c8790f8d4c0e10d831aa60305540bd52ff872a1fa443752fd82f6055c28c52fb83a2050a97cc5e70bd615b297bc15f23c14bd602c806507dd099e3968267036d4bce032859f07994bc60ed86bd0d6e0aaa05dc0bb016e00aa1cac37b07294bbe2ae801f24614bb629087430a7146760ae919c9fa73f4c2378489090a400a975c32925d53f4e7e9847d08f240127e9d011092244e2232c38908c93f467e8905909223f4a7e8c489090a3f42975c501255d4ba609392baa5cf06ec194814b02e54b9623e913aa5c7057c05781b6a5c31cec29292db089220bc4188893111620fc410925f0312125a96fc57d0b591e263ef8788a5bb05cc1238170a55f070c95752db829e1acc22484cca5b31af418e52d7897612c464b453d8a4214f21d0c04307414b568a2901d091a45ea969c1bd0a02148439d925f25a31a84967c84310ef21e443b52cd8a4206f42808538a5973ccc77381691df14b262ca85a8a58f40348a4847122814b16811914d08f6)) (q (ReplayFast.packedGroup 6 0x48c26f0c3611cea510470c4dcb86c239ac7688ecb1c3e00fca278657054a0aac1678ea5055a03646e58e4f08f6090c6f042939bd60d841b18e6b1d063b2c1bd94251ad20f4c6d188670fc21fac3cc920b052607dc0fc80190ab2162c118854d0b76383aa39c08301350a4e1b08293051e3002a38c7970fd2219aa37c2b11c7951b61b0836328d7175404882309bdb2dfc1b18ded0a9e07e2a34c559080d519e2648ac69bfb003c8e34ded9bda2dfa6fac81b0f2d37b61b191c7001e07da6f5c3631bd3167c03292309bcb38cc759869f1da1375e1b1928a9b63156400c92309afb4ecc0b94b7f9bae35f46d88b7f055a37d4a198de50af600fc0f387970fd2519c6f4803f0af635f46d881b10e4e37b425483d1072a11b42428deb274637f2a33cdf507c2164c6be8db1286637946f69467090a4cb46fe54679bea35f46d88dd716fe0ab4a198de528cb00fc2bd946383ce1e5c3f48396a8c3190c21d545f8f2e51763b4809ea8b7044c28d5449a75e079a6ecc05b079535f66ec8b7f055a00eca2487970efa35f407f5459810a027a62fc3290686317aa24cdd700762dfc15681e70ade15ec6f294491be9515e31c85f69bc347940f34dd79bae3782a2ac3e70735512607c81b10346512409e54538caa1a026becd7d02d237826ecc0df01ba37aca278dd8a8a316041cd544f86c2513607b86610555512e2e485f0a8930f9c1d054478c720a02a22d4390135375e1198243046a375a6fdc24b288522463dc88909baf37ec6eb944386c20d8c9b954418cae0a92a1fc329178550f6041809ea8770c1c2dd9278a8731d943c954298dda1a1253aca7714ea0cac54054278b260f2a6efc64f01ca11525bfc3611bbe376415290f327be509c32b8deb1b622dfc6fe8233241d19e60f3867910ba1e526efc35f28720abc1818dde96ff0d8ca148b7f06c22ea457e820d1bae08ac2e58dfb048a35f2a1cd429175d50c63be810487d70faca1854378b0e50d602191c6a867160498754318b020e82a17c643050950b632a92a2a85706c40d1813ca85350a41af8be706060bdc6ef5429a84e37641588de0a84f0d8415293df0cae36c41638dfca84b0d8ca11c05903ed50863028626a83f0d64358884ca83b50745e2832b17755076198833d18614d760df935ca8371f74448541988be12aa32dc65f0cb5505e348828b05e20b9236fc6b10dbd50560e881270a861c4c25454138d1e12dc3504413815a104aa08c1270279503e0b086c709d54b8639a92e0815f02bc058802a80ef054c0a8807700e600aaa06d33306e1502e39a84f5075150260e58542a80f07049d85405838214f2a01c69702420ba29bac34b041a4dd29acc33726b15006421884510ee219435487090c41491e9238d089ecf05b40b78f66a7ff1a3c35253fd82a205ea9fdc0f501e206da9fcc3e9278d4fde1f685aea7eb0d840aa81b6a7e7055419041ff83fe0a9a9ecc12127b14cc615693df23251eb62e5822c8f57070c99844cf8d66133a124c20d064e09243d587ad247a1f6412a86ff06dd4fc60aa928ca7df195c34353ed8a2e072c94153a1829a13ec93145b1909a4e822d7c5af0a9e16c29f5c73309fe4e42914c1b90eea1e1c9145379a6f246d406653e982aa4eb29f3c5830d054f9638e84eaa7c706f49bc53e18d5e1b7a406c80d10894f7e07582a2a7bb049c25452e18a724b8436e53db87120e1c27453d98d2e0b9a9ebc7330372176c94ac09725294dae9b5880aa7ab4c6406753d38f1205d29acc14b0d624d640ba53d1824e499a266c14d09994f3e1d283d8a493026c362c76b0fd503ee07d924884471b14111832080af010402b802aa79b44947fc8491220d4f2e9708538a7933cc41019050a78f010c1ce53c58b360f2a9e1c1570a2606029e0c161063d4efe2a885610d0d4ef62bf8686a777219431253b9838a06029dbd33324314ed61b7817527671e1c3ed53b1815603329d7d36907294eb610d9284a757181491293a98f5e189a9d3c15102a600aa9d2c15703014e8e32a928e8eef01bc312877701a14e8642f8626a73f01bc989539d82aa4a129cdc5870d0d4e66389871b0de94e5e04f93958bc64e4e3b5885aa7234ddc979538f8d321cb2209c60b0825196e32d872ca71b182c12a538b83924a0a9c4c7db243614f29c3c039013d4e162e98230a7071b1419053818d76144437a537f8152181494a534b86864d2a9bec7f907b1085e19b8216a6f702a406653798a061cd41d45377908a2194913537582961ac418853738b9608aa8e6c52d23994dc639b836f0dbe4dbe43687d4a6db0444085802aa6d7208c24c52c783864b1a992d3250c4d4da63cc87eaa6cf46d429e5365a47a1db29b1c21f0bad4d860568414a6bf1b1c2775249829205ca91dc1bd012e4bcc91d884503261dcc06646098a3e13b210bc6b102960d642818735037a148441f88410f9648e44368311061e05cc0ba86df0dba492404185bb0c9603742ef885323a61eec2a6821705361a54304884ca65f180c997535d86de4ccc066535b90d6189a417c82f0f014d6636f87898f12223a9abcf81048a424a983c175260e03329aac06f24c1133e0a784cea6a706840d7813ca6a30164918534f8b0a0e6a9a6d33306dd4d2e39b836ea693055c276534780de033a9a2c59f07954d0e35784cea68315d499fc2452416) (q (ReplayFast.packedGroup 6 0xfcc763844b1cde538c75484c908e633ba22bc05b07be0f1a225c3f30b06102c74c8ec70a5a06940d6852b238e4c2c0098dcf02fa118c0b594671d510fce37694fc809f102c74c80851d9e3b547098ec7297e539475483f3089a39bc23c844b007215dc1cb82ad0fc2013c75b444ba9ca3aa42268e6f08f215e401b844b072d11362c2930e889700dc2bc87eb0f3253a40f343f3a9ca3aa4a7c844b089a14a42958d291d6e12d4695404f8a5e14b4a7c84951d0e4aac6fc88130c92102c74c837f08ae1d4c024804f249a35b42c581370a9a38dc1f9869f057e2fb2a5fc529034a06b429594e09c273b542058e99010a5374a7494bf1b9e05ac04f87670ef6384aa6ec0351b9e52fe2058ed529ca3aa423a8e990e3e52fa709c03502d6123c08482c51ca1226611f88988817369c2058e130106537476785bb0a5214ac2ba8245006e0934a7f95010a364e5e3658ecf02ca4e5aa80cecf048a53f4a7fce511d9e1c7c38b81a5035a3b1c37a81810dae05bc531440b8a5614bc04885d5081553f6294852b0a3153ee1ee91c8a71b02b49c64829837a53b41d447e3898620a43f154f98a5214b467d852d19da3adc29684bb19fd53de0d981a5027953d6a718ea8a9e71d0430181bf29e34cac1b854ef8e7e4bcca76d31b0c5153ae1238e50a9d30904728532ba6561f62a73d36f0db95396296852b29bd538e32a9298a9c305ec28d54df81da118aa6ec52b0a5e536e2e48402a9b3016c1e354d796be2d6427a8b56a9ab1d1c28b9408a9a701ec14354d18d8e058419054cf8a8a0e526cac5731b294d160329344a99b148427f866b235e4b3c35254cba7f64682a64c305045d531e2ca81fca98b091441e4f0d846e3c328f3c5930791206e12091e68f83206c3e054bf888e13c4a5f54c3858609040f351eb858a05a48f554c18d76139aa5fc4e7099233baa5ec5cb0be952e62ad81fca95b18fc2fa51e7858205a48f381e6a953172420343998baa1022082c043008a161c2c283990b020414a54847d23123f24a5694b8a977021404d54b9a4161e5c3be80df005a44bc0b480fea95352a480e54b78a32055c28f54b58a32147ca59c15709dd52c60e2817aa95f1cf494f543182ca14728fcc0850b720fe26fac0df286121be16291f902d221bc3be91ea913b16ec11f927888ab1af437841058aa6153c0168013001e37d422a810523123f2444e94ad858244ba44ec0df005a482c3cb877d020e05a4897410581be15bc016864922fe3eec12282c7020a20f422b87970f2a131c3be885d23d619ec44e81650d9614748bd4df5a04a409c7b486491bea482c3ca885d11363ff26fac2ad05720a9c7f244559bea0f2c24994af295a11548c454af88aa3f22a56c0df08aa52b48f2d1e5241552b615682b7054e430a22ac0df0c921154082c81d0efe0b1c0824df59bea3ec48b09163048a483a6fac0df092a52b41ea8f5b1eba3b9c324824508aa37d441e54ad892a111c65e94ab824e1292a54c47108de409aa53c71b0e26529633f86f0a947023c0488320a94315442a784170792527e00c8406a93300fc0f351c5810a16e48e283f89dc700dc0188ee2a76b08840ae831a9da30394158829d276a079a6c4c03b060e037410c87a723a61efc3c8829d0a92079a6c1c2cf27dd35fe6c18d7f056236226bfcd890af600fc6bf81e70f2e1fa4a4c8ed105a236641c984bd17cd527632a949b89a64a8aa4cc03f0af635fca315497807e15ec1cb53b58f761e420f6c1ed03de4ae26d4c1bb276935e66c48d851b1a360c6bc803f0af60ac46bf81e70f2e1fa41cb84871b3107c6149836106c607cc0f8878f0ea616cc03f82309aff08cc11a82431afe510c6d4549586562c025d4c7dd10fd2e065c081eb17512a0e0f58a82a9271cf41b8549196222bce0f58af2a91f0d0c5974c058aa215843404bff86c20d7c5ff8c0506862a0aa45c36106be2ea45d5832914e530065448c090652300261ac337186948563a987789bd716ec2ef4dad8ab6154c2d64d95872e47fc2ef4d859b2a36126d1c0d91bd5365610082929b0b363490a8d79007e513c6d18d951b0a523ca468dad058e522c41e548d86c25232a47c36306be08cc14086391b52090c6c4548d8cae0b34152548b88fa037c8f251f988fa19248fc548984f616aa90ac36127be0b2c768c29304023612756cead090a11e474f4ead9d5a11b475f4e839d3e037c0824e1f86c60d7c14248998b762262707d2150bbd375e2dd85b91c1e51b474a4b7f8caa4682149cb7f1bae0a4a6f6c561046137ae06f8361289e0aac32b8eac8feb020c0428e0528da39623c6c7f50f1936c61158db104510a4e6f68293075b15ec73542939bda2dfc1498ed1284a37ac7418e6b1ad20f4c028803f06c60d7c0fb81f91b9600642ac858b1c3e0eb431f8280875b0d841b182311c1e08cc0f38e4f0f220c1c8e9875524d20eb474a840d080d521e2ac85f0a90b0b6ca4082d4a907160c34085610be152061b0947f81d60aaaa3ed4210f5e2222a3dc2f3185151e62c186ed0d0151de0b2851ea8eb15843414ed1855a3b441588e4e9da33b4470f547186be0c0a149c29328e20ab476882b91c3d51c67358deb1d063b2ca128d6907a6368ca38920a9b970d841b1947503ed0a4e1498dcaa8eb006c155855b03f13b461b08363054a0a8c2ad8ea58036) (ReplayFast.packedGroup 6 0x5602ad0c5cd080d550e00780110181126634783a72a861262acfc5cf0459125e39d81bd092d567604681b6ab374c6caa34cdb8e2a1c8c9ee8cdb0a85566663b84af1925553e64d8c6f097a323266dc5972a9d33369ee8ccd1a7e12cc66d4ccd897e12d466655978cda19ac53e559589ea2f82ac9d2150d4d56462e7822aab1f176c5f4558d8cfa198aac5c1eb2805562600e83c8aadb07ac780554faa9e55b222dc45b0cc5561ea68851aab0b156c2b0861ca7830a849e0541fa83e1f4aac1c15d04591e262828788ab03158c30e526382960cbc931557f8e3a1c54378488590622212abec58f0b5155ee2c785a68c2f17142fa46138c2e184a24bc53d092e210aabcc2a1063d405e398866b0d49402e80b846d2015295e1a48a56aaef1bf4abacb45169a12c45a1449790ee125c33293feaae7129c251812b079155c61c4838509452436485890d0ad94c9e4079326a7b30bd404e44978d2e048438e872310461f1c24b536ba6d62ddc2598b74a6d712fc25b8b728dfb1bf425b84af16dd1bf65b484bd16e91aae055936a892f125c9ec84470512198a353c6ab0dfa1a9aab7c68f0d5155b6a9083c50792504400d94fb02ee0462ab5c15708cd55a633586dcaacf06f44ee556589fe2d7aaa8c4a92aa2128aab1c0890459558666e8cc70ce62f62aafcd130ce62fa2aaec4ef034e12aa9b5c12126d51e2636e878902e54f2e33a8be68dbf4f2c36f536b874e1a5c9b5555b8a2a4d22aacc73b0a79555e010801b018155560908496aaa70ae478a536ba6d61052310c7390c4155460948466aa9f003c1e4554d89da139c0ad91a0aa9721b443a55498e7e14f2aa3c73f0a6d55163e382e8aa87065c20a5159a2b23d42aa0c0f3036d43ee36b86d321f50ec62c683b0aa7f05840ac8466aa5712f433586aaa2c33d6c8a783d322c14f86a958790a3c7478ca0153d38f8a0ba28add3fb08cd44d60a693d327c13d1689a8f531e8a0f4479f5135a2b644d41ea9146a2b70f4c1eb915aa94b1c7438a94a4aa7b0b1c2489464aa7733cc2ed8cf6aa731cec0d9553780c207f2a9acba90d5134de3368d36a8fb1a44a3e537d8ed652ea405d37d1015549639c9524aa6747148b35531838606caa97c3a7093154b607582a6aa57474c4245529960e2dc43368b6e836712fc050c1b30a79027634886a880070284001809ca3cf0f9402d91e6aa4f018c92155258d22188631086a9242b21dc4314b2fa42a0cf41928b2ea42b2c7c1988b3c820f48540834b7d8cea19cc5be5523838e05eaa90c05b0791547e00c822caa23154c2a781fd00360aaa768c64f1da1479601b91e49b130acc6c454cd8d3254426bfcd851afd3a1e0418e86903700dc40d547d8e625332437c57110dd5096302947c83ff01840ff5217896a485a909d425242548361b1920caa2b1214a8a54ff8b1e53fa9b3c4f726cd54761689470a3d700d48f5551b80720e5a8eec57323b950ee11e943aa6f706fc9bd532189f64c828d7c521235d48961ae9224aa2f15eca8b51cf847e473a771c03f1dc5506634c9418a69706ec9a553c383964f0aa8cc1d1246949be1bd926ea61b1d2498651b18a5646c2a8bc03f0725518e2bd848d28c5473e04191ceaa2b15dc1eb8394aa27134c20455118ad2159c2fd802b077612a2a87c0e7023154362c785910e59542e32b82cd0d0d533625d94ccaa131a44173550784365342406c3a9101a1052a82c15709d5540e2ae85550b4d540603183c6a9ff17142be856ca9fb165c1e454fb8e561c8c296812b095253e602f81b6a9eb0b041588fe2a9d753ac86182c71fc953ae15c82b7204d38ce14982011c6535fe6bf8d8ca9d34a5c8c881fca9c7196c15454e18a5e02d40db54dd8baa024428a84088c27184c2b648978e86225aa64c5db0e66189aa5fc0ab0c061052a4cc1d50e9e150aa39c08f09b61022a31c03f28c5519e0e4922ca72f180ca775367829a06f40ba429b8c960a6a94cc4951bbd493616682a6a48b14a42978dcea3ff0adc1608e16a36f0b0415e8e26800300041ca4ed584b20c82767c7bb0a9a0a742d994c89d8f0a9c75bc01b03f93aa675482af0576385a754ce270562385274cc1c1236d3a1e11d816f013d22661bd848b113247fc9374d378ce634da737c7eb0ed651ca728c0e5053938de1cb86c5013d38863f691f89c271a444264df98b9608ba38bc2c30e2d373e06a843c9b4f070c3a18371243a4bb26b6c6c50725113e3a9844f0a9934b605581c11a574d9c0674bed81d60aa238bc2b91c2d162e294852b09f6140468144c98b9617ca22bd31b0c4d112e32b80eb059e0aa2205c57b29310fce43b884e83674b3c35441018ffa21e2027c1b31cde0fcc76381011d5211cc2058e99009e15cc2dc803f10f21f948fe8e510dae090c2f1410187e63b1c02781b31cde14b42958389248a3884a728dcf007a123406e88790fd61dfc080816d1ca10fce6d3852b0a52146c28c804f036639bc2b9840b1d3216e42ec8085007253ac9cb41b3809e176438f87170a5214ac1f981b30de214620d9c1b31d520fcc76a804f0bb2102c74c871f0e2e14ac76386ef08ea13243688d2c836753940d9852d034a14ac23192990026154c8e483e902790fcea7a8eb70b0e53e40d981a5092a3a1c1f9813d008a53ea1f9c52d0a5e115a027cda71d9e102c74c852b009e)))) (q (q (ReplayFast.packedGroup 6 0x58ae1948c4eac4f3d5c101906aac1309b42cc55f18c3616662cc81f8a09f413c1018f2eabd32a3c1948c02a63b1cfc98e862698c3566c6304c9d993a2aaa64fcc9f2c05566eaf895f6ab23044ca93d26d2a4541ee2dc85bb20f5460eb118edca1272cc444b8b48a0ff09047c3458f96660bcc58b41d38b1e074c8c19047294a55f2781d07f040e0804781507f9e4e080c82446619f2e08dc83f458f83a619840e9871d0e2a163c84982ad2a4e4c34140824f2b21549e9869093055a460c140824f2a4d424e0e9871d0e2a163c849466184ba19822c7c58f24561bc2330c71d0e2a1982ac8cee710e23c2aa93d179040621c47bb46618b9e56443309582a127074c8c18a5e9dbb091476e506fa12608dc7de4a5fa0de080c7ad41d38e2a171452f959b03a657a493b8617085e1bb42a785550aae187416d825d2c1221529abc41d0875297e3918a5f2b4e171438a959b03a649dc30b9627085e14442a785530c3a4d5c12e95512a4e456437e95ab1f0b090411a8f84aa4f566c30b8a5f085e153c2e2861d04ba09c48c194d52b4e1c74b0d95272c0d566e52f843b0c364c3414049bd8e3a1c544de55878b2e107430e5541859a0b44936928caa4f4b6419082cb24d94abead59120a52357c499a4b2987a6458a52fc71d0e2a10d421586170aa619fc65380b301ae09743798a5f2b0e0b5252fc71d0e2a185c33f86f30856329c12e918301ae15f413880b30b0a15bc21a85d90e561ca4a9382cb25b204bc0db811309e217f428d84d714be586cb1596252c5e3d3479e4a5fac364a4452f87391652189cacd92aeaa4f1c7430b867f0856329c06b85850afa0fbc05985550aa6011c16c95412a4e04f2af8c86b2be158c62448ef0ac5f2cd452e8329164958b612082351ed942067ce8237210158ae8bc96231dc6080c81f90612bd70c1c76852f7a5ee52a2ac3d5eb273a561aa65c72b0e52532ab14c2031eed412e10382032095589e2c28616ac4b3b9c11b8f0aac4745e410182371eed460e2cc9182a75f102c2bd803f275d58869078f4aa583037c23d92c0a6d3102c9b49516abbb0fbc21595dca08f411c79282011e01411e1038203208d587e2ba857b229d58762cc923094bf297c642561b9e6658661019052ac2f0b4409e4ccb8962332ab0acf2104064112b09c2ff18d531d663a889719ad57e601381db25b2058aa7dc2d9064257aa9abc3c529fa57e4b0884d729f5460e13081f8a2f3080c8194edd84723b7284cc23721313c367868ee8936308e49ab49aba366050a4d3c9b1135612d44d34f4d88da12147a65153a2f2451c8a9846f227d45e68c1846d090a45e28c1d18308f245c2b08d4fd2bf2006c2334661859a1bc207bc66101ed583e01d8ef0a72b16ec11f8083272a026a957d2af1555581eb038aa516620ccc618560d8e3a1c5437a558188565602995c74126564cda957cc3906662ce2594d2af16520cfc194889705ea2c42b05c4f719dd582608a95e4ac0f581c19f83291641581e52c8327152d4b5e65092d7191d581625d8ac2ac0733cc2808acaac0309147d04fa39f4608dc84355ff86520cfc59152af95922a649578a5aabfb0ccc61955fb8e561ca4595d3fb08c5297e5958a5f064e2a7a957c327255d57e639185972ae6553a809d01308f2401aac6c71d0e465632afbc74106e13186571832918c157d634882e4a6374c6c31255f3a7124862992c3d31f61327e39f9324938f327ca928c0c937b1bcc16881828a7b070c3a1853d243a1eaa4dbc56908c2271c4db89ab11c226f425884fb089245b2af8c7410c452cae19f832916552ca619f832916512a3654584f31519560e96c9583251957be1c2838307dd2a76af7832b06862a72af7cc6506522b9aaf6c21b27e557aeaa082aaaba30aac16c4c698c3231a433e95d098d31c7438a86f1294a19f493d4aa198d20cac1a18aa098d32bb41948c68ab8b1c8cae24a3193b628c2af4c7150a861444af155e787a63ea2af2c1a7035e024c8d955e38b9a106420155e18e561ca42e782312b7a02240db55dfaa1206460c8830ea5c319ac25d84ff25c127761988c3293b7276c4ee8337143957762cb861cabb719f416c53c18e3a1c5433e86f32782146aaecc32f06622ac29a4c5132691328e39e8ca2974f02ac0548ba68f6b1ed43e449db86560d0c4ed55d7ab0a329c34353ff97524ffaaeac5c50be142767f482b72139574e0e1853caba31714ae7c5ef0ad9028639d868f096a028207bc0f708cd573628886eeab97044c16d43b180a60ec2ae4c1c12a7154c639e9530ab8f0f0403355c5883a4f72ae1c3b700cd39463258e50ab83043c0bd555d8e3a1c8caae4ca38e62328aadfc32f18611b7e28186deaa831cac39480ef2a8156f60469598ab77157c2b2861cab731cf41b655b7955630e419b8ca2ab6b0cac54c55b386562a5aad8c6870ddd56be32b82a6ab5b1cec39e8c9e816302c403355aba2160f5c79955a5869232a2accc5cf0461327664784fb1939553e2cb83c4a4ef074c2a14ca78a9e569261dcca7155a0cdc61d497d8cfa4af24bdc32506760cf4551497992fa25ec93b84b512f125f64be89c8a4ef12fc4bd49bbaa9e566425b84b118d926e693b859707dd25f64dd84b312f925ee4dc84b712f556a625f84b518dd569e2be957aab4b154430e55a386760cf457655818aba) (ReplayFast.packedGroup 6 0x4c0c228564b8eaa0eaab24c5250a4211c426196411026209a1fac5270a4616e41fa56479056130a1fbc08507ed591601e847b07224c0cb20564382d61422b20c5230a4a037c229563f81da00aab1ec4d708ce118c34c93dcac7711cca32407380e62152b1cc5b907f558de33596358d0a460212bc0ad04ad0e660488398a49f01949275191a32248c2927c59f07913d1e7a38ee71e1615e401b8849249e079aab0c69b0951275e2ac85510b5926d632d82a4936755849e58bd10cda331233cc5790cf1249e49389b513ae19cc49b4927a79626cc3368926a79719ac9e556338cba1964396562f8d321cb432e84aa986f33dc5ee866d19e90c4661b8310ac3b194c328872ca7ff06fc39e93ff06e1584e0dc834b012e05d2b08c6af09f21b6294ac1b925294d1e0df9346a62f06fc193836e9c6302b498b4e2f9c6238bc0db56098c1607ac44455f38e86070caf955cf8bd2573aa06c1bf2819580e2ed90fcabff439c87a847921b157c62788896abdf52ec3b191f8a81b5034067428d851a0b9aaf4c73f2809577620084248f5f1ce405492270f5e4892addc3e3266956de39c94051086211443b88650d4256c63848628ab5b008c20455a9893a018c1e555a78c0a02a49cf55738a9e154cab9955108ce006c1e45593878a553cac4c59b0e595606a8685a6aa9b15442b0954ca9975074a65417da4da05f2abdc5852391556e088810b06c602ec0db815326d9553635c95b0aa8f075c1345541a50209a2a9ad5932949549602f83c6aa2b1814a5254fd837e0dbaa7dc1130305532e63c8325188d529639c862884af182c209810904ad2246293835d0c16224412b54958caa1182a24c55f2b114d369a680d091f7180c08148f991f223ec0155419a9320a1a9e0d50102794eae32b82aaa713153c2ac85f2a6c34974143535b835205fa9abcaff292a2c3a99ac05b00f94b5ea9a8370a53b06e41a580972269485e022839ca15f174420145a58602519a0c8c7d70fa61f1c3e5819105cd168e2d185a5246542660e783768f9b1cf40e19219097e4e223d8c7b1247a1f343e98311030e4cd2084c80f0f6d040e3a0935b06d50016084800502050f962c983e50b5541be2be85590b513e8e12594bc90531cfc4144e6f81be03748574d3fa96e548c28f4c2d870a30b2575c32b15d52a7654e95b69a6b12449d74077839a044c03b817a9a474854350486f806a21ba0ffc0ef03fd333e2799216999b088494e4ca38e76328a665c7392b5925f635b897c994b18b4ad34c9f8c164d8264ec0332a29326635d955a889f04a4a0c43818702113a571c35d275526e6af789b895772aec5718cd9095a333a64bcc99192e321a64cc2f305fe308a64bc2f71811305eb098c1705e631da63ac41d29f93186100906498a3080482c4c2d8b2e15b229cc73b0a71303e737839295d329c47d14ae3957612ec6654abb9982331425a8cbc956b08243ce87d6955b32146288329159529c61218a70951f17342014a8d966657fc52d4a87a1323f1a538c24504723dfa537c08d062603cc0b14a69826206da4e3d1e91fa6121c2369018937b3e844dbc237210926c602183a292f30164b0e418d81aa0632395cfab02d24022310c03f2891063631a818c892f26c483741d3a306297a0c6c1d3031a09b42178ca7092e582421a957b208d125e0e9818d04da10bcac28ca704ee1c7438a85fd0e460bac21a957b0736582493b95910a2258449ee86210bb21bc416884972b0a5844653839b156645643958ad9095e2b72310c62112f245644dd8729134e34fc2578d34934f12f425b8d2292f332d439489bb180e549463b46218c4245644dd872b152229c457483570e82566c0c593aa8e5712f425b8ad28c432a1c55a8abd15762adc34884b10c411ca60dd959a892f586c965962902d2080c7ea418d83a609b40c694a52afa125c2cc90468a6b0bcc17f8c2c892f074c0c6871d0e2a1bc437a867d039a09b4168824d2b225504936941101a651aca6584ef0a35115e0b0851a831b074c136872b0e3a1ca438a85c5031a115c21595810c3a5614add94ff252e411a22bc18d2b4e10ecaf89046831b074c2f785d904da09dc39182eb2afa582429a824b2c364d5c21d93dd08320634278959108ae125c4bc8c73192e12dc65049798bfa146ca688c61037625be56a8ab9097a2b9224bc5fd0e46225c666931d2b5206f4557445783a609dc13685d90bde55f4b04853526ae10ec39193dd08320634278961b05d617f422b9159239229a400a93c1092e25bc5478c6103762b8a22bcc7508ae2a3c639418d8e3a1c542fe86f3137a589c33e82d1073655340c689790c26269c4db84bb25650636b13915925aa0634660496f938e328224bc5fd1b4e115c4b78ca5181e326455684970c2514d60e996090bde55f417585c50bb209b413b871d0e2a17f4215861d2b0a4ba4aee8a690de626f4b1385352c36550454692d71a120d5c63095e90e82062c0dd93ab14dd2a3629996032b3631fc25a84ad192529a60e6871d0dda1134936813d035e092ca7d453583a617bcabe85c5039a09b4215861d25d2561417585d904ee1c7438a85fd0de626f48bd82d101a649b4a6584eb031a34245478c9c831b327c0c5818d0a6a070c0de8c85151a4eac5344a8fab361d0431381bb10c62b94547887727b1115e39f84572a8d)) (q (ReplayFast.packedGroup 6 0x11e474f944f1c360a6c32586650ae617641bd82930e420d8438c83630da6090c3af86f10f221e4c3dd91fd23ba3a3ca368e090b760c1c14c854d03e62e3214dc2b51c8507d62b9837b06c20d8caef8e0928d63a3c6cc803924de02143f087eb0efe56c46e181f5058a390a0fac5b9052607d470d944f1d0507d63dd864b01ba15343a981f5053556c63cc836124160ab415c95b0ac7f158423355df86c208e4a3282ad058e0ae46e195b1a7be386aacec47909163a7c2698eaea71f14b49c755798cb60aaaaafc5530be1551e12f9230aa3f12841e654c38af2530a068c0412c7d032e065818b01a1547639c87d70fb221dc43295b10d514f5605593d5297d0c3e381830ea53b176c94e4205840a1aa2a37c6c12af151769c492a0a60b153c982544783f207dc2ac951ea6374c6c9795439834e05ea94fc3312bbd492631f85f6a3cb055c28a8180a2b702fcb19915aa2bb08a4044959ca27f00441144fb785fe486273ac1eb015218144449365019d0a663258307053139c63028e618e7e53b4af44e5d89aa118261bcc372796557a72cc96512c200aa71ec44921d538a639b873d1a25329e65395d49c33172420445f98aca155c2fc4e05846a3e1a6f0c1d9049936e6b3982d49b1b03dca1682d49aab11b42428fb6813300dc0f3943901312ffe2be85f1170315642a885a8962345748984af58aba15542d44af38abe155c2d44af18aca155c2f847f58ac615542f847b18ab215442d343ad83b2551a164c2fb067a19b416442dda74e05ea109ce3d15e20ab43d8823305260d841b182131c0a51ac1258e591ce236342dc857524161fd401b933f0f2e1b2c36987691cea4f4c04f8db902ca0cdc16882cf17fe0b7471442138526084c1838e19075a39d4a4691e4875b1ec410983071c32361401b8361289a397457882ad046620d43cb877d23d636e416580eb1c524924730421395e20d841098e19289a361472e803715e60b2ca4683ad1b7239d43cb877d23d52bce8f282928d9f0d4404c834d0d9e06fc94f421384260eb401b8d8c875b2bc415687b104660a4c1b1835f03ce080c2ba83ad1aaa39c431c85af00f60a12109caf1055a1ec411982930f22474c3dd82011c522bcc2a5829d0532002c0f5821295e71eec8e98af1055a1ec41199279043235e400582d1227e0a72578c29306c20d8c5788af31c7a0ac45c04af395e2363401b946f15e21ec4119836106c638f41838e0528d6092c72c8e711b1a16e42ba920b0fea4cfc3cb833728b92bc63d8823306c238646f0944d27be39749078db88f632bccb2a87b115ea36e45788e191bc20b1c5884af185260adc5788e6b83d62bf257ad6550f622bcc149836127be386457881eb15fa0ae41578e752a3a38a2578c36315de0a2c57847b19b1a0ab41b1835f006e1ec490581e71ce2511c1d647b18fea0d7c57a8b1306c62bc41568af306c21e443c987ed23fa39ac7029281288608ac72c8e710b6615d48fc933f2c72177c9c6832b0d5e1ec2735ce6b1c322bcc1838e3c95eb39ac70c82ad1c7a2bcc14b829506c20d8c1af83071c0a4a04a21822b1cb239c46c685b306fe15d49058037267e1e443cc832b03e22bd2735c2931cd636e416591e5840238a2735c2ad16230d84a268e5d01be36141b1835f05023984735863908e247947384af396220a4c1b083632caa2bca588c3611622595671e8243046a39c4a218e0495070a4c1b08a82a3cf105c8f353d3806a05a404f5393866e30ca924c361289a0a8c16794811cba39d4323846f2ca945c61b082cb054544fe3258e7485bb0b7470c501f8082543c0bb91eca017402c80f914708f645c2805d00b090e11c489f41b3897e1cec17b81eb013a06cc439818927a54916ae786f09d9316ec2f14e81958633dc2818cf09cd34e4ca1e4da181061d4a6b3cda11ace013c1f68da1248a359a725d24910cd37ce32184409b435a5476485791b42013c1018df30b2a5a5c7348e8110ce1fac3cc840b0586392ab4bc58107ce46f2b4ac04f040637ccb49c5952d17190c9154e81879e14b429783d3009e5a2c7404da19c9609046d056918afa18e42f9515da2ba11e48aa568f8b0a512ab46c273087d577e178828b0d221ac4398866d2bbe21cc35155df8f8a1f2caef521dabd24874afb53a182ae072c289817e906313e444544cd89f61332417c4fb274220bc44548219062208230cc3630c321cb2b45c5930789057e32a927082b7057c0ad56898116101ab43c1272d0b071409e56838eaa0df2b40c7450d0156e636e936f2b7159fe2c185f0acfb0bac92e567b8a4a2b12b3cc1610d8e0c7ab3bceab08f639cab3acba90d4559ce2ab85690d01552eaa586a0ace3161c1cd566f8afe1a02b36ceb5091237320adc15b0055597eb2e965eacd759ac242848108de399c2698e5eacd7398c23c848b1d42134c7585669acd23ad29d9d3b306d956b6ad6856cacd312147365667835e12aa9afc16126bd1afe35f86c30ad9594e2bb9652accb164434c856cacc709646f4566189163ac2b2fcdc909123ac2b2ec481091e3712b2dc03907ee1ff41c956598c621cb21fec5270a46021c2e183fcacaf15642fa5203848e480ab2ac69f0cf10fde293852307ed593e29185212c9d594e23c83952606594629185250c921142b26c5230a4a11e4324964d10f1593e3688506ac9b) (q (ReplayFast.packedGroup 6 0x25944788273117642bc45988b5293222e245ac8b5117a1ce430184bb116e53b429b48b78a0213cc4508fe1116d23c64b288f124ad249e49389c90e7e273a493c7390e76271248fca5f2c4e1b5cb0d48f1a6664cdc139826b28ce060c57a81130ace15543408029124e0a9c8cc919311e2247c49b8335225d4cfe0aa82aaa66f07241bb533384e60dd457a8183215e0e0c1c29409026e0fbc2215257a4ae25923c2c1b90f0a48e43b9884127c64ec44d052ff8eea033a93ec3870712530292bd0af130623540558273132e180c13588ff27ae267c98681dd124947ae055860327ad26be8f585050a0626ba8f5c8dd09fe238a33ac0fd0cea1e2289ac5131fc1435e85784409cb300a400f8025002e3962857c61b070a0e1c05f8424a15b45b48a1847922f942561c2838929553f9e11a824321293f8e3a594089fc3055c9ed4fbfa80e4d949c646f9817e1be275fc1c527e93ae61a1817e92f705fc4bd943e9d6714145644eaf86564b8274fc4bf0972324a747c5830be93a0e37586e50e59390e20b94a89c5f10b4a90480b9016327a0d9c691036517162e285c70e59319e056860b101930ee81082b91fc52bae61d8a9f95d62a7c1a18c6695d70ca45754e1b8caa119a704c0890116175a6fdc1c52ab604fa6fac1a1027d37969e68de51fee12148004de5890e122488640b786c602dc04781b69b870d2461f44558e9211526d1d0d708de437a6ccd00d0902401a6c2cd551f6611e47df4d5f8ba60c7a33dd2ff0cf53526804848922a13196183903e976f320c25d8c7c9757320c25a8c7e88bf0e141dc8129094e117c2b64b8d88e237d2082c39d020a0e6a541c1bd09ee0ea253ad2112a2d299e17b8baa8db30704aac46238db2495c3114847908e001249ac2ad2415206e20b924e8f770c7ca35477bac66119a3b3d6470fe51b3e045841b080919e62ad85530b4d136626c90ae8cef190c2d7464b8c8610fa310d4a1082e4724007801128d20f222e0c417079116f632a835589a6119a1a8c2b905860b1c7f042e185c20adc16090ac85c340041588fe685bf12c435442c58a02225a14dc1bf067e025c9a64299a666032a128c329266d08ae0a5833702e9086627e913483eb1544a3a41f1ab56456206ec0dd1c85037e2c0945481bb068c0d580dd1b8605ec06f81691b31037e06f81f129160a4c1b181eb14c907c606e82c11b8505fe53a897b2bb22a5206ec0dd04264c2c06e82131d7e15e41b080df27be386c32582b10e421c641b1844d1d721bc46cc86d3178600dca61829b126a2edc5c482950f221e640f88e0881bf390c0bf8ebf01be386ca278e9f01ba084c6cc81f51d7211346e1803523d61dec3ca94c283eb05fc75f80df1c36513c74f80dd042621bc6e194810aa64c3a0bfc0df1c36037410983610cae0aac00991be81bf390c144822b046607d470480df02fe370c16c803b1b32020c10c85471b1105fe06e8213089a093206fc2511d5e068c72181f51c120c1c1b081ab06c6370c0bf816d01bd094606e8213261609440188d5f051204dc16a42519d5e068c38c85431c8607d47048307045608cc156829303621c841b081b50356080471782d11d7e1bcc32588350af21b543ca8c6510ba1f3c33d850106a107d60fa80371b3107d61b1836128d63a3c12881f51d710946125822a83eb08ac1198e4305120ab406e82130aea079c3cb876903ea0b64a198eb283eb15d46cc808527a607d46e1422b9c860ab406e821306c20d8c1288e09288608ac1148eb90b6636640088575267e1b4c8df8ebe84a3390c128829306c20d8c183949084a3090c11a8eb928863822071c0c30509037e5418a6681bb038c06f8e1b007e15ec06e8eb91c863664128862104330ac412081e70f221eec8e98083060e086476892690a963a7c747829d0caa134c06c846684a33abc06f8e1b0562038c01f857b0e4206ac12081e72c76518c3cb8e9f1b861da4a168e8709da51b470440e381be386c01f857b01ba3ae46a4829306aa3afc15c864b1b32390c12094c30f221e548e987bb10ba1f3c16286cb0cee18843258307053249e493e829d06a20d3c16f82e10b7a170412880e302ce52ba162c03f29861e5c3f4857b2a36037475c82c50c4337ec70442c58af600fca6187970fd207cc75787950f9e1da43c887bb23a6090406f8e1b0c960ae46a4829306aa020c183829924f249f4934829d05be0b842de85c104a23a3c07186cf2b3a50c215ac57d056718dc2f841f38916546a06fc36105663afc06f82ad058e4f7c6e140dfa89e3a7c1598ebf071636141b0836301be4f7c15282a31b86158401082311c1208dc90740dfa89e3a7c1598ebf0c9211e41c58d85007e15ec06e8eb901be5204165855b1c8609043108679079e4b7c6f240dfa89e3a7c1598ebf08f20e2c6c2857b1b86037c0f942b3a89e3a7c1c58d850af60d84332844b1b86368c23d81f39036390a06ec38b06c207cc75f80dd1c36513c6c2844b0cae3a7c6e182a5048a11ec156946481bb03747048d991c860a6ea1d82b123a61e4490540dd81ba00e46cc40dd9c860d8c1b0946b1d1e07cc75f857301ba36640fac085048e16e4158920b267e1e443cb87ed0ed20fec04f84c7066e50b47688e9e81bb390c1b1836128d63a3c6e180dd05663664123808502d2027c3b3877b01fd07ce721803f03ea) (ReplayFast.packedGroup 6 0x21b439d86af0dba0c464948243003d08ae11583cf1312159c2aa8681133624a44cf89830cd610b4a8191808457260c2138974830f1cec29b417592520e1c8b4414f8d7a4af2012c7450d7a0092014c71b0de5009631f86f0802f262424c8025002e266c4949135131e24fc34888311229005e0128499002e3964195899b0456237433585670aaa053c34089292249005e45a8499133608ac46e866b0ace15540a7868100520e0c00b83890232232419892b6804b0094115899b0932238c46e888502ea231472c866b135e1cc4358888f0ac6230c19a92e10dba061c188488f8456266c24c88e311ba22140ba88c51cb20834461856384f209dc47393eb114100964c9888f1fc212642b38555029e1a04182899b005200942b18989131e3144335888502ea08c484b82ab217e0c1c88b488f870e0e240a7851929661c444cd84991312264c4428e59127e4a7c2d28924910b1ac40e18eae9063274c41088308933053c4cf422b829e08ac358899e8457053c115899f0a0a2622115c14f1336267c4c48731066e19ac36e8887111e48f43e587dd269605d472c891926ea23fc13b82791162265c45e9225127d053e0a78389236223540a7927d09e208ac4cd89291312264c39d81bd259a210491c9263124a4c3457a414f86b2266c493898f0a461acc45d8499029e24b2428c68f110a222a0a7c14f0d66148c1ac899b070a0e244c488b109f606e445e88d90866265c42887fb0336222c08d84a5131523664c48929070a0e244ba9095131611241d39154893324a421c8435132e25d446c8851104a203c24c8914925b24b449348bb931e1acc291892706b2266c4c190af085a24644cb86050e7222ec8eb48518e72236445d8850924f263c4c989271aaa05d472c827911fe4bbc01283050ac608c448c820d127e07acb16902c9aab31444cd892925da212c3ee8fb698a313cc4c449d388925552493c92706b2266c45989891326265c46c898f1162148427986b313a64bca57ad2eb1cb1274e41f89cf9c2624fa459c9291165273617f87cc93930bdcae448298c0a20a24e2c74d28cd270618d831d033a1c4491649bf85de562a4d2c6bd0de5268e8c7900708e244ea4d0c2031e7125ee235900292cb368c242846d21d90a76327829c92bf07144acc17b034e04fa4a7c1c5260102d605a8424917b02ac05488bc926f4474236910c925b535446a4929933624542588988922b42544c5490f9aaa3e9c2378fac921b11c42439104920b09049d749039afa53f247cc1bb029a05ca476c6af0e6e1b72424c0971b511ef613a807c8d1306b4396458d9b0a3ea22b5c63f050d0a760728307053a1ef4934455d82aa0c6a22cc5250a461162029d13908ee401200fc053079e15ac06a856b003e005c03e454d8c7e17c21fdc2c3058240821c0ceb912f5014e02983810706441ca8b87e523fa0e2488c83fb224a11e44c443fb8ace1554344838922320e1c8898383220e1b2c8ee91230dda447c93e91968703014c492838105820b0c02985670aaa0fec343902087f700a400b811887030e042b58383071244e4a8b87eb0f32102c15d82c121ce04dc808438180a624942b3802905760b0c1c082a729e90e062b585670aaa0e1c09b9095131243d44c58689089232644c7405380a60ab49b4405380a60094014801f002e23e41c1856b07da4512029c383055a014c3c8838103ce00dc7d44381870615ac2aa855d0aea451c8a2863906f30fb42d540538706157402985750af2451c8a291490c7248aa029c383070e44dc476838922720e14898837900a64bbc82c8c510b1a43642a686490c9e452416690b080a71fb48e988ed049e2124844825920b23ea4029858d006e02141c083fa91db16e42e1914704964222459c0d50ad722cc2aa855d0ad623b48de88f184064192476cf51116615542ae85ac91b3181430188bd923242bc4c148bb8d1a1a3cab8898a917348441ca48b3870a0e0c1f7864315e91fd6810847b22e50d4638d86f08457144493e417582ea09c44b2417592ca22cc0ba822b04e6235449285670aaa435c28b868904d607743fa83830712245448789051172454a170c35105c108ae139822a9173176c47f422ba61a22c4278822b0392159c014830102260b4c45bd33f02f508ae85788d911da239c180822a8f0b1ce43b7c0ab0c064c4a115c603045609ac461422ba99221a490d92f324ba238a10cc273088105d64b288b302ea09ac47f82731162025c0dc84f1215e0e1c1c482191346274c05580cd0ede48e4b09822b029a25649af89c0843322c404b81b909e242bc10c8785134a257c055814b06664c1a3c2c09703721ccc2ed935923d6253a10cc389070e4d7c4588097037213c485782190f0a0d2c4d280ab019a1dcc42292f3116a27323c2c8b1215e1e1445ac30124b9086604b81b903ba24dc49487330bb60d2c10c4785812e13c445a923b1382274c3c29366916b27144e689bf0e664a720bac965116622c42788175116a09cc85785670aaa158c2ae88b71206243c9cb890c916f06e48578097116e268c4e294070ee6211449383a8916f025c857801f0aba4c3457a892703fa58a474c89a1125a02ac30183452c024a5245ac26b12c905d645890af04d623fc04b8511037213c44c78983029a02ac066876f247205d41a2930d1249189e2ec86269167))))) (q (q (q (ReplayFast.packedGroup 6 0x9e419888bf13a208644ea87af128d0cc634188a304f217e42ab855f0b52076c0ec8d450ede24bc198834912ae157447245f98d06228c2fc898f15ea35546a2876f13952bd610c873503824ddc97993e3281613c410c80a903b209342ec8ae31282232c4bfc1c927491a0e45182790ede2bcc2ab85690d0625fc48bc917114925fe0ed9193026e53aa48bc219125e31445f348a392fe15940ec891715ea1dbc4514af58432076c0eb81d90aba58b457a8c6183d6251a57ac219069635f2475c55d11d526be31c8ae892ff08642b481db0aae075c489876f12221a0c477866d11e607ac82082b120a922ce4668097115117e610c824f18c22bd4141891312fe10cc45985f9135d355613c8af298c32bd46308219049e0a0c4bf8d450432093c321828292ff007400a897e98c308640eb81d918c235541a5962d1afb07ac4654d5595ea318492e88c106920c044774c6195ea1d3c0ed81d90aba16944514c518f5e246a57ac279138d272e0ed81d9114a0cc41a488a90aba227a4e3c5570aca07642f8824c931f272c4c789c70ede24aa4e3c1db03b20cc41a489550aba23824c7c1d71242242c13c898313172bcc8294983843207ac4a149218aca0764119891795d25a444c147bd85e6250a10cc2190f7a26421d6c26f0881086648b8219016609b41d682711316263c4e388f712922664196818d1241271e4e3832706820ce44ae818d1239271e47a832b064a244c0c688ee9317086448b827112c2245c10c87ab0fb221943a180b3075a17f413a86291329259e63090f08477075c0ec823a8edf076c4b3421984321dba4b3c301261a36e211dc9892c4a08ec8bc49339266259c47a83451199259e196832f118124ce477891d0666231a451c8a311de247419a89329147228c198834711e9228e489832d12b91dbe4b089170ede1ef44c581d703b21104308826f04d2271c0d481a1233e05ec278889705f2044c179891a8edf245c4c58af51146070410c896718a225b439f8af31a8a01a43b74d4583ae586a628caf50432076448b826f11ee2c4631f8ae891571cfc3019311280d086648b898b0f7a0862451c91715ea22ac1398b111146155c2b281d918a217cc5744c5195ea22ac58888a30e924a2418081dd11492c46135891695eb1ef448b898b08821eac3ed87750386245c0eb81d90c2209bc31f864304d2028c45780cf00d2075c0ec8a5f230623f2578c0ab2819274e470832912a9273e45588a90652227a4e3c98f136e23dc4678333129126de4db88c1065223d24dbc327067e23324d7c1d90621267e0df95f693374eec43d499991ee25c419a894893270bfc2aa498f83b6076418d831d03521c741d6498983ae2606b148ee69233180c39447bd922e155c2b281d70abe07643de827504da17d447e843501aa16ac0e947bd922e24643de497384de10fa3dec973115e00740ec801513021ef413788fd00de3b7431f8f0c9303262c21f4919915e245c4c4898f12321ce44cc491991a2264c4ce89171316260430180ab03b2246447e8a712529246648b898b1302180c0dc81d904d624644b0894b06524a444cbc5d90499264e48b898b1302180c30f80ab03b21b2c9eb8af1132526264c589890a2e10cc57889950a2615a40138467002a155c8e38985133a0764b3991530bb6264e12688fc931326244c7c4331329262e05f861b075926264c086030a4e072c45781db03ae076449e898904d206a42a194d529321cbc388899d133225841918691037e0bd41b8941f1295262638a92a69043208444549839f4207644db497f886601f24bac5ed0499253689582b9215124fe35d86f2925b076c175811305a524a63a6922c924f190c2d4430f861e0b9a492d05504063cda442c161110924660ed81d925b1185630a8268922b0c0434248ff8e7a503229cc1bd0a0614e2473c3a71012207c20a87092a5d238e39d809c80ef005c03b48dd8c36568246cc1c311ab180c2aa48c984b20a023facfd323d2271c3fa48c583424d6a461c73729ce0daa45ec33d159d22ee2818896916722fc037897e91631214237913a88d7120423f846b2281228627d85050a023512447c3371795221e0de81bb037228b2442c1db03b21b1c191483183b209fc411c63f0499159e27784e90d76147a2b1c017035e02e405e814301a204fa2aac74129e1103e2bb839487130e9c779438787a6438a1c2c69713a50e0e0c5932686233b74786422b8a764d9444441758e3a1bca00fc67305f64ffa00bc017133626244c9838718a242544c588b3116207048d7884313361a3c1c389891252208c4e9893e802f42544948389002e007c4c1842d084e540c8b74017802e007e4c4919b070d005e0ba8017045625344ba801f27da235200fc435116224a41c4801f012e3eca115c22b074e262a115c929070a0e248aa4175933e0e1c1888989133619ac398822b0a4e159c2aa868112521abcb08817507063af4443840f139d0c46188898909f20e1a188c311070e1abc49485670aaa1a044c4899b0cd63af40ba822b0706103c39885270dba221c426909513361a3c4c5438392520e0c1c283891621126630194a4845726244cd822b0cd6267a115c22b132626244cd89290e76267c27f8499030e21044369611070d126624c8387802e0e1c1c4894d26be263a24cc9291336262427f81871082) (ReplayFast.packedGroup 6 0x40ac81e87b30f6e0844107830b03ca078c1bf87c703360b9408f811d0d2a1a4c95c401d843202a40438015266e0bac0c481eb244a1ed4171401591a213440ed81d9010e4b6410c81d700460054454802715e6038c1af925d03aa00746a288a703d6319481940e3843200543b780278c0e009a00ac02704f609dc268808703b6076496c8015049a0acc07184f10a220e8c3768961132a252c4c6898504a20ca43ed910b225e1e1c24888f881c7075c2a381d701aa26240b79626804f23f404381db03b24b64538894b0432155c2b281d9041a0ccc84388a30be9008e06185b1004e008c26881d524ba0d7c10c824f050600743218d448047134401381d524ba0d7c2d880c30abe09e46f0801d2542351200ec08709a214a410c824f003a008c0ec801500fa4aa421381310a220304afc81b6804f16c40ed81d9010e4b640718607004e2c4447a402781c6181c2fc83310b621344124814d0a4606e40ed81d9010e4b6412a84c711e6046c2b480270242241c2198467085a512425245f981c60cc42688607010e1a0c12485f9121109260dc82190152076404b8a7104911a0e04381db03b24b644a985f98c7e170a12ac21901520d743ae819b0fa61edca7e86ff0e7a09544ad820d1221170e3a393808663030c2fc81db03b2021c96c8949043223dc10683308b63030c2d8868306520ccc2e188f68f5708643b7c24f05091a0e0ed81d9010e4b642d88949136e17e606185c28b63086404381db03b24b643b7893304f216c4197892f0bf2189e3d78be68b63021c0ed81d925b21dbc49c808703b6076496c891d0432009c0eb801503d6254408c80fd05623f2a268c1db03b2021c96c87bf09a216c44aa883711c116c62d884d1115e1efc0ed81d9010e4b644ab88e5065e227a2d8c6830e7e086430286270f5613441b287bf0bb24c743de88d102de4dfa268c961115e22143df862709a2076c0ec808725b208641ae89d30a421d0c12685d911662334472830d0c0a16c434888e891670ca44a548af8c0e189a442c627115e221413c893a910b189c45787bf03b6076404392d91166038c44289ce81c7086412780e291671efc0ed81d9010e4b6449c930d0bf122be46581d9010e1efc0ed92d9065224e23dfc93d0c4e021c0ec87bf12ea075c4c5489fa61a24ba442c27712c11ef64b08277115d1eae0e181c1037a233c13b889e8d073784313c8fd09a2086410687ee89a313443d5862704f223f2313c4d103b6076404392d90d06189c4aa88e10f7a20de197930d12551ef60eb81d9130640b2341c1db03b2021c96c876f12661a0a313c4d103b6076404392d9043209dc3de89571152181439f9259247a217c3138de08f7b021c10c81db03ae07649868af3122e1ef40f5828b20551ef60ec90850bf3232c197891a89a3258426881d9010e25d43f785f9065213440ec88e5132e086430288e10386566c17988ca8bf313440ec85570abe181c2fc44d18f56076c0ec808725b2086412788f7121609fc14089b70e8613443e9923d0f791fbe0ed81d9010e4b644a547ab83b6076404392d904661eac4aa87ef129226dc10c8233049e23023f7c1db03b2021c96c8219106e22a44598a710fde3dfc7c389570c723e1241bc23303b6076404392d904fa20dc34147ab8f560ccc1198219049e2214460c281114707644d79084910b1eac199888504fa1a0a3dfc1eb04311eae442823303b6076404392d911c21eac1938933261a233a3d5c6830466076c0ec808725b2086413e88cf136e1eac3e9923d271a1efa442c33111a120de9868932900b076483f47ef8c0a1cfc9d49258866307641998f7f012e22ba043c087066224823dfc43111ad0cc63df808704660cc40ed81d906820d2c4cc855d119d1efe043833103b607644b887bf064e0cfc475895c8f7f0864630808703ae076481682371ee51e9e3ed83688b8707642e1824c8a8f0354b0d40878662086412780870a8e0a14303c1d91045151e13d89c68567155c2af84352911021e04383310432093c13f84390501021e04383310432093c2a388f7122623d4485832b0f561f4c91e82b304fe181c71887a68f7b4e343d3c4311201181e10c81eb11e5151e19885570aca076412685470b870864127863f0509151e13d85f089a30dac3d587bc856708641278280810f267400b833103b6076418d8155100a228c4a088cf05e6086444288c103d6051c18e86ad060a15a42ab85650abe0934ad688cf067a231c0ed81d703b20acc7b78f6d1eea236c7b885c3010e1e9c8e98d890f7e1e447b082d11ef61fbc41a42b3919e0cf410c88df03b6075c0ec82b3006e263c818903d010649e42a386071da2026426888890f7220da4c7c03703ae07649348085131e40bca2f840a8567263c8e987910aae15940eb840b0566416a4c7c0150745251e01c943c92830cc4402834312c1236e0eb81d91eda49a47ba48a392760d0c46548058662086445181eb1009228e0ed81d90636055418e86ad110a24ec4798941119606ec27e899726e120161988305110a076c0ec831b02aa075c81681470432228c46788df0e6e0bcc1b587db0fa61fec91e8e3111b620149a148db89f2236a451c8851146141427e89a89147075c828888503b6076418d81550a390cc61988277114522fe14590388d07155c2af81d90bf316a484243319146)) (q (ReplayFast.packedGroup 6 0x99a499c04f252d24be02792128c1b013c306492d809e477a073c04f01cd1cb6027872c836f013c0db491b82ae14549dc471f8e6255a238bc1bb06524ecc973452f838a4a9409f4529809e231c1e441a58c864fda027c04f0a5e06941f685291b9d095e0f58256813305a412080988cf7482c01b94448a5b2f5425a8bd2896712cc69241ad8c9219ea0d2c1a50a5214bc0d68df3009d06b638b81ad1cca0f9c02741ad8e2e10dc0d68d63006214b4297838b040637c495583ef0b2a48ac7618d9d0e3e1e5c3f4839108f2124475194e51b8d1c7e1248e468e2f14a42978716835b013c1e7871e834b06940d68be7123606b4294852d125712ec2588bf8923706b4294852d0a572fcc25a8bf0834b06946b385290a56516ca7b491384b20932483c5530b511c7e294852f28c11c5ea30804e8a73156c3434217842e14e20d6c04f035a15fc489871f0e2e542c8ff81371b651c7e0d68717055a1c7c6a68657277a013a38fc04f035a080c2bf89130e2e542c4838ddc835b244c4958e550582375409b8d771256395402782c11baa1c5c71182ad0e3e06b4101891b1c0124ae16182c71b6e244c09b82c3058e36dc0278d530e2e385c156871f035a080c6f1891ba5163b549ef49139236244c71d82c31c4d248e010822e9227246c38b8e152352244a38bc2890e2e013c156891d8afe4ef42ad892692370bac489891b123924860208118923b0afc15d8e5492370bac8d48ea8922f4bd40fe4913a36e36d415d8db68e2f1c5c72a82b11c4524462ca85aa921718e49504847807a211a24ac495075d23864708abe92130bfca3d49078c864b22480cad511fb2b4c25a8ad891f312dc690428b896a34e20c8c69705da0a2c0c8836c91ef09bc5cf458b91ea23dc68141a5834a162a47bcd0d09f233c20d2c4f1034a06b40c048f591ea13fc2798d0689ef13dc6868d0309fa2b2227bc4f7159e13d456348f599ee13d467744f789ee140c68348d791ae2fa22c5c52b0b1623ce47985012c1523ce56384f3158523be2b085530be923ae30191d68b1714a456485290b1633c2474c39d0736003c2a783c891cb186c297836322b5040e17f810291c356cc55248df8c7a596246dc08d027229a233dc57b007e11e433d4885a9a20aaa094c8850252129246cc1610d8e534418f88b321e64d7a46bd59517c5234604b9378919f48e4b0948cd87a23ec2465c5fb0279231e03194f891830584363940f08ca0c7a45fc09726b922ce04885d5045904ee09d817a91630aa48c948af817a00aa454c1c52871229e32a88a5aa7e4a32451c1c125b5227e2bf865505a21a1a442c4a30d320a9a440d28104de51aa2afc55f0b2a164c033802a906f02c401548318d761bc2410c7b910fd0de62ca83789017165cac4480590420e1200bc0171bf51fbe00b95ce8f7f005c63440d1802e03423dec01724891afe00b86be8f6b005cb32415b802e056a16ec01705b91eae00b93a68edf005caad45a3802e168a39ac01713551b7e00b95e48c27005c3094695802e53fa057c017015d1a4e00b936c8d13005c93d4057802e015a341c01725f1189e00b92428c43005c4404607802e48ca2fdc017236517e600b85fa8057005c015456d802e15b2187c7d70fa61f1c3e5830e8b631b442f04569874e202a2b2c239048a3db22a3d035046e3de2268d1791e15131e0d58688841f06f4107438185fe23621b3c48111610d7634889c886630d941c0430b83864872146c11d05190b8e0559346831707440c542b38e86574a12ac59b2a3d094632e8e5c849300dca6141f38aee07ca039c12500e508ee1ee8620842303ac8b840bb802e093c10c80ba841f1cd436f418bab8a336a08fc7312a55038e19295d8810f0544ae04027817a570a00ec73d27b100560ec8027003a2c4400a4027802a021c0ec897511f9005600e801503ae2bcc2a3401581c6021c00a87ab266e1fbc00e821903b6075c180892f004e2512071c93d002a021c3d5874901c6169410c86270fde007410c81db03ae009a071c7ef002a021c3d59337003a08640ed81d706022294453802783d622fa00ec02711fa007430f80270432155c2b287ef041a17d40ec8a7110090076013801d132a0354321823b11f9009e013801d010e076412685d904f6030c0ed92d90432252c3de8995064a1814acd80e31245009e10c801d04ee09ec08f896d0316076412685d9004e1cfc571893a804f007413b8015004e021a08fc1c3023e005400e827b03b6076404392d912ae270c192851729f624ba08fc3670316005404381d9049a176410c8ae329aa070c4a140e3925a0052013d4d512d1008e0df876d0ee648f43ec88890dfe0dc200ec01d004e0054043801d0e8a09e4011821903ae076407181eb2c5a08640f5856903b6155c0eb85a511de0a2c16186872081038e479832d0b4a246a013c0270431008e0118219003a009e12788308047021c00e81db03b24b6410c81d704f223d449c81eb2c59007600e821903b6076404392d91152255c49c87af12b5007604380150f561d242d28917003a251410c81db03ae157c011401d922e08640ed81d70abe00744538023851607ac1619041245640fa00ec015010e1eac0e491e5122e24f400b8219015215a42af85570aca56b40438015266e0bac145801d051608641ae81db03ae07640f592251bb6) (q (ReplayFast.packedGroup 6 0x23c20248218caa0b62364d465220d10e68158b6a84fb055c3644077802a01da13ac43904e909ee0dd837084eb09d413d8f7904fa2cca21bc337163d10c64a993bc84eb10dc7bc827b04fa09d4218858f2be62bec5bb8b1b16ca07ac00e88211c61431e6f488f0886f09ec7bc8437206740cc8638b49097a2dda863c4b909762d32857c2f905fe2f9a854c329291d425e6f4904680ef073403b8113115204f284ac34314a92de65bc8b712aca369a843c6bd1e19420e35d872c91e323c47a846c98356131c0aa86c8969f2d3c1a18a5894c70cf419d8a629dfb081c1008efca103433c83fc2071e6540d6867820120a52dd677782031f9d2dce39e836a8baf1c6c2eb4b6996d22dd45bb84b116e52dd681a84ad16e92da65b78b6916d541e608a810d0055414614982031aa1410e91a89d49a9f0a4c10082930406353a77fc20704023bfa81ec1e903f224ce1498932a06b12ec5b4c4b516d140ce5a18b6f097e2daa306c5590ac21a7430648c38d5e230a818c80b1ca940b67de813ca05755945a95023802a06040c180410f55407e10190429f07090411a8f8294ef3b9453b834115014066193833f1531404eb119624a0230b647d2c4650fe90c5e18b80f305553e6e7c7823720f10566190815918760c726bfd083046e3e7a6bccd7f1af13e667cc8fa5035a3e6a7c0d081048208d47c0489182b6273a056c0ad112122de45b82d8a00f07ac718500391e6340c67884fb15913f864a986809ef318fc7bc4aa395462e524aec95d2ac215b27e9c69b0b412cde1b081b694cf2cdc5334fcb848608e48424fbd80c6049c1e64e05834e38127d9c2ad0d0938160e68e2695d32ba41208e0496572cac7ce4fb18a9e156c3404faf8bf23d82551c1eb18252a562fd802b01ce04fa199c33315462a5419a8ab096232c448914fada432238e5d488e29f533b7c1228f269f2f09047cb4f87848609147c74f7f83b204bc0738045036e019c046802a9ef7146c418851e9ef3190c7bc8a8794e22a1a533cbe705fe299a330c661048a08e47be4f798c86035413a82331ef21564116801903ee3dd27bcc1f91eeb586c1218a5e9ee732cc9638c6a9edf049c34e4e15a2c2091470a4f6d845a15441cd4f618b221a72551c32706822a8a199c33f06960ccc61f4f0d8e8a1bc2779c9530cb60b62772c339068a0d1c5584edd8cbe0b5276accf1112e31f26fac1af1be93b0e022957a9d7f1cec96894049d7b126c396445f811a08ba227d4cd08be113a75cc57d0be93abe49e922a906721dc4194ea98e721aa2752c9530d0d3a8e6f090229ca33b94af38fae9bbf1c9c0d884a88baf175c3da47c19ca21f046ef4e99894a1a72741c0ef18751b262e286c89ccb254c9f34e5d809e0f3272cc9552341395602783ca9c8f00840604e3b92a61a1c2a7869c9c4f01840fb4e239d4a0a9a70bd6870d3938567d593251dcd384e2ad91a09c0324cc0fe4129a1e604a2527c48d131929364c68491258928869c7869b0ad923364668faa942b293c5048a4d142a4a7c5104dfb893a06da6e7c1cf12891afe2ac8dce88b71afc22d4df3927246826f8cd311a72140c56c4aed95da13fc5724de38922123c8a14de1890e1224241914c9bbb202c1e44ddba0123be41e9900e89db056c2764dd5845e158415545d18ba21cb26e7c5610d39335e39c873b19ad371e2e5856c9b73196c34549d380c6274a6dbcf1b218e0f5c8654db5a19e44bc34f91209b67105c91f4da9a2160f448884da38d3a25d26cec59d03f9354e6ce8d53154936761a0833f157d362614f802a9afb07148e64d77a1a60b1c7f44d678dce254a6b1c425088135562c285f49aa70d2c63c4d4d827204c40db4695ab0a1a526a2c7ab036d34d6075802a9a4b17ec9004d21812600aa66dc6bf09cd19ee7c9867b21f131a62fc84a498cb00dca5d467b848a19ea296c52d17cd3186047808b1285270e34889c298a30b1c8924c3b8cb60a9a271c4e3098d271e4e389e886330c641174ab5956a0dc25fcc31904612f5635d816295eb021433d452d95ea14b2595c243162309047de4af5897e12dc5fc4a6998760b1c15b90bc93ab4dac5a68b45096a2d220aec15d02b200aa4e9c4a12789274679783d3221d273e0478408939715f4a2549c9a79612ec27f917c938f2c2c57e835d1605270e0f582f723c5008e17981eb004526dea6880f6936b043408a80ba8167073405981b6935f056c0db43e58c6e15f41f249ab88fe130a4d4c7470a22150a4ced617028526669e3921702791c7e282871e932f0744093813e8d9b1cc438186cd0d45265605d8268931f0964459406180c201740db4185830a12a24c6c98d131e40642459002931f11cc23a900c931b404c811498b811a06da4c4c2c71a69194e2c193e703ea194432988df0be5231e1f184a8809f013c463480b809e202a46dc04f11b5237e02788de930b013c4da40b7809e02da2e2c04f0b891dee027877a9307013c75f4975809e3a0a00bc04f002d25c6027915c92db013cabc4619809e18624b4c04f203d25860278b2a92bb013cb17495b809e538a4abc04f2b011dbe027876e92ab013cb194953809e58724a8c04f2b25252e02791909293013c9914945809e543a4a1c04f23d9250602794e8927b013ca86465b809e196a49dc04f27e924e602793fa80af013c02b4267809e) (ReplayFast.packedGroup 6 0x182436585dd10b61e6490551eba61e050258fd04710ab17cc968926510aa3bfc2ca80b3256d2c068578b1f1601215642a859524ca4b4405985f3256d3b6e1f0806690ab2154093864316d241bc76d48558be6215495b45f3839e050c09285f32626531c77f45f3a46e17cc5b44b1d85fa0bbc58e45f38be6073c0a181251252411c988922f2a6e15646aa86608be7073c0a1812523d6531c0e782750be63b6e76d8f86a3d70f9c8f581cf02860494a6386430be63b6a8f5c1410c86241c91b91eb277a4a3c4b281dd0a5714ac5f345f3970215f41bb85f2a3d74b4432191eb1f0d4b4e30d86f9017e5502943d36921b949e605492d2a3d74a842c8857d2afa2e04943945d050e0a0c3a48377127a068493c86bd04d208bc01091eaa1bf3e5c7f5848921bd4c8e49e856c9dff3bfcb0a531fa97a185c134531d8c364b82989d2ed21e14b8605f82688cc34b84330531184b2511a952c72d10161a7276dcf030402081c1228eda9feb15cc87e400582d200127cbc485090e3fd27c3cf871f2e4a92983c1a904d14bf624782aaa5df0a1c977827ea5f353449f9851aa5df034c13452ed840e3d42975c19f06ee0a1a973c58311de1a1a972c25d2b3d4b861038310a5b746b425184a50b3a54da78fc3d707a23c7a968c35f06c609fa966c5db0c494b160fb8de903f204acab052b98b2616aa154c48f05514ade3218286a54b3e3c12290d0a31f2f8c5f288a31409448e654851e8e571cac8854ca9a5fa060a62ac43508660a1a5c7d123171d30f656a8c8f0652316a4eec9dd19112afe192833d18a92abe5578c3d066e32a2140cabf18f20d24552427f84fe09d414049a384ba09324bdd18f1346120c4bd4de19bc236628f1c47f09024542029d1e326d2014a7e3c2411f8d47a6b00912c992b15848f44c5f997231ac1a18ab2986b31546448329159d2a6e62f8a9b186a3252081ccbb198a330c636860302052afe19e833b157d49f693e83caa53b330444b8c6c910b3864442944a96575074a658bd896232c441228b2a98bf317c54d5297a52e45dc2389026a52f11bc244901490df44848c0916f22fe3eec437901c95d308243cf887b1d5129c65388ae8a52b156494d8614917b22f45e38a7b06862fa289bc2c3220b0ac485a50b1a21a4226242846f220922f645e8c8906922a9a45ec33b11790a768589139226e0a748444aaf95422aba948ceb903cd49f63c1880a910b154c44251478b9251ca526c15b09dd26362b0910e891f03bc8a34477949a26342478476a4f73d9487852798b06171437085f2a4d315842014355aa2615841aa44e389c64252931d5af0cae2cde07980ef166e0a922e6c5cd0811496651e8cf318fa337c3a08af0a4af0afca3250838e92420a2e8d58512a517362e685d0a49b48ac3a486e1127949162698462a48707d4b3f42678c3254dc13350e3a006478a1a5c34b067e2f2a4aec54f290d18ae315895c9ecb43741e890e29d7300fc7b247b18f623ae25a7cb4f166148fe20b94692a41377e6ef8a20a47759e41cc52399f7205a480d5233831a575290ec18d12e9484e28a8182a0df41bc75c4ded862637b41555211a28a407424891809ecb00dc01d8f64a40305548875173873259e4a3549078ab6241a239c47322e530c61a18c30a3ff4da48834adba6d2366254dca9b15b60cac55451ed834605ea8f5d2f105a947a62a985f2a3c74da48a151df83721e128dec54f2cad46de6898c8706862b327f2c5612abd0ade15b82c105623f9215bd0ab056e3ff28d9ca55161e0cdc57f51af85864da204cc2c1013122fe19f88be803f12c400f45638342158a717c4331c5d0b7600a82dc8edf07143b74ee5ab1e2c1252bcee514ad24be389892e9bc712246f14e8383623a0a34ac62d0d291efe00a87bea3371d0498f42a18d820a824d2c65724990e463a489a4862f00fc1c842558cbe0c5a031c06304a946662698551081200842a98466926707a449951978b3a1cb2481c1b91205392e3998622806700cc72551918e72500233ac3490ce9460e06a88f090930cfc424482f865e20ba8bcc0f52c7905f60e2817ca2e32d64af98b32a2d32e440f58c08841f2fa45de8be3041e29ea802cc87191219ac63e4ea385820b0c7fa4de188fe3a8a6ccd0051bc23662802d1432292123c80251619212302c17b8c9291b7022446d4ea3890a3a8a8aecbb7190d456e00a86932961293ead28aae88ef11dc5279140a2ab1cc4adc50d587aa4352448c891036d451e07981b685430a8418e4cd9896a33c247cc8f91a6131ce00a80ae950b2abc17b8a84988b043409f4ab9957233646398c4522771cf438b5135a9ea3fe415b90a6a2631bdc418851a9d3f1cc433686a29b873a7c63b84bb18d9223e4478bb881c7038c6e14b6596ca49c2891c8e10686311e1948c46a22f20c40b14b8f971e07ac603510f811a08c216fc68f05bd29369628a4d25ca263258ac531162943b62988abb096712e425f84b2a1af29e45e2834317b1425649c877a962b3a0427f8501159d1a0e5a68b3105ea2c522f5c5eb0e8a1a0c303938e944328843964a63961e425458046f5965e4d5a22bc7450d7a3c3437a82cd08ae4a3252bca6314ae2cf2865c337041d02cea9b81cd00c202cc918502b8e8a1bd27bccb492be62cc2497c71b125d2d9638d8a20963f0bf48578b3a95f7)))) (q (q (ReplayFast.packedGroup 6 0x1fd456b472b826e0614034824b05d601ec39588b505b226dc3fa842724b11cae1818137027201e403a82dd00f604c40c2801504960bac1af837504d6526421393f707c6438c1708be70e5617bc2f485110c562a2c3fa84612b0a466a395c2dd21c60b8400a85d90a3a2f74a68815b1bca1fd40db938f0182008484d93dd0d1a1ce4395862510c621dc75484850d45438e87186e5227344e41529585130944e619081590352561499250e39fca1474a6882a4a137118c72c8511194d3a1e161918703c607948a8838f0fd61dac7e48e872135002e00593d28e571cac53f8a6514e61ebc4ec50bf970a2ebc50287af17c942f616182b1217d3e967d290a785860ac485e4fa5a24a0ae4853418581aa061259bc71b0e461c9c51049cf8b92273a56dcb37054d06160c283cf088923e625988f8830b061406a844494db4c748d686f8830b00541f180d5030a0a140988079027201d4448c3630882224437c4185826e061223ac475227106161808184936f26dca26418586e60d7c1f680d507c601a400a8233026201e403a82dd088229b44488adb122a50a42c18687030a1b8432a852b09ce438a56dc01506be09ac16e823315b613c428d815b036e028c8c748918b92106c4484adb95b62b5a536c35f06ea09ac1b982dd002a29b42f785e90c562b5c6f894290d0e542c32a897b270137c67d282e095af2e7451e8c1b19ea1ebc6794a6d84d608cca41912305c204a45364a8b970e2fd45d887af141129b61708fa513c24e941458349225e449c3368df093c32b6456b8a8b14da1ebc4f048dd8b92483405b88dc9a4f202c2b6428b9a4e0a2c69953a587f63fe48928989220d208607b882108cd4e3e53f8bfd066e2f029c0d4f5224130a6048831504612f56641962b15912ca60fc89330d7a07a414981f903ee389c499801900362f52491cf5d1652454218cc08d06310bee2e98315124625b2176d38126ea0bec1768c28a71b469c0a15381a6ea302c1788c92901b182c39d880ca6ff06a40da9030a0334064afe8aa6950b2a14548c2ff05e62a42759ca41012e2b22468c1c111a12c5658a8eb31a1910f613a843ca6f309fc31a8268a6eb2f9c5e482f51761326e1ff851a8c0f181c3784c2b98560bb464d5371809e06dc29480b900554db602781b7011200aa9b3c5fb00cd44ee6358cb7156644ec620401f960a2d744f78b551666007c5a9536598d632b45198cb7195e007c5e653618a02369a9aecc8705fa2f1a4c5c089131523d647a8cf0963b2c745f382f715f94cee1e58e550032058a880c3c5078e1564a4f4d539f763b9c1eb8faa969f354c5a74387a1ba0e1c79250d796463c8486b90d8a1f7106c0db4b7996f22cf287cd0fb22021b5487c4d6facf2146241fc83f04164cea05ec12b017935466a88d730da635ba76ecedd16ad4d6e2dd8e0ea6b33bdc2488f54a1af0f4c87040bd817a571a140c28121ad365601c8d94a69b16ec6ca52ed805602e420080929b13022c0db4ccd999a362418e45358c864d74976935d269a0e0c137827926b207a4149926526b614d29aec6432626190c9a6838304de37a493d92c526b207a4149926515764d6e0e88e26a6b34d34321838307de09bc6f4535784f2325a9a6c643208d4d0e5618c7d0652312a99fc9652bfd383e2ba8e0f03cd466e4aa8460a1ab254cb374f1fa24a441c23c91189c2b2a6c54e84bb155d2d5e16a947f05b52c8e78f90d51e3927464e891069257146c72c85668a572f9c495852a955f2a845574383a67e0e0c2eed21702810e0e9a18e150b1e2d5c9a182870bba07440a1951923360e0c70a842f1645466e2ee843526c22d5e2ee8e15070610cc0e88143085a5464a80925d16ae305c37e915896af177470a8383086607440a1842d2a322c8ea80927b167d0e0e2ee8e15267e4d0c3218287085e163c59f8b3316b62d448cd86032a3221a42aa838316a920be4f78b5514b62d5c5a98b05164606e4417534796ba0bdc58b5343a4ba177299fc5dd24ba3152999cac3012e28f2993c9331295127e24f8df29c2b49946a785dd03a221540db812524ba4c9c9998e150bee1d1c2a186e51c02411a70ac5dd24ba4ccc143885503a249946a781b718aa54642179501264e05047c38c17242e3852999c5dd24ba31540a092170bba18fc9328d4f03a221540db925d18aa54642169501264e3e1c70a8c16a64f177462a8676a64b123c1534c2da4ba15aa5b2ca2116ca1adc35d92a282bf049c510862b0e46057c61652e3808a251295bc1cf06ee17da91bce3b0e5941ee7de83eea087011439a4b1f93a61092494c1cf1251216e093956103f921560d092e28cc30eec03346098b2639522eed26525a218242ee866104ea46f4059466190aa15ac2ee45f3a15e31dc17e8bc48bbb17cc98985dd2066215413f860904b2198229acc1722c212e425e8535194121562f985dd039e050c4948609262254dc42a83772711215698986612085182682385f38cee177658f92d1028249942ee80730166153c987922e8bbb2c7c42a8141235a0fbc02285dd038a050c8e3854f2a6d17762f9828710aa2c7c8d6863f08520fbc30f81410bba153c98745dd90aa17cc58f827f04b219842c78f9521fa05048d683ef008a4c4c0eb92652a6e07f400c801b23d615bc2a88553080e04645b4907b055a31a425484670e36) (ReplayFast.packedGroup 6 0x614a6a86e50dd6116c95085910c325644142445b87de116c2b7c1132021116e1d99591088107ee12581fb07730b644db87f483f7040c0c2824b046607ec5ff82cb079e0ab400a83ef1fca257428e851f0a8210d4213828507724a3c955924104d21a242b793691dc62a741018f3c87730d8c1dd8115025e26d44d741fb85960ab40818185049608cc2f786e50dd607ec1dc890725424a3c22d893c87730b2c1e7801507de46b408a810d025e04d41dc843513520a14a6f89952b1a1a221dcc6eb0a360ee446e92451c860a14449845b9d5a084a1dcc2ad274a0634771828b23064da410991511cb211bc4d08a9c83f7040c37586e50bd217bc00a81fb254255f42c98dde83f700542f481030dd617bc59b83cf030a092c11983ef07720ecc3f7845b0a36536c21a8285049e0d8c4ba81fb26d245447a38ab18406416a28cc519088202f49764a9da076413482b95eb205d2a4e49e92a08a670b5c299894c91f7400c76a42d785ae2b9a271c4e30e46126c72c44e38b8a561c72c84e31bf51c7685282b92219197e32f93f288e72fdc5e48bbf065611ca310cfe5087e107c992447782d23f02145c57b0af24542081c28b29320c0ca7d828b049652640818bff0e8e1bcc310854324ee1c7423b410385165264081830288e72f245fa88fb17d5040e1458185002a092c08182cb008e07444658543027a00848ce87470dbe0aac2a9944a82070a2ca4c8473030a092c2ec82d91506074408a810d0a861c543a38a9b255e040c1428995235a0fbc6564103885e10d40814477834211da541c31d06361c440ce854293370a8c4c282a5091e1084ac248f3885e238e98e82849143265414247298c0a1ca2235c955251d0d9e235836688e711cc5ff88a110d7478c43548a1a2f6461c242914a90d74604245914488eb311c63c4473a5520a2a1c8ca6d05090a2e1458391060511ae2358473091611d2239c46b08e64522364cbe109e62f8a299d0a708fe1204882447784d20a12145c28b0722061412582eb29f611dc29982cb136e49b4740824b0bb24a148f088f3114114ce23b94fb055a0a2c1c882eb1d02092c11985d925b22284364853319e631f443595f68d932b0c63e8c4b06521b22450cc8f1a5e34c461e886b16e511dea7d828b0722092c17582d708ee266c450850109fe2ac45768a93243212ec471499b85ae092c96c92b317aa140425d8aa71f5a2a2247ec99b1d5118ae67b8c7d0656312a227d34522b10b5e16b847f0902443216bd1250916441a145c3910606113c1c88185049608cc17582ad29f62a7431582cb136e50ac93682d715362b541908f310e3649c414588fd068642b216bd4fb002a092c2f785e9250a478462e8c3d19963cc425a90b91a3e2b4c6468c5905ae2a0a85cc127094e3d3e38990bc8c5708cc0c2844f055a2a74a7d839104960bac3158a9b15aa0c1432e831d0e3649c47a78897215b324c25a8c8c9e9f3d3c7dc914322da42e4017857b1da118ae16c8233030a113c1568a9d29f60e4400a824b05d61b2c2f785e925b2317461e914d096a18ac5698c8d06523162315c12f0c5642b495d92a12c4d42b62d7962697e72f2444b8bf295ab323c56a83431a653cc67dc8da7203605a45544a9da23e3cc488483d7275d113e0c2801506ce2a740c180ed038a04440c0815302ae1eac95184630ac2154c32c93dd089e019433c9626953b092c1b3865d15ce0e4411990ad153a2f040bf8331129a223a54ec65d153a0bac15689b71c2a2abc8be866b229942b61b38ae70722092c11982eb0d9642b48ba8bc1129a45349d3c4bb17cd45d61b3865d15ce0bac15689b7229a12ec629514d9f72423c8be8da72172092418387950f9e0d3a856c24b06ce1974573839117a918ae0f491ad052612a4389862a8cbb534407b865c86cf42b41b3914d08da45d2573d11f225612148844adf97c6140453d465d863a0c6c32e953e89d3055c27448a1953a53444508ae709f22b7a983c01505420c6c3449306a3bf323c61e8d2f11f6345a6e5cdcb23bd4e96142938194da110292cce812c4d42fe98e844087230c041c8505f9e82080c82f50599e76080c82c43b5876a0fba85ec71b0e46288223bc2cb136e11da255cde903f2389c2cc859d034e06a427184aa872309ac13b8391126342fc5f3439184d60dd413b8373030a092c49886f307221adc35d82a505c225347d292a308d62b5a5fed2f503ed27860c081530d250ed61da844092630d7c7f28bff04fa2fec170812f126200549c0961b17fa27840c0919f02a61a4c03383c108812ff647c90bc97f71a2c153812302792f0692c80f694ff2ec45f98b8717ea28240f5873f284924c69d288f0842f2fec53f893117fa085c5e0427d83f2389c0fb85990b3a156c936827d24954e968f19626a71f54b4741813c9d0f23e455d49e1ac4e27840b78d531d0d4e067d291df11e14966a68925ea17b3a1cb0d494da17a25328efc1f91c4e0954499472b85620b0c86141858e56061409c91df0dda1b9c2a151dfa9061caa84dca0517ca2f6c8ef8a7a910b2fa453d833717791cae09b818504961cac84d82d901aa22d409c91f1050a0d8c21f80bf14da123c70c89a91109483617087f517b921ae4358624a1370c0c395813704ee09ac2d7909b17ce2a2c90884bd231f2eb45eb8b830f5e280a84dc2e121e6)) (q (ReplayFast.packedGroup 6 0x223c0bf833101c52a2e6f481f70b320174212488f8662223c0bf4a8383ee4a2c97a48b7910a109204cc0991bb522be7ac820320d9021e04388b6910b02e4457420f910a083a53fc5c52b0e1cb24bdcbc7154e0cbc6194923a09a080c79548f9864a2a5a0bac71502e9224e247896c8bf3224c63540298e2600a214ed0032c4d035e97b94da8117022c31080d711e6035c14e83cf088a15be13b830284fb23e48768185897a12bc69e40d7853a0f3c2d7808b0c42160ca85818504960b440c180d7255e526454185f928a62a6c4bd92d481af022c168829d030a0bac18083cf0b5e040c95786210306160c332824b01ae1a043a88fe124d617f45578e152a6a2baa06bc3cf0b5e040c3108583002a17a4370867d0dce09f43f780d701a606344058a2122b223e46f9897a853b022c310829d0ade23cea4c83028adf022c2c1829d0d0e241c34285e9030a0c0c1af827704d6359c222958707dd0a76045856f0539188637694828bf3005412586ed0dc219f437387ef24ee24cc2fc456fa906145e37692a8853b022c16881850a2e0c04a4185af002a1b8433e86e704fa1fbc06b8933053a2aec47845178116145ca41405392f6014a28bc2d1030a0054370867d0dce1fbca15893d10160fba14ec583002a1bb433e86e704fa48cc21d81830fde09b459483bf1fa509f600a824b0dc219f43738519038f24cc3f7408b838e198c0454103842603741eb8d688117071c081827d0116061412583030b5e0d7c1b9827706ea4abc222843f053a15bc20e85171bd218843954517802a17bc2f486e50a2e144454e90b92062202c0ac926d01d24cea2b7c2c312450a762d78be7151612f4863915884fb23cc135837504ee0dcc1af808b038e06142d78a7f053a3f9413e8bfb0e550a760e3808b11e609dc1358a7f020611141ba835f030a092c119856f0a222a7414e846b19852a765e082e101da537c0c5877a94ff463c5f349b58f5e2eb24d7cabd09622ada4d0d47321f523ce0e383028e4b2cdc25341cb97e22e1c5fa81cb17611b16128937f2062135c4b0408b838e022c331c26b06051876a6a8440876b05e409e429d876a104414e43b5a0b2413c8d78f55040641a214ed0b10586417a045c3b5079e071c0818185049608cc21a853f084e1504142835f0116144ca6a94db17fe25747f28ca707de07e40b28015271e3ef409e81770222042c150804f005601fc14e8ad71f4a1c942bd8d851e9a00e404f86c510cd0a765f3829d1515022e1da8435050a0d7c081808b0afa4a84abe845b88b62ffa045c1c70496040c1da8541086a0a141af84270a7e438c1e78185002a08cc1f78de90c3a25747f28ca71f7a04f492582a1079a2b5c33185c928e6390c04591cc8cc7198c7d2872511bb11b424291768e4b3e9489b90b08cc70a745ee461d8bde17a437295870c3a202c510806324a20f321dac1c702060c0c1af8375076a4a845ff86e512790ed60c283b5038e0c0c13b810308820dcc1af83cf07de37a420e841f082e0ecc3319123025e05e2331c1c7060609dc081844106ea0dcc1af8185049608cc2ec8515273a198c8cd899b11ba29fc170812f0e490ed60e3830306ea09dc1b9835f02060614125851f0a361b9459494d113362a4c2f48441079e005411983ef076a561c20b87ef12aa2b5c46ec29d0e571cacb0d4663802a092c2f786e50a2a25d49ce84210c26266c4b0866291270cec559417982f205dc0db461d8dca25d4405861c8e530b04161900c838f0c040e3446b973228d466287af1829117678982032075116e2c8897485434a8c26a8ebd08d50a7614e82a1082311b42428f4d0406418a150c45b22a1072e39c89c2838f040c0e581c7050a092c21f845d2639071e13681c7030a1764175959119e62e7463e87291585095e44b8dc28397095c0c2824b054210444ae8bff07de224c0e58427022640b2208c2a1050a0d8c12b8103030a092c37286eb29aa10441f78893a35a1462150c257030a564212bc1c70206061412582570a3a534454d8bff07de46b4b0d4257838e040c17586e50dd6095c14283630542104649e890a85430bac08181c704ae0a141b186eb0dca13c40c2801504960fbc8d6880b263a14643f7854105423ef409e80f90e2d095e278824b0bb209b421a842b0a3653448ef889719222aa45c98c0b19161cfc0de8ae304ae10446334717958633cc63e8cf518961ce438b45f991e610fa049c0930bf118661018f088a3342fc14241c78a32071c081818504960bac1dc82cb022618642d7824b0a3e147447994d1087e09b444992af155e12f447848938b5e23c4b0d85af171e416c24290708c33092c96c86eb0dca17a42f781130b5e005430c92af112623cc21f818d11ba12f462948dd81ba45645b28950912716bc47884bd0972318c650832915c9186612592d9022603e4278913a853b4da414e4519838e040c22ec1e9052646b422e85410ade25740fe81f900ba01841368261228e14622b7c53f0a8246b40f482930bd21b9428b8b29128209b4130825f28e61466212843e88bb07a4149844504da07e4702859d088a10ec06b94e1243a52da22dc46f22790a7614e912083f711041db841f082e34820e3c45b17fe116c0fd8103030a092c2b783ef002a0eec8d68113008e0b643fa82dd0f5603dc22e81cb038e146222dc1fb0206) (q (ReplayFast.packedGroup 6 0x1c4c59b415981d24cdc14240e9836a092c2e380e9041e16141548fe50be2575418e8c5906ea056415282e117ce17645f182eb13722f9c1198a01042e2b9436c431d841e161415495d52d1e2ffc4ae85c704d603a41f48bc92612411a154c5c712624262107c2a90fde3f9404581b50496171c07485d9039e48b4388952d063a464c1078be713722f8a107cbed2326083a154c7ef1fca022c0da824b0b8e0d7c07483cf039e48b43888321027e06bc154892e8643073c1af89c1064206a4992492f85c2147c55e47ef811642642e341b581d21fbc4988fe50b8e25741ba808b0b0a17c4aea8c59036a0b623f7c2db0b8e11343f787112511240684b83ee8fdf24045ff8fe505aa0b6c075824b01d2005408a87ef03f749940fd47ef85b6045403a87ee92034c342e347ef999a2d5a2f4c3e10849171e07485c70bd2240422091930fde1d444ae82db04960a1498e83630c363adc61d490181d2171c2f482db0fde2f9c5ff85c712011fbe14285e901d2171c0a0807500f217bc16d83cf06c6092c3f791930882186c98e918b125e499c09f8975033a4a1492f91e1238e400c6f89343188d1fbe12585c702820b6c3f789b1157b08cc56f8bdd1bc22af23f7c3630dd61b9470085188bd311342f480e90fde171c7f28bff2a5a464c5f38901917a36d23f7c6cb079e03a42e385e914ce092c00a924b120254b43f7919325d214ac94781ac9203156c0fe85188bd30a1464580e90b8e17a47f28bff0a3e2d5ca83900321ed17a61b1844d191603a42e382d5055a0f3c00a86cb0bd217bc633824b136e06b485c8901110e33d467680a119e1322e1429161089a03a42e38c671fca147c5ab836704361972633c363089a0b5407592f1049626dc1b386eb25f225b4554c61b08812a4e0e095669463465486649b989762f7238bc2bd05760afc80041fb802a07ec1f741ada1ea43640d690e688e70fbc21383cc81d31c5c7f2895d03a203a41af925d2932022c62c858507d2504434e8aa881d31c5c5ff81d11fca25742ec80150de628c43898a9300f226e4645842713620f8c9ee8c670e3204649478ad301d603a41b3889523264dd423949b98de60b6c00a871712ba3f945ff86f314621c64549807900ea0434226802b233a26e4951851d06ce2a6c6da8cf495270504226899b83a2109c4cd4a318de61c5c5ff81d11fca2574953842714622a4c03c8c8b802a322c633c13f035e06c42fd932523264ed46334c8b8232147407596792326319e0718c3d9b6a2f9a549c141089a266a518d2a7084e1c5c5ff81d10de63f944ae801505b652142268115021a14744cd80751373056c4a180bb0509266e83d81428e2f1d1c38b81d524ba52640458c5913ce0fa42f7808b238e003c1af86e51526092c13594111c02266c5f38bdd11e212c45ef47178bde1bcc9548c3d0bd2144421384030dca13c44dc8015049628c407c81151b1a1b7c97d8075199a325c99f871698a30bfc17b8a10987b0fa48f549b998a217a43a384272552144420186e50de617bc00a824b1462464c226924b187a03ac142811906c601e45498c3b217226e2628ca670bd2109c954851108061bcc00a824b1462113461e933f17b930f607694df023201e4a8c4a31a56a050403c86de944b123c15143fb87f63142498c6f313ce09ac12581cf0e9231641af808b1262266e17089b118ce266a4f3c3010de7171c379808b089a22a44d88c3c93b728c44ed8a250652279a379c6f318eb4d3c045488f911e2f9a379c303050a022c37985c7049616142f88fe518ea4e0c8ec81a703520b2c94a8c3c98eb16148e38c6380260114ae846f38b8e1d1c0458585261e471c16c801318c64bc43794c6381160f9c631808b0b0a4c3c2e386e5238e010c007874728563804b0d4c638116161498791c70086092c6318c67a4da4a12631c5c701160f9c2c2930f05b2144407b86e5238e010c00787472856380447892972685171e2e38444988f3fec163912a8b8f022c623968f07ba110437c8284836b5a3c12585c707ba2f240d481af036a0c842e2944d1d3105662e3836102b1311e623828498bb12ec2588cfa98a331447fc4c59889a022a623c5e904960054045844107ba146430d86f9188e0c0c4d88585089a0b649369285289a47848e380110811311e2c2844d188e0c0a5e4cbc908892a2e8d686f91515312e23884892239311e0f482930dca1bac4ba89331de6288434e4c3d83a204f2618c1d12821302e27d8d06916f00541ee88b70881098e13181f697d727848cf806697930f746b14bc19b5244825dfd4b9054d2e66af08424972707248114b8f9fee0b1c8864b8786c20a8a5b9c05b07c631d255ecabd1b31138e49c84e296cb1d1c2338724941f5474afb4a0da49e07c23dac7b527b928065068a0f13b2432c5004aed8dc23aba4abc6e10dce255a575cf5508f23d22573d36700552b968c88be695bf2b7c5ee49e1802a27840be4ae388c21fd2352c73b0d492b565598cad09f632c249bd089126d2b4e92589451c8e0462150c95505412af680d898922f92ade0c09283221d2aa629f85c50be12a76a5b915b0a3d2a5e67a8cd919d9071e37086e70cfa071a53ccbbb178a0ca453c4a4f835206840bd48e1a42a3aa223ac8e108ea30c4182833711c1223ead18a4e86630b0c7ae820320e105fe96d869c81c7) (ReplayFast.packedGroup 6 0x185c37585c91255385e5888a710a5608a41708011237d14ce5b4917a88731bdc4a68533087113969678ea8898f081c79e408f884a023c27284c69a4332dc5ca8c6b196a2acc30282ff1a412c6658c90dc97f3023426385d317f117e62fc8bcc9c0b09d463a4dfba21e09325b5cfd520c211ec82d4af996862be45b54b7da7962df45874df998da305417a8cc4828b15ec0a241d783ae01940154df1860646b40c64ded9fce20a26f4c587073d377e5ac8b5b16a22d741c08b32946328c487b44e589ca10225b7c27508752c6687f847921d52be657c8b1903662dba0c6c275261a063497745398a9e14e2341c6831ef1375628f940e96f3011c36f4313811a123c1898dd4961b05841cc491f84d2063448f8b7894ab115488b482994aa2c3457788291615376e13a92e69237195c48d4d31891e376a552d5bf1549295e15882c31e310d2e52b834a93872f9c5d68bd3170614b44e14cd7ac0e4a345a749c399ae270a61dd1591a6214b2531c5af14ce30ea1a5c34b14c5376e9929585170d373e100905a9b8f404c4ea91829b870cbcb0d4da989b62bea6c6cd1f167d36269578f729b0b4d14134931d2a9d026604c8d529a6b06ac0d4848f1349329e65390f69a6334d46984d7f8df20e6498e4d3d9e2e0ae47af4d359a7a0f5469a4d319a62460212ac1cd04ea09c41ba82549aef332c7e04d63a5b602f269ed5531eb934d68b182b9216d34c615c90ba9997461457a916a84ab332c12a91389a4f0054a379285044625742b64d218376155268fca7126223dd2683c5851f4533665fd95851d05330e66183d51eba588477c4ccd8e421bc2665c1b7091e319a661d16322ae483c8074ca9a2de4604907901c994f08048354c3b8a5a43c255fd115225a2bd47d049dd957e277253bc0391db11c7689b871c86970d2c53b466b8cd64ffa5c3cb87187532862e28d2699230c041434b2596322dbc5b88b07253e2c923dfc7bf02b215aa623c1130a3d1efe0ac863f192232843df86ed29320c040ac85830c7e0a0c65388ef188d329e2c18538988f245c62390be994318fc0744c918c7e2bb60ac85f68f7f0d7c926945c8f0701d446546f38a06291a28cc1f90b321e0c8cb44ffa4da52c20e3cbe317ba13fc5f4415982b2071c13c837501161464985858504d60d7c8e39483001e010c3768aed0306526418094830dda1a1c2ad86552462589c801926d23c114660e3827901d1071e0ac85190c7e160c125808b050a520c22691c700864d4c18181c70f7e09a223ed125223211f47fc451982b218fc37941598c7e056412580e9290642640e385170a3132362c2844d238e01e40a04a31840e3d5a31ec3ed02810cae0e28111065505660ac863d04f24264921463d82b228c431e85ed0c6218e47198e64946305642c1824b2486145c34386e7050a0d8c4a982610a31056631f8158863b28c415d831c8127024c2524c4d866e3132645d331041d071e0eb81c698cf02346f64c5984ea48ca597c3e3247d2bd61228af4868f0d1c597426380ba098a614c5d51851173e1af908284cb173c13241db83b634d2623c1d91b8d30fe09b8f7e97271c4c71d45d78e46175a0c8c32503211ef600a87bc966f1b2cb1b4ae586be373a56fc4bf1d7d2af634c92a2951b083ca969192940307ec98896268127069c0d7809293cf27040b7816d1ec5273e3d5818093972c3c52a850316150d1e19c832d068e30fa4e0cfe9219a05ac7c749b981d654b432f82a2864350ac4cd40e9864203a44d8c5f712834c34143493fa0322a32498c2411f3506b61cc81ac925f172cac19372894312840db489188821be414142fb85f61cb2190c0e90bee23bc190906f1262113484c813707de54b48d6872b160a2604120961a86430c8407485f720de24fc5f3892f12620d7c3a481cf0506224495484270dca26e42c289b11aaa52f49369353128218524dcd1bd133601a484d499ba4da0fbca088e5c912322442c285f5297a17249c04891a0de266c098807900ea22424cdc3ef282246b429588f0927f03a447785f705c224c41af81cf0506246c12d9324926303a41434891802a0f8c448492fa5d604fc0e7828692370a9c15280f325091fbe3a38511127d1c5e04b8b0484cb0994ab146c9939e362470c43b78d922f72190c321089a03a42fb94d5002a41bc1438283266e04bc09b83ef0ede0edc2204321949e22a44c180e92962054c6fc85f72426273ca6a9381050507ee7c18d7e81d303a44f3815881d30564ae580e8835b536c70c861b06424b820acc0e902b225747f281fb01161bcc62c858506be17c40d6874f0b8a26c470b45c780ea0b720fdc15912ba03a40fd895f089a00544af811124ba092c2e3812d00ea1dbc14245c7a5f6266c4e586de83f703a40ac895f021604440e2895d002a07ec1af826b17fe07e48238075172600ac22080b912d107ee074815912be04440e2801503f60cae0c087ab00ea49920fdc24b089a042c08881c5050a0d8c05d8bff12d207ea190c01903f90c7615f912a85532fa45e3832b1779083e38b8ea31aed06b60e48ca882b303a40ac808b0de631640e488a9136204f20acc0e929aa07140ac93e906c64cdc36583cf002a246c107895f0222042c22680bb0552299c0d642a9838a049c91a80750edd06b629589610359085e03c80750055083e998895e836b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c4180842b086a02f402981cd04ea504409e926d02460494138837503ee33642c4892b11b235546ed85f700521712058c05307ba10ac21a80bd04ea034c18180b3089a02c446483c281630734097804504fe4c3c2ab8553036e0bac13a8c3f01624bbc0c6815b0e465542059c303055a034c029842b086a02f40e6827501865044936818b0166153c2ac855b237a471c6f98011080e159c801851b1aed062e02980d3039a0bac05e8435060609fca088275031a062c2c4418d84ea06342fb851f1a3e2da448f418b9a0e347a05ec27700a6073405e81a7133202f493681a900a607341ee844d261e153c13681f9187e093205ec3030466014c0e6827501a647340db8123024a04bc13681f70316095c217967111d20b6423280bc84af014c0e68255011b59c41cd82d90a9e119472a808c84ab2aec8c1418b886a10ac0c5858716fe471c0088a790ace476ca54824c831710ac21a827505b211940c58585049631648e38d270022318c4b694a91fca1bac2b3829c8317119404cc24d23b6026205ecd21011b330c654405381aa09d404685af011a014c0e680d3017a0c041ba801504ae10bca4c827d255e0954093941103164734201924b07920a842a785590e4909f6138830106ea0da4572924b002207dc13e8b3e86d3073413a8d31282249b471391832aea347c809892f0bed095e05e82710602034c046805304ae4abc1b481cd282249b4713918326d614ac876834512dd095e1388301039a09d412b836995ca492c00881f7230640cc13ecd1f0f5a404a12bd411027a270c55d812307f6269489a40bd81a6023402980bd085e095c0e6812f036e0bac13a827d1aa64abc12a83692306090421cc44f097a2cd45b68a5d08722d82227cb3b16f629845b3843983762352201d41522f252aa12acd5304aa090437e427d839a04bc0db814701f20bac13a8303133a09f41b489812c36581c5a786bd0e8e1bc42ec824114b22d2c598891916810da68d692db22f2505213eccad06d226ec4d7827d067e385a1b4c2751f76460c4648f8122422d3452c8b4b1662059c507427d83760da43ed878702e611fc8854257839a504404680bd085e04f4a80805304ae354c8ac86fd04824aba12bc1cd027a0c0ca08812324da32b480882cd16fe335c88d912108e23ff20e5c80b079502f606981cd00a602340e5812f036e04bc07c82eb039a0c0c4ce80bd1aa64abc12b82412065095e8ac91ad230502f605e825710d632b212bd0331402095c28d8161157102f613a80bc83970734a0881cb04fa09562279182839709d455d80bd8d06460c7dd88c9046e4242048c3d72165023602981cd04ea10d421580bd07c241bc0e5830115e6034c048812f022a04340db8ddf14e22324046883681230c0413f82751702241c57981cd282204f49368df30bca011c46582550122089c2b3851b200624fc9e4425582460c0413f8b79031a2654201851f27c9072e13a8053017a41bc2158435039a034c181827106ea241c5c08d31277a072c097924b128a039c0db801114aa08b454e8a7108722c120e5d41105c237cc5f3852b0fea072a05ec42b086a014c0e6827507de095418091ad01a609fc05e812f036e138c2fb931f031a1544046898d045d138e0868115060209fc127821907de46b4271808d00560eec68f858996d2460a271c2d10b120b2c180827f07de46b4175930714e237c4623891f1c2a586a05ec27f049e08641f79411027a49b44cd8047024604942ad8597005637cc05e43bd8ace23ea12ac3ef085610d402981cd04ea0ef4097924b01a625140db8011005a0c0c1388375245e09542ce85f7237a1eb46ed84e3079a49c401484f120261cac414459da45e09c40e6859d12e226360b08a788b3b587c917827104ea030c53891831302297c2688b6925d2167448a86cb27291676b0d8a710c0e1cac54e89cb1bd90f0e5388dde877b07342159411027a4d4c4cd81230ab60a9c6f98539241902f697780910133159c53c405381aa09d41de856f0b5e0c04156808b05d60734061826d01a6014c165812f05a204540868015049a06dc046802b017a45cc04c86f71aee2afc4358c7d19ee0d0c5614099885e14fc04c81f90b3216745fc4099818602c44c683c30c0e14740b084751aa64abc5578a9b097a026223ac4752c3526361e2954f0b362fe205ecb6f22e62a2c05e898d154a1bdc1b39258954b13c428d8d8902c2314c5ea8e3b1da902668bf8af522cd014e13a808b0ade0ef406985af2c3e0734136830104660bac0619411027a011c00a824d0bf6024403f8053085e54045528d2080a7073493694112c3e0ab406180531aa64abc04c8e550ab637cc2b3851b2006332a552c099255d23e647c961a94f3146c14e48f994f22a9419d88f897fb11bc79c43bd8ade0c04215843500f60f3c13a808b04660bac0e6826d01a6005412691db00a6039c09782d1022a06dc046802b17fa0fbc1de83bb13192ff694583e101610ef600a83ef17fa586c2c483bd19b6146c0b0934318a62f5471dc4bb23052636a6f928f02c22632029c2ad282204f4936812300a611945bf82d880a7159c28d900300a63b5270cc0151195336e66d836711f5181e00a85890c0d2de60978b789c2f2d142588b4c92572c44538852b05c2161c34291c7251a44fa46cc51b0a3e236470b8d550b0a) (ReplayFast.packedGroup 6 0x3aba41bd55115c51ca63948b8e9053160448847c18a4a148c67c472182b210fa377d42d25461adc377462da66e1c6212ac9e900de2c0a0eac1af163d07360e78ada82ff1c6437e858500a61c843df83c30c5a18fc2c1857d0aa615442a785f7088a10fc0ea949913521efc1b185f70e9202fc30d8adb11ca48344ba86cb04aa06b40bf8493239a29b422f8305026e1f040e6858d04821cac58241cd8e562c1499981cc8b1b243c2c647c1a55e49d47c48f988f5b415415c90388e43014c39087258c7e30b422247218c7e014c2c180e88e33014c2b546fd8c7e1b7e02982828d2b46841b3468381aa0e0a316c0530c7e0a1c31f85850c5a1efc341949908891a0e93f85f68cf74c74221462d8c7e15ac99b85f68bcf154c2a78ec684e3060c1388a5a8bcb1d142bf86e10bce18b46b39322887b150c3a5843e87430e840be443b887a10ea2e0c053050d16f6a8e899e8b3b02ac93088e70ed916262e48e8e8adf0f842d745679cd62bba2abc0391ada4e1a299cb9118f615a463f451ba356436c874846d21dd138e8da80ca896705040e89042895f164c1f085c088eb24e42de444f97ce12bc61541859d0e2aec2598184887307642fd822f045a02ec4c1407d8026006c03e40c180aa030221bc3bf09510eee1eb83ba882318fc22243c38c7e324431f83bd82b231d21ddc3d11e850da622687be865718fc045427d80c23672138c2711ece48e2138cff91f3a05ac88f41d78e06405a0e6cfb51f161f047e4418d8d222382057c437167901ee0428083211901ce24d859b0cb21a72029c0d500e6353c039835f00a60a7403981ab2962014a03bc693027d01ce13a80730b5e01cc029827500f601dc081407b80e60f8403d8053039a02bc1c1807701a606340db813d076a054c0a8811117d6157c1dd418d80a604bc45440af80e60f9c21a807b00a6073413a801501a602bc0be832b03024a0c0458b81077902be03d827700a601dc03981cd04ea13c41da8123024e22a4097890714ce4684546933f17e502369638bc680e70354046818d242e014c0c68113011a073413e83c301a602bc03992350a720f2a057c0530222042c08981cd025e02bc0db815302ae075ca168053130607340db83690d0a5354181827112e2376c538939924e216221e1c27d031a07341e180530216044408981cd025e02bc5f58539077707e4138830286d309d404593bf077909f6029818d022602340e68275077609f40398143246a0e0c1e5950104ee156c2178a8d14c509f60468053031a044408583bb01a6073413a812f015e260c0db815302ae27840eb827d06d209c4a4c837512e210441e0843906ce404c57c4439a54656143bd4411811a371a1ddc18d039a034c1dd83c3a4ca0e0c1368e27208d0eee02981130222042c09780af039a2fac4c193df011a073413a830304e252641ba84ab1876270c55d8fa4876f15640fc413ba7e235ba057cc7302f1023609d81cd015e023498792650706153c136894b208d0236057808c827702bc02981cd027502be029818d021604440978113086a07341dd83dd089a4c3c98585510aa6155c0578983036e05e4a96815717d6119c96d83bd08be29c45b485331f4a0eda1dec26d1bf50eee029818d021604440978435039a0fbc13e80d3130606dc0bc815313c2075c1dd836904e216244b8901286d3014c14ec113060509f602981130add095e47a8ed484ab23bc8de8da2831b549c02940b38e420d8438c835f0166393a0c5c1231889030e38186a2817b558c6af897080a702f49688052817b035405e82750b5e09d40e68053036202f4a1581432866062c045872707c24f74061418b933a040e29c922a818750ac10980dd04ea0a4c0f4872106c21c641af8907251e414420886f1153502f606a8053036207340a1942b017a381490b81b1018626740c540c382060a4c0f4872106c21c641af818c817b030c0e680530362050c1af8275086a0f7404580bd133a0c0a05ec29303d2037439083610e320d7c05e40c380a650ac0619217039a014c0d8814301863814a15829303d21c841b0871906be040c0c582d1031b1bc423a418b82060a4c0f4836106be23e2061c05328560a4c0f480dd0e420d8438c835f086a0fbc226930b017b586c059c6f11c29014e06a805281631af404cc7470de1014e029838304ea02642d7805300e609b40fb90468133014c21a842b01320f9c05881cd04da050408a8277055a21540a1923524ca09d40618af3120e1cd46f98f6100fe02cc1258bff0d2a25d406b86de816709348ed85672006146c64b867a8163073442a923524ca050413a8945002209dc4838b8114ce4ef46f98407267e0ef204cc42b086a014c0398855039a48d49328141011a3234987826d0aa607dc6f98098811b01cc917904680a7014c06f80d500a602c405e81cd2ce20e741cd8999242e4d3c008854f0aa2154c0d381af024e54dc72a8df3011a0c041388bfb045a29c4059408d80a602c40e68999024e06bc1cd85531be6153ca9b934f242e59c405e82eb04ea02342178f75195210e4aba40b3a30653ac6618b02811b014c05881cd133202f413f8127035e0e6c2a98df3034e153c72a95370aa20e74008934f242e09d421d931d0df208bc1cc8dd50166095468f808c816707345fd928c8163014c0e680b1060202cc06992e28167)) (q (ReplayFast.packedGroup 6 0x4a60948464900b014c21f47b788be05ea37ac1c5068f4afc0e2801529624ff410b926c866b0d1c19a8bcb161e0c9c5e143358d961bd419a8341177102360468be28d6708cc2e04619997231ac19e8bcc8aab005402b87348a67014c42a8089018113ee0aa89b906351286250872c899f18648174461a4c644d2223c65b15b50eb612082b126d10d662e48d5486af083c5f3432982ba4a12192cfb105a90c36029846708c24a8c03e941086131c6c389903c853324a414140ad91ea30d41ab829906b20ca46298555064a0bac6008691061a31ec29380ad155a1ce4301849923ae218c359887719023aa42e18bb6815b0d5c14c832900a6289c1868c7b064a300417581b918a624fc137869100a6289c5c891691c621ecc3db87c70eea0b9418480ad0e76320c219935518d50c361d6835705320ca4629842d06190eb61ab829906520c9460082eb0aaa014c5138c5311ea30d45568739088e2e441b180bf0c360eb4635835d00de320c3a381d10b864d0c84a8c81097a13ec402809d18fe21f4a5587d1279d111e02987af144d0eb61ab82990652314c213830c864b133c22383ad064a0b6c16a9343261e2d5c64b944d120e2c62267c3ad064a154c5ab44cd92260a12223c93f04de0d5c14c832911ea30d41d685551e1a111c2198c6b00a6289c0378c53268612f40e886b90e8a20c449f832512fa045c00a842d0a6655cc0c5812716c90eb61d6835705320ca46298c0111ea30d419293430cfa19fc2aa8015192e111c0e884330b8631ac64084bd09f6201463f8127031643c44eb8b64888f0d5c14c8329107d0eb61ab82990652314c600869111ea30d419293430cfe19942aa893f155a0eb4635873906b247ec64185c3084e320463d85230d6623aa1d6c7390d22014c5138359002a2b7c25e8c830d42170c43e887b10ee320441287fb10ca148c35984fb099a0e142679515109e111c63f83f1172217f41d683632171155649f88f5186a0d5c14c83290bda014c0ac8aad18d6314c2ec8c010d22325c48788fc8533314c6198053143e247c556874111ea30d449f829918820564600869105ea267c3eb887729e61a8c6248665084e1bdcaf88bd4853330cc0298a1f123e2ab41ab81bb05320bfc2ff855492571cf417f92d6923f30cc49f8c530e7a014c50f8357037609bc5c582ff06e202a43ed88ff0eea01bc9bd8c4102de10cc48f49198bda31d2485c16d1b4d0d461a8808a90a30d6427d885086af0d5c47dc05313bd2146359852310a10d5e5538919155a314c47d8ac9121623d461a892b0b862b1c2918a990d6630043a0835705ea1a44a0d899e92572a9c48c8aad18a623ec564890b037e176417f959a92332464566491f912e2f5248cc93f154e06fc39e826f14d602a417f88ff06e201bc3e98ab3247a10a456096091801242e3018ac11216109c559890f897a4d0a14cc325055a23d417f899f0fb22194037862526820a62485c7090e820bfc3548ba9133d23ee6298053038623d461a893f05fe0e0405087cd112e2b045628ab309e205649cc93d0864b25ec47d8a99064a29ea47dc32906762ef241fcc53061b0c3447d476d81520ea639d83a8861b2f5439d8275144e23d461a893f0bda2a9c0de8c3304de2e44054830d18f610a463583a9897e01bc695430d81521cec0de860b061a05bc126883f07510c3630580a90e760d6429080cd1f7e1db43b9830d101221143878c9f0db21a341d293dd175523ee02988fb0cca2ab45ea896311ea30d449f9019144e11140ac86f709e253bc98d85ff0c0215c48728667268523ee5568053144e2f545db95b691f3014c51348f591ea56d455348f586864e4a251cf4f0945239e0108011044e2652470c16914b5236629a85ae91ab0b849d745ab8b564104861820311a912be03284ae8b57430c2d588d5834a3c622d5c5ab1f1923262ca890a916f01a41c145aba1864a2c2d590c5048a00c412c88b720ee1ea404187690fd2026c321806f2a2e42d4414c3e7105122de1278259116d16ae2ca86390afa16ac10390a307ce022c83748b7a39e41da3d2c4d30731027e04187a50eca47f444e809f066e3b22435cf5d22a20f5c8c048678726219c53b42998532267a30ec41707dd0eb635c93628213042464f40d381a60d462c8934e821f1a24acc40d381a6043c2c391c7008613fa087d30b01a7043ca6a957f0dee0934a6e83ad261e485c022854f0aa24fe41ee80d30ade1874435823104da0d42435c019043a48c409790468c3b005411085fa81a70114a6a8c1101a6053c9f880eb116d15be37b8179234633321d6ca4f0dee0934a6e81172afe535402994b117921d141378bf886a31be41d641178e260d42087c053021e15f4321857f2afe15bc43581168b8f071403c85c68abf53540d5c0530889043e32193f70c8623540298e1f049a16a42c9957d035621ac99b828504b608740878117a44609341cc861c821f55f42d48b81002a040c4648117021e469c2af461da66e0a1437c861c90d7190c70f824d1702535443592230732110421286f91822115414248d58c8616bc2c8c05302b106ae0c181ab1152293c90980df0c860054a6a85a9259255f42c8859312ea09349fb8399008e109403387ab2a4611020d5c1ab23d9232e37486e3127a16a2464c6e90dc6254c991486b82060b440c186e90dc6) (q (ReplayFast.packedGroup 6 0x2cc2e84b8f816642522f5c0b30bd528060598a00944302cc5104b8b81663f825bfc0b320612a560598a9496f702cc72a4b79816637725bac0b31c4d2dbe0598d6696db02cc6be406181660182329c0b30ca514a60598528809f02cc027480b8166202a46dc0b311b5237e05988de930b02cc4c245c5816617123bdc0b30ef525d6059897492e302cc4b8496d816625b24b4c0b312d12586059896092b702cc4ad49538166254a4a8c0b312a125260598948928b02cc4a24b67816647324a1c0b3128524f6059893c8cb702cc32d4939816624e202bc0b300ad039e05980e68e5b02cc39641b7816606da5b2c25b2a8525e6130897896c30fa41c14b4f9b5a59ba5a5c2cf23752aa62468aa892ab02ccac28954968302cc4c58230967b00448e84333808246ea057c333015d2cd60e883cf0eb23c840a081432a324c3c09290d907a643c4a1390e09663044c4af40af94b642a40574b1985962c6458fc37506052c6634582110c66241a58ac1b9037623e2584c67d0cfe15b257cc0b3038a3512579cb07161614042798a5b23622c22575c41722010f7e02183de95c751ac5cc4adf890a121c18342dd838a0b7255fc24724a524b6059892c95771bb45ff49d193a2255e4ab83d507a23caa4abd10307ae3cb2414c643105123561bc8ff701be3ff21bccffd06f2069477748b78ae60e4a1bccffd016601a41c5805306f23ffc4ab8ff907ae190c45b8abb05060a1c7ed837306ea08e45ba859500ba09849158de511aa4ebc32d82ad15b522de4ab88b69577190c4ab806900a60a0c12c8b74886302cc2184ab99c421e42554c48b060d255e0348ff907ae2dd42ca968b0b2a08cc1c58de511aa4ebc15681f90bce09bc96448d58716379446a49198c6e16ba41fc17f14ed0de61bc8ffc8d4b0f741cd43798afa18e44ab86a501163fa441f837904023f3a41fc9570d4a18e40458fe9040e3bba352c63927ee255c1c18a630afa18e44888b7486c7014c93a435f81662462136d33316a5084e1f68eda836309b421f41a38c222aa206ec0530dea1112059c1a301660e7406e41a381ba010c55c8212816703741f383e90362068c1b1835f25a2014c6a7813d050a056498580b328e10d8634886a485273ec434d40dd81ba2ae4968832b1c6503769688ab901ba084e6b482030525037606e82331572084c6bc803906c22aec06a948d1c3e187c765883f056e383a1b0c1371c6503761198ab906c20d8c126946b01ba3b2c55f8e4f05260b0c1018d72957f084c205879323fa3a5414991dd0406354206ec213157604dca3882d9055a513c3fa80dc957738cc55cc36306be2abe029942e84f71d0413d4aad8e920dcc12c8b288bcb020c2f245cf8b9e02b223bd23b250105b623b816d02d63e8223bc477224d2a960df869112552a7612887f49537014c99a917912912a4e0dd9492951b36646f18de1091a45f20a8c15109c258fc8d24a7981aa0f3c99a8bc094ef1724a564a6380a61efa530c0d523e22cba1efc05b07be47da3d9d5450f65297691e87c5240d030e37d80c293bb1d148984291852236821aad199238e004400983548ea3161c32a8e1b09aa38041ba853f0dd25a043a849c18c6a1112194c72313b908461088db883b30054194410f83b2043a393c5732411073618081cc84fb1c9c13e449f833e127a433c74713811a6e1f1886680bb0174aa341d58e46075221bc69b086d296605c95dc94ab067469a40f381e6319a50fc1c300a62a4a507c1c517d5280609a8c3e93cf07649b649e18b0e3a924eec7271725272e00a89ce93873d34575449f835e127a154c9dd0551270635d95cc92ff1abc8aa470f86b61cc4348870e9233262c11648ef802a07144e743f387e61a8a2f7c0452371157e125836f82fe3e8a1a2c9e713823e4c0b48fee865b164448c836f068a0cb463585ed0466092c65b85af05fe41f49438f9521ba020c19d81e50aad0dbe1968c6b0bda32d43a0855f156606ec1b787d910ca1764312455f8bda157a1a2c5ef07350cb61a2863f11de17dc02987b1065a01f484c8301026e2f3415382b6865b0d1431f87b10bee014c19684f529aa49d44c044f580a61042196c3450c7e17dc59f805305060964222832d116a2f321a2c27900a628cc2ec8cb518ea0d14278925d1966270c559933712fe32e427a8cb093874974659850119590d1692e8cb30e7e070492a884510ca50841358b94865b270c1a2832d15664e7462049c3846641bc4de49b9894e12942cd83c8935f09ac52d499b962a3a024c6c98d0e821cdc688498d990a1ccc644489d98220932183d027034a3bec10183071fad219e20b95208f5303540ac4307a5161ea41828dd304b209847ef898d060e16aa3d4c7a9119240a23d4d28b04b23f7c7b581a51df622743d486430fd24084414900d0ae60f5c433498da98e544400d896d0c824b22183c307200125ee0bf85f492df09cca1149578b0a515249fc5c909a6544caf1802108ce1dec2a986eb0c76512a2d3d55d2966109438d966688b715f4652845b0b4d24be73780fe923f4d1498e95251b09243e92e844491eb0c1c81b40dda8ca08cc96840b381ba044c90b8433016523ae0298284909f0c1c57f483f9bae3b2a418d38b04d608c2412d379050d1b4687c90d3219a1b4486847218e420a0a2f2c0391c6d11962c185e512ad) (ReplayFast.packedGroup 6 0x144c1908561061a02cc126821f02f6003c098842d0e9626e454d4321838a007c1268151026e4c040988b4104de16bc02981c5003e01dc059824d02a204c409b9301168209ac2898399005a01f411982eb09e20644a6a81652c3e0c0c156882106421994166833925221e5c3be8769067a0db47dd945922cd0db6243846d20290cf64979008867333bc67b8c7d0c56230a190c01f02a204dc03b81c52602293c1268131168209ac12e830305b214fc44940b382a206441958077003e014c0e28949266a47dc02a8151026e4c04098851329aa09341cc82e701660c84602897316810c8612682d901e609bc40240b3838a007c0a88131026e014c03b9301266a47dc02a8949049a144c1cc82e7080602cc0c894d50d0a1fd4402874b04f2190c31a844726ca0b845f38bf1096e21ba173c6f915c5054600f81c502a206bc02a813f022247da0a8c1c5003e01dc0a880b912b1054600a800f003204940bc8d2480ef064400f81c500a600542a194991fc610f438a82e700ee003c00c805b1a4a50540a8811314ce146c1904077803e0714029843d05ce01dc29780b9802a04440968af880ef071400a81af00aa02e403b432199da32b463e8cf519e628f425b85bc85cf007c09b818283234f1c00fc1c5003e064417392172d0e49b41d0854f16f50b9e00f94d505ce53ec3428385003e3f8c2d742e7838a007c2a1871100a610f40c8841726925264a6a94fb0be632e46358619196230dc65684f91185064600f819102f90a3e17691588323007ca0a81c500a610f42a187150e223f8ca4c801502160444442842502a254141cc91a70d9209341434151822200540858885084a0714a6f815114b2017e2fd81b6803f144c1478513038a0c8400f819106da055419e805f05ce19dc176c3bb089d017e0e285130642007c0c8836d02aa0cf402f836529aa005408981110d0a0ed439a82ed09f636dc4b2822106710ed6088810b022607142898321003e06441b68155067a53540298015025e0ed4442843f0c861a141c2444fa2660f5479e436d8322007c02f836529aa13fc0899217089e19c41b6444f89fe485c0898191003e017c1b2851329aa07140a181250a7e2ea459182ed85da12f4227436d8552255a19ec39b28a204142a78b7b22ae0f547a541918322007c02f83650a2613c4a6a8053099626cc2f9836d0962334451b8bd3199206fc19e897e86db2f9c66a8a3919ba0cf40df873706da4dbc476419180be0d9428984f129aa014c6638cbd146a32fc0df86af198a06446218df9129e044c4d98b7117a10646a6a8cc70a2632fc357805f00a628d40df8737182a06445e884cb822613fa00fc4ff003e017c1b2805302264d9200fd4d5038a13fc0898177242e007c5bd8609260a0e1661b886a803f13fc90b94d522b2190c00f895d25bd007e27f921713a2017c1c28015038a044439a8e5106ca3d14123811329aa014c15484fb0442007a1c2d21722b2044408581c500a6005409783b5110a192a173d685024a14fc28994d5129e2ea202fc513038a0b9c02f968706420e14a28810522dd0e16a6a851305ce132c02f968702820bac1c281c5064249b435a87f518f91ad67d88b4f16f645621c2cc6d18de31e46388c07070a1a5c40f8873202e31da02fc2e70996044c02f8c6b26ba2cd202fc5130d6a017c33846b5821604440298015038a04bc1da8885242e0b9c265843f0c86456463544cb8a26014c00a828f24ba13fc097810b0222485c0bc8671110a10fc33b82790c7e45646c642e785ce132c92e4671838a0054097810b022205dc0bc88850cd3013c1e344cb8a260a3c029801509fe04bc085811102f2221421f82790cee18fc68f95768643537c9a98960851f0714147805f824e00540e29685076a042c088817700be22145dc89b90ab64a8a173cc7d190e12f4635428f824e1294254869906190a3621383e107c60c820f6c7d910ca1f5c3e3879d00de1d04312940d0c5208242ba8197014a1c242da81e305ce0a3414781ec801b1a441ad81c10a421ce430188ab09321e149cb91d7005e218c434806b0f8e21dc407828d0d463a7c99786710cd2021426585bf03da0034a0b86b4925706fc4954b71867a45522b1c127094a158c2124341824e074420b841b080606da19ccb7106720d045fb4b7196e20cf45834103820618cc622c103187f1d142184465802a119261dc3cf0b5d238e31f843f049630b44714c2b98563e5261acdcf21b930b613c890e985708047bb49b18c7e26c254dd301240257842ac85d30d3a1cb2399c7330ce902ce0598a9a8ea302cc3a84c01816635325ffc0b325f924fe059893e894302cc250455581661552232c0b308c9116e059845a97e702cc630498b8166262a465c0b31195128e05984a297d702cc86a41cb8166072a223c0b3088d11d60598474817b02cc05e4bd5816648da189c0b306252f2e05992e2876b02cc1da4a25816628925e4c0b31941252e059894a8d9302cc36442fb81660bea28cc0b30a311b1605986c4895702cc25542a181660a820bcc0b302f12b4e0598ad2912702cc4494a7f816629fa4d0c0b313412f0e059919a93cf02cc4f34bb981664dc224fc0b3093d278605989e0975702cc9934ba9816649f20afc0b302bd2e6605992a4972702cc72c4609816618222e6c0b30b99123e059848e8ba3)))) (q (q (ReplayFast.packedGroup 6 0xf9c2648a771d2d13261f383dd079e3a142c294350a4e149426483ab00a235aa264c7f110020ff4708863f06dd11e60e683cf02f6149c292817f1cda0fb41f08d571cae01441d587f1100218dca5e92211c0e0ff472d431d9222379a0e6c1cd269e05ec1e9817f063a11e42bb84cb098a367c6d28637292e148c29087e10fce1fb441c83fd0992141a265c4852cc111e629185211b1e398c733848107ee200c41c850902de38fa18ec17b07a64d3c0e684cb063a11e46c78e6d0c6e0dbc285447988f205fc2bb852f1b3612141e885e507fa169c6c045e58a4e14943ff87ed0eae1f84000c001075514be2bb84c5123259a223cce571cfa36442bb848509890c760bd85e502fe171c0e6852f269e0f4c2fb82a1063a398c72f846f2ca2205c40083fd0b4e381a18ec17b0bca05fc2e383d3269e14bc0e685f705420c746cd84791b2d17de6dd831d1af5179631d86eb0bed171e317861688f30f4c242965110321f9c64e8d4b07ca369218ec57702fe131423c84851d42371431f85f70c2e1bac15041cd89960f4c0bd8d93269e396c2978dbf063a3a4c0e68e96863b07cc24587e10eaa171c73c845b1ab604dc18e45c782fe3a5c31b92b88a5f4d3c265817b0a5e0f4a2d3c63f2979157e29185212c8514be2af852f1b4913266c086cb0991157e2d3855f0a5e3a5a2d3c4910912398a2afc55f0aee13122afce6d0a5f18dc3d844cb82f620fa262c3f70ffa546a18ec5250a4215dc01c83970fc21f9c3f6882b07ee38b47488e790d3e0f44260417b80a6056411983d304964d3c0bd8d811b1e362c31f82c30abe10fc6cd8791090a1fb49d783fd07a2364c20b8d9082f70f4c0298159269e08cc0bd8e3f0c7e022c7228e25090a495a0bdc3d300a60c740ac934f006e15e4125823304921e5c3f484c5099618fc21f844501160b6c0bd852f090a546a0bdc54105861724a39841702f6169c6dd8dbd090a0f449d745a782d2122453e44cb87a60c740ac934f0492398c12587910b4e204cb2887ed09951316124879110261fb412584c51cc6169cb2884ca8b4f1fb423c84cb9c163a841fe893f1d21131601b824b098a11bc24284ca898b09243cb882d0fd21e4440980370496056429285212ca2132c64e84c50d3e07346b581371c69132e297893f1cbd0c760ac83d3063a4d3c12584cb1b1e142e01b852e899708cc125863f0116132c24585a705865192265c4cb1b3d0c760ac823307a64d3c31f843f0116105c285831d1cce39fc2e393af07a23ac22e3c4851d61142e28584810916398a285c63f0116092c119850b0b4e05bc6c78d9105864ebc1e88d9a8b4f38fc92b8e248a17142c71f8d8b1c0615dc2f2450b8a46148436a850b10761e642afc2c30492102c6c7451b8f3220ea265c0370a5e146c7498e0d09963922297ce071cb638fc265c4cb1069146e0f9848b0fc251943f682c307ee390227cc2071ad512be31f855e87a70f4c33b8ed287a73b4c2578e9d07a63b5c1f683e70c6e48846ba808b040e38e2257c4af1b5d132e8f783fc895f0f3c2578e7707ce3b4a257c57b2cb511f629185211a05118e293852119c9113e01c88b688430fb48fb43d38842113c73b84631d160f4c53a845a88c736bc2278e77084215d4231965b04063a746ff84af1da5118e210844f1cee0f5c760445b8a4e149402883d30755113e06f8ed2884335d40d28ed2877710ac0ac43b586ba2ce21d0c70d0e020ed41d08c84876b149c63d8521085a320a1d0c3a10a4e31ec290842f19050e862938c7b0a42320c2138c6b031e06649cf8a26870b1ecc44441c985d607244e28b3114cd0d3603c80750d2634920e4c05305060a1417581c9002a09344af812d13161a4c03a8c2c868f3b945f2433d91aa312c23e433982ae07140938b671342107c2d3432192c22f0c210843f0c2257ecaab8462839b18e422d4077801e00643c1401f803e071403b8113068d01de00f81c5068e0c8400f807700a610cca6a8aed038a09340858111039a05dc02f8339002a0cf434980610d0a30dc492433d8866014c4c5812f06550c860e2807700a6007c21994d515da09340858111039a05dc02f833906424f0c11983cf050a4974342812f13ce0fbc4838b811632119c5a08305186e05142d58ee305623b449b49140867310cc029813706574974142405f802a02ec10e805e8643071400f807700a610cca6a8aed049a07340bb8111238e153c19085530aa250cc8df823302ca0a141b2925d025e54b45a0830514be30dc2d582b1069a26043e7879524150c8612c894a839b04440e289cb003e01d40e2818111e6499203bc053003e10cca0c80770222042c0e681790176014c00f84330505073603b8191825e04b41c1415180ee044ca6a86848167171cb4240778dea007ea6a81c500a6007c0a881370166073403b830100fa17043a5863512da0b646028fb1149e1edc94d882480ef073400f8151026e01dc289819129aa014c190874b0c6a01f43bd895b0d0a4832190c01f02a202cc0e6813700ee144c0c894d5038a014c2e0807d05061d3c48a82a32d1a239490641cd803e054409b894e816705440c8832b003e07140a8813700a601dc980851303225354527824d0642158410f830d13ae30143fa8b9d01660a143a785a5039a0adc50a8be717621ebc5fa40b3803e054409b8077038a) (ReplayFast.packedGroup 6 0xc746dd845908ca120c248842b0852128c0b280350a4614846818d090a2a34345768cf11ce611c42ed8e5f07d2134c72d44a387ca116401e831d03061192248c463090700f418e83e508b211942938523084e4e8467144659b76149c241842708ca2b02241c52108ca2b2222cc459063a0f9401e8dbb156611960b48e3e88b30c742918521003e334c0ab94b08843107c5b643e5863a0f921facc0509450fa61fb876328b10f961f283e71b9a01448df8013001e0f9c1ee8587286a0fa47428eb500a259242078203090613e46fb8ec51c6a1d4475343e987ce01442c394351ad50f96b38805087a7148c290816f0dae143218ec3e500a215fc1e983e91aae0fb409b8e2b0402190c18e43e987a6014432182031bce165491543e59cda0f4e9858050807b014401e8d7b07a64c2c6c743d39b36149c292852107a6367c23f83e51b220f4400089ab0a8a5a0c41343e59b360f4c6cf847f0a4a14841f283e913550f966cd847f07ae36946a5803f07c90f4e6d283d31b22164c1f0932d00a10f4e6cd803d1af6149c29283d107a6352c02083f5104e1d541d58da5009210821fac03d1af60f4c6a58137026601046cd83d1074a014400a85250a42130c2368d971b4a4e8c32a80ed22f215fc9ee8b67293651e42aa80890bad0f4e6cd83d1007a35ec02885250a42116c3f9882b098611b46cb82071b0e227c6d240e58c9e039422c42b580a2160c31f944a82f7172423282b4807b36940bd8d9f1b36120c01e83ed07c2352c2078d90807b366c1e98d8f007a05ec6cf848307ea0f942608d9087eb366c1e98d8f02f6367c24180f90a4a14846a583d7198230c465e43e5a3ce364c08083e51b550f4e0bd8d9f09060144a1b85871a96103c3528d9082f705ec1e98d8e82f705ec2438d9a82f705ec6c7803d07ea352c2488d91098a0fb46d244c59b3613061e88cac8923363c5b983e30a4e14842488dab0202364c34d84170b36345c26c853f0e59124602886ed169e36921fac17b1b1e14942908d9b07ae130c1f4c82b0fce0c5a0bdc0512ce250dc1ee8d4b1b22103c6cd405180a205ec1e9c0df1b4907361e783d707a235ac6ac84170b2636a429440018a4e149429083d10986209c41587550fce00020bdc05102f6363a080c10107e905ee1e9805102f636ac6c586d30a4614840e68cef19ee170c67841cd80a2142c1e9405187a60fa42b8849100a200e4b2684c5039a08ec74643eb8a4e148c6588ce307a2105c73d423b8a420d0467841cd892201441e983e90ae213140e683eb098208ec6df8cad1d2215c426283d707a2356c73c80410993035499a44c1807215c41cb87e71072593c3f58799049239221f5c3d307d212441f580508477148c11d43eb807215c41cb85810fd508ee2698cee80a3132c26484c109220fa40e683d30a0e485c0288dc92c9e20ec3cc824911a901461e983e90922130426481cd0996141c90b852f0a3653143c887551d6208ec73f85270a4a3b141f58d6500a20f541d5451b89220fa428d83d28b031e64a62452f9d2636fc28dd64f0a365312283c35528a23a5a265c4c9039a51440828ea68993132c24884c8899712442608e5b0683149c2928ced0682337a264c52119e1130624883d307d2149c8fc88031072593c0e684c11cce148c2908cef19e2144467b86d31c7d130629391f910061fb4429882b100e1e643b585b90ae21c340c781990e0214942909217048a5314632920b238a177c6e2866d273e1302248c1cd07a6141c24884cb2cbe485c733449187d207341e9852f0922160490b80ed0b4e396ca4d84c9248a19649ee45a78a4e16e48fc87ed10a62afc71f4581892216042448dbb01be59b22c0c5271cc6485c1aa8dc51d222ae4a624491890a12446e280ed0b0200e41c585710a4e169c29f85e5238a3a4426995e30ef517963698e448b4f15c429385230a42340cb358e9123f2201c3b591c528b21b2ca3b4581848e3912297c52f0b0200e4242964d1d4114be90b81050a5e122475045819cc611bc72f45778a4a148467d43b18a4e14941d8452f820a3702283c3d3039a1204245965d242e398a207c5270a4a14841ea80510ece0eaa1f4c17b07d239cc0e6817b0736160476643e9839a05ec1e9857700723aec24284c51d9a3a6c20783e91d11103e1e984850a4a14841e887e3081d0fa629391e7082e35c41eb8cba839b07340bd83e91ce60f9c76643e9839a0f3c1e985270a4a141c29783e707d23a1475a8d6b00a20eac3f987f1105620048fc8e970b4e11e42378481261e3a9c8cc8ec48b4f3ad429285212cda130a297c507079e149c2928e571cda0fb46ab805107561fdc3cc802f0ebe38fa283c3dd07c239b2264c4172cd649a4a4d41cd839a0f3c1e985772cb6149c291852108f212142658e9109a6338c2138d0288f314841fe842719e10ff62938cde839b0f3c1e980392ca605ec75588b70fc21d540e68e7b07c23a9a0e6c45b1d4e0fb46ae417b87a605ec0e684c908f2141c31f83cf0a5e1efc6c385250a4205fc1b78d9b0bea3604242869f0b9213046c988270fda0ff2297c5270a4210d42158d170a1712146cd450782f60734283850b0b9225ea285c5270a4210a42198ce48a0f0f4c26484790aee07341e7965b00723904283840f0fd61e64124450787a6132423c84851d2113262c281cd02f6)) (q (ReplayFast.packedGroup 6 0x1bb40ca8dd1048e0682072c00301ca00f20d0c035007a000c01c85271b7e57bc6e84195800e00d4001803d0a4e148c04b8ce3084e32c41c6819502d236fc8e28dd0832b149c72991c51c81001e2918521000e340a072c169090e391206ec035000600f46df8dd10ae6596a003c0dd0a4e14846728007085610a45208d0901ca134c290852519f6149c67283b30df22e7c60f87af1a150396292852119f6149c67283b32955001e2908cb3000e00d401e8cf11a1612f46e281691c89001e003852115910376003803d0a422b2406e80e502d63922072c03506f2000a06ec035007a05a40b78dc881af00f438681692655015e01a80031b9a121c75a4007806a060c2318051000e1bb402b8051000e118c01a80d70dda34fc22240d78dda160c31d860f1715001e231852108fa055c2bb8cf1000e108401a80031b7a121c73e4007800e000c2908cb3006a0f4475a864301b900de322872c800f148c2908d0308c610a41e784f102ca0144332870d0e0e14942908515000e33ec6848d0d0766392c01e80030072149c2928573116e176cb2d87e10aae00dc73c40078a2a118c21483cf09e2059401a803d000600e429385250a42105c26980d70ae622dc92387e104661d542ab8007075636f4b228e7a81af00d4001838b00a2199438687070e0214846e896771a5e188c69940b5890e3a4202bc42b08522bb201ac051006a195494780e50526035c293852119ca33c402b9339016a4ca464c81a70352068421281950936173a0d0c655251e1c8c20e84a8832b06a4293852119ca10941d98cb31a1612f472240b58526148407280d700ae4ce46278cf101f201443328707032a063c3808d0d056a014401a8655052614844c8852719ca03b494780e502ae02d202bc051006a195494780ed0526149c2908ce51322039426b80570a3e02d65b681111109015e01a80e509aa135c14985211322149c67280ed00a2195494780d7007a1bb43748c992b8a1cb4150849f084a296405a91a90342015c75988a5133a2d649df889c806b039414980d701f200f402885210aee33c419183390dda1b8c27781a70a42149c67284a51a160ecc01a8cb2867303e406b829301ca148467883230a4e33942bb94b50a3e1b0c19c4323a6be148462780510cca1c1c0ca818f0e0253042748d0d056b120c56440e58526148c2908d290526148429185251a760144a168d430a4e346c06b803d29560ecc8d48cd3097a3a447508e1d07ee472c07242938a4e148c1498ce30526007c0e880f900a219943838527032a063c38089a91582337c67586750f120cdc5ed8c49059e59e2149c293084e035c00f81d100a226a415a95c5064603b43428127086e005416881150ac62ee41e0815a86470054a5592710d0a0f0438d811514990ad607c80510cca1c1c0ca818f0e0214949d18ced2cf634049af8c4d0f110a4e213842d03a2035c01e8051285a1f0493887130a8618842918cef1962341401ac4bd0069035e19182b501ae105c216842700a21994386870b0e021494a0a8ced195e33f467f84bd1a46529206bc2b501ae0f4c07c805106820b441ff85c3278659e4232849105265462248c0f901ae0ad41ff85c327860f4cb3c846506465052232c0510cca1c1c2938195031e1c042928d1515a234642418c5687ff149c291839914e209345b14341856a0c8c1a080508777007c9254341a5521a1215ac521056a149c67242b5882e106c001838b00a20ad4a1684e107fe14844c8857700a24f744a181b50afe18741478cb2856b105ca55857681af01442e483410b06035c32a928f285a137c00a81b517924f7206bc0510b920d0419180d7056a10a41dd85888683160c373863b0be10ad6028832301ae10641a085770b92160c15a86e107d7005451040d78b92160c06b854c86831724028858300060e2c216842f2cfe162404580150e8e1b845b7856d1266238a191c3d300a25274191841908ca109c216834109221bb42e4967e8683014429f8953007a0d047508e1d01ca207475a8799126a4ef21a0c0030a7e01441a0846d07d614445f58ea689230144191841908ca14fc4a98417293a000c01e8e891d563b3475d93bd08da0f4415689051ca51196292852119f60c8c20b8051293a52aa191c0f907a60144a4e832329561192191c46509b236a423185410a7e0c8c36795e309410c8e0288da923b6136419186650e0e149c0ca818f0e02144c2888cdf158231246758483866e1e22232c5270a4a33821e9d1a900a100de003964a806b3a4422c8eba8007000c01a8051079e59c2001c035079e00f402880371cda15fc32189111bce000c72d83f70ffe1d5c1d892b91cad000e7338051079e1c340c781990e0238fc0b7817b1ce60f4c12386d7107620e43b5885700064e7c2f043e58b2a4b7a01bc051006e39cc31080370c7e39ca01bc3e5006d0fa649e85ac87cb190c7364037806a00f401b83e51aae0f3c8f943e5879e39b41f284591cb50f966d484d90876398c2a0853f07aa24f42948e56806f014c01a83cf088a00f41f283e9006e38fa22cc52723f21fb442988070ed61c340c781990e0215d41228c65273e48221f4c5110a7e014420c8beb1cd900de2938e5b23f2201c3cc8247006e15d40f383e9069247121f2ce63006a148c67784bd1a090c763768aec806b0f94731803d07ca) (q (ReplayFast.packedGroup 6 0x1ebc5444421956610ac210967d159110ae215830114f607744d7442b959609ac2d78a5b0856296c029930d1362580c567442180a6277c21c8acb08420bf453d4439838209cc3b68a6a88434c34567873b00a6277c25f9405108a219491392cd075f26bc535419b959a2a9c17f842082b701d49748acd02b610cc564827314d648c421c8a8905ee07acb02904482b701d40ad83e310b5056e5658acd00d22a240ad82f714d629740f5879b0411056e0e7815b15962b3402989df00d20bdc0cd845111462b220cdc35b1596014c4ef88d300d20f3c0938493084e231c5608acd0d1a180c39c8785093209ac0cd818910c621a452d879d0f8e203c1049509297e4cbc1d781ef03c219342df878c82b7014c4ef807500f2005405180ab16ce2b040ad83b31afd114656681cf00a6277c03a807900d200542789499159207042288acb0f0a2b041d9885b1512475453580bf0df24c745b3815b07311146974827914b609cc9a88a6b08722a240f58f71048a18fc824443984f210de52d83010857077453d44218e7a014c4ef81bf06e21f6c90d834d15925814a02434d80a6277c210842d08662b04559842b00de0d32215c2f51511108617f84212a3201a4565805313be0d342158ac088432b2c02989df05d61084215c427156616f425e8ac28843014c4ef8acb05d6267c3ec8865081f126456043fd84360a1a1a6c0ab11fe2b32192cac908662aca18dca9718ba33fc2568d0a84930924029824b213215aa124c24b249107ee0299099050d076e0ed92931e72121c7a441db9de23bdc2368ef4802f005c94d81db261a3ec416d41db839e005c09f81af243e4a6c2ad81a7262a09cc56d826b04b2076c29581dd16d1076e29c8a6917ce0ddc18d8db52712125c8d9401780b2076c00b842107f9005e02c804123ee04dc09681cf00a6005400b840f0699076e02c8041039e00544e7805903ee01640208137039e00540ed825f1529076e0208021023204dc0ed930d064a4a6a0edc059008247dc09b812d039e014c00a8b4b01d6076c1998bf313164c34a5c922d12521c4c38884ed08ce13dc25381fb07fe0a0c5b4824f22fa459488f8fb9211e4f84124442180b2097c0fb440f93160a641ffc15904990ff6020801515ca250c986815b0a390fde01c85730f2e1e4c3b487e923fa251c43c85051d9103460298015024e48d4938813f00b647c406843f596062f642ed8bd687e7138c36c43e592da0b621e9d319193d0f1e31a872c878b3ba41218ee08763015421243ab99461aa21d0c7950a961d6a018c0312c1d0e363688b0e86fb277c3798a4086f327a45858aef038212fc93c86d8868330fc342433981ee229a191d2d305050ad62b2854684e32c44138422984b608a2155c657055619fc15291a9129d0aae6c18a4f1152260c32b8d830556004c00d82dc852710741e242818dc21b9c10c872d11be0a042c1861685031b8410c88df29aa014c0ac844484331bb4a7d82188477014c4a042198ca2160c34341fd849e086434441cd825e1dba000c0010e1d068600083f2833700048eb419980021e2a0cac0010335063e000875c82f700044264101964e2bca072c67d0cfe184a06bc1c5131610e205ac6e30e59018603081fc80af37846cc8a8d1552406a028c8bf0326212201ec9b9078d00d6595855d0501002622382e0800f15fc4a9856c8007073ca084001807a000c01a8101016a00040038dc508f6590440a88191d6a1d5c3f3845b076249bc6b08def1d760fb41f240078002040405a803d000600e429385230a4a11b41e8800708a61144004854911720eaa003c003020202d41e8800108da00f401c85270a4a205440c87570fce533c1be4001820202d402880570002001c2a080e5006a000c6e08ea1090e103c1e88d5d1d4e0fb42bf80d68203015c00080070a8214fc01a80030716105c6d484d9009e202c1468b78816b39f405a8e8481cb134c3678474816b000c01a8dbd090e02d400380510afe039406bc523197e001c000805700a2149428884d312ee0fd465e40b580ae00040038541006a000c1e781cd14c236f4243823a800300d406b8dc5020202d402b800300a237340bd8dd10ae6063c0008dbc831f015c20b818e81af001c0c7842d085e035a0c7c0b507f9035e080800700ae10fc20b9415000e52641d080350a4a1f0467e93a101ae2b12080c0b508f1039629380dd884e337a05ac00301ba123405a8eb081bb02d401a8dc4816b00d4072800280af00d4001805701ba02d4072c48708fe372205ac03d016a0fdc3f687e1292e000a05ac057006a000c01e85230a423a4c6df80b502d6142441c87e7292d03767488057007a0fdc4018839006a000c01e8eb11b8a12342af405781ca015c74880070a2214fc75a8643007a000c1fb87ed0fc200e4028857f17d6575475d8459116d015e00380e50a2214fc278800300a2063c080848700ae15fc3218beb2baa00f401a8dd108b20372080c03d0006001c01c80510cca1c3438385270202337c67b8e4b085a33ca0c7c00701ca144401a93a109e2000c01e80510cca1c1c293818f03321c046df80b51586337c67b8169084e10bc36e8cad147a22341eb92fe82a3075409f40e581ca148c67740e5800e014429180e502a22b1a05ac035000602d46df40e582ca147401a800301ca0de401e80510d96) (ReplayFast.packedGroup 6 0x3a6029856b0226014c84c89c50ca603a22a2c54306d3014c1b445438e321bf413985af095914be00f81aa804f042c0888015110a009c57c45298c22265207bc0f705b109f60e083a884cf09f413345218486580218bc46d062d0fde11f83f6877b17b41de412b82561982149c1a716e903c607885208453165c1494089811208a2018c03f0061035606a95ba862706a418944c584ea1312293c5d10ad914968d38a0e847b196c9c7409f847a027a05ec0bd036d023e0d4808e84cf099c5d54313833a0c4a291c1691855148624e8e132b51146e04b8a430bb6291a28cc71714090c1e2d593df060d145646893e30326233c420447988f24992289c25d045e1ae4396450d8c7e0aaa27bc00109ee302c67b450b90d2470a053c3ed070501b603680a728190aae9f882ab210d142628493f908661772284c0df27f2411c9898383063609bc96244b5a61605021e2cb5d16b22d5425a88f084830f1412282411e69136620b843b1b5213642a0853f009e2de2283c463090e066a282c8cd1f7513f679d8bfd1e8113e63648399049913de28284fd19dd13be05691fe89db11548d4928c81c7038c274c21b0499138e86f846289bf383c80540078c66001a269c0d500f9119e4aa84668997555c49c44c58c22183caab4249898a09247c344c592623df411a8f8e89872d6c13a89ee89832df4a9444ad9f0a26f214cc05305310e5e8ed85d5134100b609b93f9005a2f0446a91212216121c656402d826e235406a91f102fe4fe459795bb2242442cb0f912d1f4200b424383970fc21f943f691fd095a187c88a96010e4d12b606a843f081a47e488a417fa7f240d406a863f0f7e022c141817f14ee10fc98f841f0df1129e89482451f3d128e16c830286af0b6c1ab44a1931609321abcdb506ad109646a82bd213901ce39180730849127e029925d1252111224dd1e9092f090c7e3449191aa090c81243b180b60ec2246c5e72591120e02984830e4209ac8de929a89071d2424685510b8a12446ce8dfd09051246390826b07051236390826b0bea1614241925d0881120e3df843e88173bf417590812d26081c77e82eb210220a479b82bf11923cac79a840b048a3b82205cf351e6e102c2428f2e8817102c3cb87e924de3b8223ecefd203e3c6a18bc3d125324c0c18b423184d608c41ff447980ea01e40ae43e9825e04d41af41b187d206c419643e987d206c4316847908f7014c93a8f9488f31bb431f868301d10fa631c83e8885f287c4438aaa87d30c7437586e507d106c637586e5079e06c41f4c57d07d106c621783cf08c606c49a78f64836317b40d586e50dda1bac40587bd0a8206c434c8dd908f106c62f686eb0dca25d453f841d036111e64e98142885f0f3c37586e50dda11e4a6a934f02fe49ec2e3880b12ea0e0c93d83cf1bb2548424d8f95085e4cfc13644798c7e0f3c0d5446388c643c223ac2c10335118e23181a51e41119603e892088c701a477f90f10b2a1d64493445b8c7e0d649a744598fbe2bec2028a8f1c1206da01ec41f0079114e347892a81eb03d4ab544518546197c15344398e722142004c2ad001110de5ff82d8886b0b041618306885708e49ad43598b220f741ac83af00a62242210c2ad1161104e49e880b07dd0c76029831c881f4d7c24d91f4875f10d40ac863f050e526418ec31d01d10b7662882dc869b0af4a32434596ea055c28c43258152033c98c841285eb0a1c10f828485bb28bc1798a18817302e416e42199cd237aa0cdcff10336037c7f5419b85ea0c947f982191dda3d8c7f8863703363fb41eb8abb041e3e5c9d74325864a3bb40d28ff0864b0d141c58324868b0f5c7f6419b848a066c7f943259ec609147f593690406083c7f896931f990bd61a282378306000210ccff1043218e41f687b084333fc406a81590ced066e11b82491fb100a69cc82190051056e37186e90e5902de13c8b58801b4ac467a4001816e09d44ef815b159207045668001001a0284562415b82b602dc13a89df159a0034562868f08662acc037892b154e09cc535819b0ad22b020cdc42d016d056e05b800d158a2b3425b84b5064902de0068ac5159a02dc5668acb00020034562868f1d5221f443f887b24361f74432815b154e014c4ef843915921084213840e82b700044cf88fa816f12c45614001816e2b2c5488aa7001a2b14566805313be0bf453d930d159e000456484b51ce210ac1d740b795222a9c1758928801b2a240068ab3159a014c4ef80b702b62a9c139835d00de0bdc5358ac903d610b41048ac10f3648f4b04415b801a2acc566834d05ea1f3456440b7801a2b343488ab308422a9c1a682f52a622b22006c19b001a056c0e78279086e48d2006c4511592014c4ef8acd11a62b2c093815b039e48d409e8a8905d60c048ea8a7b14d6003456083b3017e1be4a558b67016e17bc27083ef17021022228ca89159a066c2198acb0e72109c5608691024e056c97d849905ee0c044318a7b158621dc33986a2887312d4af44129851259e2000cacd0c3e10842138ac10c0622d453d82fd0932218c432812910ee1b340008a888253187c3a78acd0842109c95384f1158222d453d866d10d22184407886d297e4cbc93983a507e21ac43578a99158e59e4094935e88572b2c56495e9108a219496644219596014c21089df14d6))))) (q (q (q (ReplayFast.packedGroup 6 0xfe085803b06020bac029803f00da01bc508406d80a6007c0378a2d0e76027443e921b020e14da01fc10b00760c041758027003e071401f8c0d0d2201b4104879b0f3e1f1443d95f50d4e0eac14486652bb6021a036c301003e00fc6068c3900a6009c0e281e900da0a54527882502560442036c01f007e0c04606896b00da044c1e7867703de07a40ef803b03c20f3c156802702ca04ec2d985cb0f1e1dfc07f84908277014c11791f111e1044601d83cf022104ae5ff85610f6d044e00f803f0602303461c803b079e009c0e28647052e293c5ff81118cee42ea036c30100a607a441281a9004e52c201fc10b00760c0417580530e76044450e8a11115a1a440d9809d2a7227e443e88730312486c3e887c52a120ba40c383db07b201b414b81e903de13c42bd803f074a4b4c51483a71456049c089919f1049044e01d83cf055a009c0e28165131608bc76789d70ef203fc80e411186ba3022085c03b0602007c64382eb2be6342a01dc30105d6042c088803b097212fc1808c9305d6225c083c4f1014b009c0c1403b803e342c00f84bd0076323a036c295023a542201dc4bd004e0714034805326020ab400f81650e7a292c4d68c2718b623fc0368327262e064c0cb80a5061e235414a803b020d04461e78027003e0714a08818482170f3c00f903282031ebc1358b8481d31b4c1a94065804e1bd403240d7a0120b0488540b5865202d2069c02712bd022e32b8bfe80cb09e4297402989fe009e02981110052009c13c806502b255ec045849e80cb014c00a810b022201944428029004e09e400f844080cb00a4013826b0052093402980150222035c3d5815702a605dc0328113004e034c9ef802904f2007cade910f270a15845c093bf24b6040409b83750a4a2e641e080e88203464c46b8ca681af0194089802701a64f7c00f8943125a2db499b8685232614ac77f40d38052009c0858111038a093413583b72402035a013c1c501a6009c14e812b04b20402095c05300520ffc297829d0052009c06981c504de0406a11938c80cf014c266402780ce009c00f8053020219ec1424101804e208c01440678052009c02fc05307fd009e014810b0222007c0e28053002a019c02f81a70f5609bc0808075004e1102080c0670052014c00f80f584de1112033c1c501a604040328113003e014c55b81810ac20bd42e9815701ea40ac0fa812b05d604dc292813b07ba019a09dc5d32056275c2c582a9224d04ae08981c501a62adc080805305ea174c81581f500ca15845f6818101ea055c2a8811111de007c8c988d724ca01d48e4836703923b52080c5cb156d034e029802901a6056400f841081af017c5ba40d382ee042c0148111038a093402f8b7502260c0c00a810b022205dc0e28029049a034c11285fb036e221402f853281a7014c0148113021607140bb8111049a017c1428065003e30444b4892d16da14d406986851dfe322c295406786ce095a032c11300ce0c0c03240bd8662586a033c10b0222055403280670052088c089801f038a09e427d8221017a0c5409d8830817b00544968885026e0c7c5fd958506ea2e1a032c067005205540858111038a0194916919d0aa9023e029844080cf00a40aa810b0222044c0e280bb2bda22543608ada80cb00a402982850c7e09340148155021604440e282210aa900a6085811103220194014898301761512014c191038a042c0888029036e02ec0328544805300a408980bd0d0a01944e2815702ee023c0c8810b0222007c9ef919311ae0404538806701ae2e04121918482032c741c640bd82ae05dc01480650226007c19a80671602535c866406782ae05dc0148065011e0644089810b0222007c53880d70ac207d421088d7094d00a6032808f0322044c0858111003e07140298015266e09fc14380bb0ede18441558745036e05e400c81570dee1bbc0148c450a2620945388059210204045184065811e0a74033806502aa13b2032c29d06ea071403391e5026e023c0c881130216044400f8015017a2be40bc856f2c1a1bbc014954d0a7231144f0927101ae29c41e28065122e0a3c5a28b4716422d245a68ccf168502f614e811327be0dd40e28067026e023c0858111003e00540d480bb16ea1b7c30f808902ca29c458280bd277e14e49858ee3000e297c4c084d12c3e086205ecf0d1f4a1cac2d1903280cf0a741ba8137011e0644089810b022203e40e2868500ce06a405d8b750dbe02f42288a7109f6130418389250256190c395412b95fe159c47a40bd835209945c380bc80cf0a74089868506ea023c0c8810b003e0714496893b02f2055c9ef806726220d14538826129ae13043bd894d22fa4b6c2954067925a055c0c8817902261a1409b808f003e019c53894d7098222ba033c13703220444029801515f2019c14e81c5127624b40ab815306ea042c00f80d712e24b942b085d304e61dec5cc8d6301d304ac221408f811e064408581110b96035a047c1910216044400a80e90e320dd422682810c7e1b7c05d81cd125a05e401481750b8a2654032808f0905113607487190a86044c27d83750216114409b80f9038a194ca2b84c1164a0c1c2268273068a1cac492884f09a1113608986530322042c08886df192a02ec496817901ea11341b340e980a603a43924545853209fa2a1c5450a86) (ReplayFast.packedGroup 6 0x46e6788cf500a628f40df890929261f6c90d873d06ca046c67982870702044418592f30b22337c332831b09e24b0c9e8411b983633c467a8053147a06fc48494930fa648f43ed877506ca10a466f811b280e582476a8069173a13c405c826f04d902e6013817c80eb01d403c80b8823728f49308cde8233009cb43403da496251408c80ed0079032631f80bd004e09e40298137060202cc3a680c90236048c14e91a91bd229c452d82730c3e0a0434292d9032e370c590419794e2296c6a992af065e0ac452f84d111e22cb422e85bb097a3652091c273060207e40e4930482370aac1808279017a014c0648a71026e02cc139874d02360c0413980bd004e492c0fb411b85021cac31a8210819302f40138279039e04bc18081cd04e60fa44b885610ba61a2c18f81a9128902f605e80b3039e014c06489a5024601f409e40c9819202cc33b82b681930c045f3822d017a1994059827305d6014c0648a03175a2e0c34880a903d6046c351887310ea48f43e2886d1112094c1728705041608d4106823905122eec36d92d917b1046e18080b301922eb41398b8303d62f9c3488053140608b405e82790e9a073c17586ff070a046c0908bd3277e12ac138835f056903261808be7045a02f433281cd016609cc17580530192065c35384bd1411065e029830113fe09cc4fb81eb17ce1a4411680bd0e9a073c175887310fe48f43e287a11c62500c1748209140e282c0cb80690c1e094c1a0820b095609c40e940c997ce19940378255019208243cf887b0d461a4412b40c984aa2f9c3328b8500de02a40f5825710fa1dd40648a73003e09f45da425780a6504c3518bb30d1a000c99a93dc84ab2f9c3328255170a07ac5d742558dfe01bc104879b0f3e48f443d88890d4e12f45ce422d817a1994059827304f20c041758053045a2f9c4f48aef0ace2bf412a82090d221e6c3cf923d10f6222437f86a2845b02f4116825704f20734059874d039e014c89a863512a62454abb89a9024e000c18693350949095e1398301039e014c4d29263085a555a116c0bd06021a14029830104f202cc15080bd039e08b44ea8257035e118212bc279016608b44ea805306020a8405e82730e9a073c12b891b226908b6029830104f202cc15080bd000601f44d29033226902f605e830104f202cc02982a5017a0c0413c80b304e61d340e78053052a0a5c8f8822c852f2c449a994110a5a00243198d1e852b02f418080b304e61d340e786310c720a5409e935328220a4c004852d11e10a56059827900a60a5a05ec2790166014c05e8295052f47c414b4295817a0aac13c863f1a3d02f600f830104f202cc139874d039e014c52d829505520b846e580bd055702cc33b42a98ace0954775928b25950a5600f830104f2073405982730e9a073c029896f129206a433b86350012159c09d8f76839b02cc13982790e9a0c040e7805300220a5409b8297039a0a9421686352a86002458242a5854240cc1fd42a1938e2f9a0e6c74d0602073414ec6330861073600989a500a60c0413c80b3002209cc00781f7052a04dc14b8539039a550c1e48c01053a44d4abb840320650a765f38b071606159c25e9064839b014c2169033226a073214bc2730c7e08b6538822d13ae126a14ac273016609e414a863f052e29c41f489d71a3d0a5e0598273001e07dc14a812f04f21d340e780530cee18d44789577206610b421e9543137224b41509178852b02cc180874d0026011c0298279052a18d45c389e105c10a560238273001e07dc008863f28a20a047b68a708503159c12a8f0084e318c41808015122a14e42f541cd97ce09541bc8b02816707341b481cd004e09cc18081cf00a602cc022842915a502ce13981cd004e0c0492581f704f202cc219874d0c3e190c21483ef074a009c0008271277e0fa453884c316ba2d4c5ac8b5115ee02a40e08501101909c67bd9131133630dc457425792e218341af41cd816610cc1398279039e190c31f803f282207dc68f83c4816704dc09880b300f204c409b8279086609cc18081cf00a60734342851f13360a0413882571bc209b47e28fc31f3e090c26042578d0a47048e391870aa213041af8a70839b01e409881370602095c14081cf0e9a09e4139843300ea01e489893bf06be29c40ec81cd160a44d45ac84bb16a50a061d18a6284af0c045f3827904ad0726139874d039e25bc14981c91651095e0ee8b5c806f014c22289c1006d089600f8000844713a4056422197021ed418d41f5804e24820e6c1cd130907be281851483c301044cb41df8f5201d4099812d094241e20e6c2a3098a28920e4c0272d0906ce2e98318831324dc78f4187804e014c2324181830219dc8c4418187da46220bcc575231105de5ab82a482eb081c773415981d6009c08c4155802a11e209dc519000104aea9d8b528227132c233411185fe264c1b887092ce9042e27892a8810f009c37a4077a63a1b7a036c9c309f900fe00a807680770c04175801f00a600ec01f806d010e27c44f98fad13d5021eaf98b77154a2c6a036c9ed16260ed459d403f807e009c4a7403f80760bac00f8053021600fc39e806d010e1f5c43b95f3003a285a043d21906d60c9c511406d807e042c01d82eb003e2a940df94930fa61f2c3ed87752be6300c193806f125623fc06587032679)) (q (ReplayFast.packedGroup 6 0x5b446a8fa102fe433c08d912d0a4201348858f33007215cc1bd808311320fdc897920b2352448495790ab08fe113c01987a301ea1f8211bc17f219e05b409b88d482db13c407c816c809b0134985912f22424fe40bf90cf2c364c3c00e854f0aa61204237805d224e446c95184d7125901367d093f91e6600bc0bf90cf023644b472688d5046e44541bf80850b721484154912f058e20f457a8e0f26821e443cb80c7018a1fb402687692c720fe4a2c814d0c06065428542a982fe433c0b688d527f23ccc8df800f0026007489084710406446c3a89052846f05b446a835522364484238801c82db05b446a417f8556442c11b817f11aa0af429082a928c908de155910b02fe23548908487225a12bc256834c82db05b411b42aba7f241fa0eec3cf103607c20bfd07f00820aac8fb805902fe0772155c2ab03bb0bac0ee823327f2010406a8bc1004e442c9b482ad055e0ccc85541dda7f2010406a8bc12216126c0ee42aba2424fe4885863f063a1644893847f055507760ee936885d327bc1268259050a087c8b942e585ca433c08d88d527f2442c24d953c85cb0bac332835685bb0b5461e42bfa7f229e2155c2ab026e07760ee82ad219e0afc580912f21321a12155d465095a126c08d931120690aa62439120854b0ab49b4823326223f2a13acd0b04ea2902150c1c1276e498214ec63f0c86126a13acba711fd034614e93f901a2190c93d82a104de09d4219842d24ba01a465b8a3318d61cf447f8af101522e5a115ca33195631ac5ca8aa30c1608aa150c1a504ea10cc00f93f924ba03441508c170a0a163c542809705b9034621981d1085a38bca6c859b01a10a8693d847a853b497464b40db86ea0c045c3404d809a036c3a94297802a17ea14acb3f16662d744e68b58852327bc0378b3e851309646d8428385262fe40db42818d621c7a138c5111181083621282bb08e905e62bc8178803700840088995043a0a1a001c27704e23f441408003251609641dc4003963e1fd494594c704c2006c5c98003041909de1388fd104ee167c94d427784e209dc7e84281a4222b7c6a4427780b236743fa805728464a6c12f855b106e135c600427183d2080c1388277050206948a8428183d2080c13b8281034a4022140c489034a484213bcf3b2c62417a138c20315be484432193f715be4d62100c2011e09095e01c8c0e84ab0f3c26c828e846b147c11a42398312007211ac99b2c4d08b68a982450b19088e12c8ae2808b01140ac42218aea079a10fc37306ea372a0fec0ad11a9075e0eb871e830f16bc93d417582ea3e52099c041026e014c8fb8059030e4c3414388e3030e014c09b804123ee016498681fd050e0a140998949035201f4abf899505aa086c4498747088907f60298041266a061c099807d23ee01640138b4b261a0a1c0fe86e3050a220c1108511088907f62d7867f0cfa4c340298015050a07f44ca824b043e4e642d08b08844301f44a491f102c50836533830309c500c601881e683df097417d41d38baa1852081c0bf0bd1001e33b81d3000e4c3408141d383a6014c00a857f123a043408a96930c8607bc2d48287050a164c0ef80bb043a2b9a0f7c0530afe190cabe88a083a718f40c1c57f0c86074c32185af0c86241c9de82d103060fb49a941838c86014c48393bd06020a1c142857f259255f4134821b04660b440c182ad079e0f9c277857f0c8616a47d885932552005411041ed8e964a9a003c015000d074e48388cb0d01001e2bf8fb1180a001c2d441cd837e06ec4f241c9896a3c7476f8383046607241e79369055a15fc78d83ad27de3c3a0e4c0df11b106b634a836701da015a0d1d24b298d065e1f2830282fb0bac069412b8df61c143144123849a0a0a08dc0530256046c1de83c30c7e4b9c091843f237a0a0c3f781ad06de29b2095d2490c7e0d42091c3af023718fc029844506b2298a083c0c904fd03d60358290800f190400340cd87fa4c7200ec0cd18fa00745a980f5060205f207ac0b300a6033463e890f016632b40298a3d019a31f4139925d173a33c405481c1075233d206ec0c924b9033648480b3195a00740298a3d00de2d4c67a873d0f9a0a6c1128cf0804748a43d3401d819a31f40598053147a007407a80b3195a01bc5ce853b0046306a00ecc1b00a628f40668c7d016632b448481bf19ea524c3ed877505c6337c03787d710ee1cf455a81e903a2007c1198987003a07ac25b8b9d085a33b498e8cf30b5e049c12581ed1332088ca32910a819b02cc656827704f209ac51e8cf3173a01bc0328001037239d460d40b399ea033467880dd18fa014c51e80b319ee046c139826b19e62d4c09581ef2636041c000411b816633dc0668cf10e76037463e805302361d3413c8b53024616940bec1dd17b9048e5a98cf719e228f40f7800082372e740298cf119e60a0c9bb806527c60002059c0dd18fa014c059827904d62b5a059c0dd18fa073c029811b050602cc1bb411b81ba31f49868bdd05fa1d240298a3d019a33c40e081cf04e6068c22080a1017e33b45b383b329561be42708b8e819b037463e8053147a10cc00f8cf30002109c0dc8cdf0156180c67a94a5023621a45ce877504d609b4066411b80a628f43d78c1a81bb014c51e8909023610cc67994f301b9046e08d890906ca3b5427880a51335) (q (ReplayFast.packedGroup 6 0x6ac0548b910572000416ec03701a50ae647c809704de2cca153c8f90db2211443286cb12c63214a5286252b6e17fc300866f0cce1acc872419991f2109c63d80ab003e00040e889a9190205342198c85162a321c604849906b6048443281988547321439c8c868527186c47540b99cc2552438484e480eb009c462807501710a2e98e88ea85134484243910a8397072c5e0805b255d0a060c193f70281092e0ce81a7035204fc4b4926483970f3c0e58bc0817b143405e423f866e0a02081c61b0205086635e88828393060c0e44209833e0a4a0f0c06124b506060c08f5e8363046c0d841c5855a00d20cbc2331a3d038e071834a82af172422c4153847e086205ec37908ad029654e805680e715fc465403b8aea482c1d09340806f036401b803b004e52c40ab801f06f222a452781c526024ff421d860f014a13c405e82eb0c86424c5388d1f0c8a4a0414482e707be00b40cb8e1b253a090c8054037804e52c40a98157003e0de406c88a9149e0714980843b055a187c119824d04de13e49c280f3240200dc16c85b300e659c475c84df0039076e32283c681df06f40dc82b881d7045402340a7862e287c0ed835e80c30e041bc403580c2164401a811b014d018627a80350c7e0ebc2d7403583f6046c24f80350c7e23aa01ac0eb00c2046c8c984af03f600d427a83810c7e03bc65a8bc50be60bec0df80692bee1f5c3ed879d0eea49845e7931d03d20822077c11b03f600d427a845b01de49ec48f81e101a903be0fd84f50702299a01ac11b070607ec075845b0516046c030823304d6092c771919305ba079c3cb87e901de0cb401a40ef90d6299c23190dd193a3c92075c6850a2e0de2030c37901de03ac153855b0236074403040ef81d60a8c1bc863f075e0e0447580cd1009018694d926500c103ae07580ef071a046c95a84f4871b03bc07585910c7e046c09f8141039e534a1c0c11b24b90dfe1d98b9886fb00045ae809704c50de631f81fb03550d6631f948283f718fc1ac85910c7e046c0fd40b7816e320a17ec5232069085e17e94a50e123a7a0ffc473009e0fba0edc1bf03fd05260ed820316d5014e0298148802b005410b407f80a601fa13ac05304e90a4602982908457014c115401b80a6006a0e6c0530399077e00a81de819b014c066412380a6048a089c05302250dde00a852686df0054584436b802a2b9a1b4c0530a350d7e029842e8463014c118432b80a60caa09dc05302750bd602982f48647014c191432180a60c82072c01501c90d760298b6484db014c136415d802a05721acc05315d90d5e029882486a7014c21e4351802a12ca060c05301810d36029837c81270054049434580a611aa0dac01503690d060298390866b014c759433380a64d920afc01502bd0cbe029882e864f014c4ed431f802a31a218ec05323e10c6600a8fae862f014c443430f80a62522185c0150e690c260299542860f014c50442fb80a6280a015c01500550ba602989f485cb014c4f442b980a627c2157c05313f90aae02989fa8553014c52442a580a628ca143c05314750a160298a128507014c520426380a6291212bc053147d09060298a04846f014c4ec422380a6286a100c05314a507fe02989e283eb014c52841f180a6290a0eec05313dd063e0298a4682ff411c003904b04023ca20b6d01d20120f4480740ed81da07d20a7c033029e19dc1f38f2b079e046c0c182411e6e54f49b488d505722c64788414f88163c6a0a4c25906120a141b9837504c6166414140fb829e25f421b40f5a8225252070c63f0d7a40aa06cc0c9060502ce0648928812b0d9460b4085803e32b41b28c17196e32bc0df83710fb61fec31f84b127fe1994433908715aa31044458cb080ff32e465b8a33195e32b4258866a80fb195c02995af00fa2fea035c053023618fc95b8286809b00742808000806700740bf90cf010603d47998fa1023644b4290804d221600e42b9803300de01ac2279369054a1f843f580950ed6251c2ab9459210a01fc88a85d504b2101ca3591730002106c0ff8982810703d4b0d4033810603d479996191f4205fc867811b225a1484026910b007202cc019911526fa201a019c0f51e663e840bf90cf023644b4290804d221615cc0599115010a47e4019840d141902ce07a804d00a60774519408381ea3e840bf90cf023644b4290804d221615cc02983cf089e4da43f087eb0fca586c3f6876b23fa02cc0b6911501060ba412b842923b64212041c083224e05fc867811b225a3e84026910b0a420f3c9b4844f0fc21fb43f5876b0fca47f4059816d222a03d4b0d8f3300d602540008947004e52c44548a4f130607148428db3044636a204ac0f51e663e8406380c5055a020c026910b00720dec7268165012a03f43a988d501b2052407d924b0f022efc0c780e1215505b601c8573010a58e4a2c94bb2412477435781b9029a1cca07ac04d221603d446a9121090e02cc0bf90cf023644b4026910b01ea0b94897852111aa44842439465056e014c03e89a481eb05fc09b90ce810705b446a82372c36020c84282592cc60c240f880f5225d07c6026910b1f4205fc867811b225a08dc290961b01064214b3181f1089e1f948fe936904b2014c2d882b90c3e42ac10f828481eb4444026910b23524484855831722364f749d14083846e) (ReplayFast.packedGroup 6 0x4dc012804907de46b409b8025009207ec52f4049809e012401281fb026e060c03382031ea601740c04067830600940fd906720e60176242801c8093165401283cf026e3b8c0fd8183028a013c1c987e106f610cc0e8801f00ba039c496814700ce1b7c2e0810304c2096418080db14e201eca638b17027607745ad8b5100920d6c69e80c70c4a02ac3a98869023a0652033c02503f610cc04e8066809f00940fd8183026e10cc0e8801f1e7e080c82e859500ba039c027809d12262aba04ec26b1505013e36f85c104c20c0406d871d027500f6a3989a12d1206da012c06d0236016c00f8025007a0c042d7921705a200cc056804f0162317a027c28f100a46b40b9403d807a30dc01e804f004a016c90b86850b5e21aa04acbe5048202460808bae807b013c012801f000201b4097811b05d6016c07c81d10d961d1c95488051352485c00e84f1081a025420e8417083e00f4073892d088e00440a381630d7a1cb4346809104822f945f38baf03721ce425e809d11fa21f43c3867702e24b74b0f9532812319dc95782b12176024478a404f80da009408d80f9196a0a9465b804f0cee304c3d78b9504d6126c59f404f979a32dc65a801f00020bac0e8809904f61f5c3ec887710ca035402784f12552085c65c40d58002026413d87d70f862f3465b814b029a310465889a9197204a4164404f8132000465a82a50bf21d04481402580da07b490b84f101920264216874b003e0004175805b01aa0b443218051012a4abc078804f004a02b2028c2a5196e304c655873d15262bc402887d3052248f41379007172903c604a92af04aa18d4056840f004b009428e40d581b201b204ac677051d01b602d8057242e14d202bc5af00ae016c00d9519242e00743428c3710d6304c6578cb7179a12c417890f480af074402d814310aa006c4029519003e1d1c4d492a9242e2514a6f801100ae0754036815b093e0a4a036c01d267e081c03640578b9a1afc204401b822a485c02d951903a2007c42a814324ca0c2c00d81ed25524a9c1a994990e221c5404a846301aa13ac27b8f2321b60f5c02b40d592c203c452c4095a2c2305c04a828f16f603c47d88366812b19e45a781ac8037016c90b853500b6074404a9265242e546400f853f0b5e006c98689a929be03541478c17267e007206acb7f0d7a007405681988037201402d81d1022a0c2c00f95190a3a0354114934503a2016c08a830b24ba006c47540d588021be4195409580b6074408a830b242e02543768358812b14d424f81d102860644126821d11d5016e0e88041061e04dc068812d0082074400f805b254e201406a8133012905ce06688ea812b13240d4809481ab04dc92e40958a3a058426d82e70681016e09b80d10e261d1c3a7805b27ba485c02b8c97030d016e02080d480af026404a807e809f0634213818903a226a402783cb00b6153c00e8fb1073614fc02b405b809e0f2c2ad854f031207444d4839f003a3ec429f81ac809f0624388872f003e000458a81d10132003c00c805b009e0c2c70c814702c20bac07c80ad06e21f6c3c3817309e22bac273921727460b5c00e418d83121d2c40292ab003e07441f183e1031a013c0b080ad2c3506360c683dd03a226a41e6855b003a3ec40d6418d8a7e062600f81d113524a9c00e818d040a0f7411f880b1f621b1c1288188847f0744953818d040a0f741f083e3003a007c0ff828d079a135c932816107760b440c4c0ad031108164a884dd0cd1063600f81d1254e10b421384170d8a4d7c0c641998312485c19e418d815a05ee2d780328133026463f80c318d6321c25b820503a205ec3a389a9003a0634640417b803a026463f80c318d6321c25b868f02f630cc102801f0002322480287312a9608fa0bdc0c318d6081400f8001013231fc0bd8c8103323224643868f096e1cc400e9005264220cc350419982f63204061820503a2026463f8747137600740c6c449064219dc8b7417b81320814138817b190a030c6358205003e000458a88f9131a569c5c895070b8105ee47c80c318d601bc102801f00022c5404c8c7f137610b463d859d02423022061c205084e026463f8c870d1e030c8028205086632144c6801d09621a8443d8865093231ea061c09918fe06641024099803a0634153811b05d6049c10281d118120d6c6438303097a1a446358433084e09f464282a318f601a424c8603133a218c42f817b10ee1ab4061809920090a9e102951900d2321c25e827d18d50a262848534831b3024643818d040a007c0008b15024e074400e88f90d220bdc231827d18d62664144842d18f649843b887f910ee0f6480b86a7074a322433293dd295626a455e8002851331ac2318205003e000458a88f9190a0a8c2d795a70f0a2ba47a88b9118f607a409b80cd203a02b4144427d840a007c0008b1511f210cc2138c850f0a31ea0c6c20511f201a4037951918d60bac2198427190e321463d818d0931081647c83791906070413e82a7085231ec643873b003a2edc15c8d2d108601a443b820518fe04646048c9728fa0d84644866513b90816641827d054e10a463d88f9190e1cec5db8d2d0572210c43b868f040a1f1c6048c9728050ae647c8c830db2321a153cc8722ba321447c8c83003a56dc153900484fb320c47c8c6b190e12fc037827d07e6)))) (q (q (ReplayFast.packedGroup 6 0x219c234901480f710cc0078643085a01ec1474085886600940078c31001a032404c8085054901c600680c901320bac040801f00022c541b887db0eea10cc2168097068601c462f4097810210cc01288d481030034064809905d657cc00680c901320a0c6858aa5183d01c60c782e319d50036006828880bb01b40a0402399ca0a0c68580ab05fe008a006c0d3000202cc04c805d04de003c21480d100d2003404d8275112e22ec1a682a119d50036059809900ba09bc007842901a60344034807101020bfc00640818166034c02e806901a2003c214826f00e213c407080ad0d96000404c8233079e0fb431f861f04ea012c2808ff5071e1f948fe85e121a101c604c8c97112e09d202ec0b3001e10a4068806901360924054400d801a000202ac05d0a12025c214805500bb025c02e8279085a0bac214803700e232cc04c8081000101c604b8429006e105c321805d04f2028421682eb001e010c0c28127095252ac38d967106aa4af44cd807122bd010e04c80012be60a0c037804280bb025c214842d00ba032414a40a1812e10a402e80af167e025c2148643015e105c00782ed012e10b402e82eb014102be04b8429082e106c007863f04de191406c80eb049a45cc4408c29053e40f4a51836a814303248b84097a3b618fc126809700ba02842198b5905d603248b8802d16b9028604b82eb00ba07745a882910156032404c88ff16b9025e05080af012e2d82057c53501a601a48ed863f00020934050843300ba0fc45ac81dd16a203bc192926115ee1dcc13987d901323edc5ae40a1801e0282054cb59013207741508b5081430e0c04bd1db1045017631f8a71046622cc139809700ba476c214823325020e64363842d03b61a340508233006e0d8c053837d2a720cd2050c00f0511025e8ed8429001e08cc175838280bb476c214800f0466190c4c7898080ab14d4007c29d012e017416e8001001e0a7406880550082066c0548099016e09e40de8b5d01422d52054c185013a342c141845319f50276485853c80bb0b74000800f01a201540208069024e026c0cd813f00ba3e540e7804302d6225c04c409b853a025e9ab934680b7141c025402d89760072007c0c905ba000400782eb00d200b4021c0991a160a0c011873d053602a447b8294805b032404c82dd00020bac04040239a1623fc141400f80b60b740648099085a0bac034826f001e008c5a881dd015623fc1be402385ba190c064809900020cfc01182590059008e31f8a86801f0b74175874b254e13c432180c90132000458a8023085a04c409c80550086003c28294d92a422de44dc855b09aa0c32011c00106c62cfc152833f0045016e21680c900d208ac16e800105ba015421683091802190c08386350e96010c020800f0c7e09345fc871b1b3a2de4016850502d205b202ac643016647dc02d843b012e183c04d88810732015432284d3170e59e202ad1f700aa0e7402d843b0992025c04d809d128602bc31f961f00b201a41568c97009649ec0cd850705fa211a04dd1f700aa016404d40af80b610ec8fb8055012e016460080c9013602765868880813718fc126835680b7026c216839d00b60374264809d057e14140b6816900010276034822a81370e7402d91f700aa0344600874b254e18fcb0f80590992134c13785290136027470d80af06c603641568fab1ed24b047da40af8c7e0afc24d850511c205b204ec51102c2301422f409b84de47dc02a80d11802016426985290e964a9c06e805b013614440b080af0059026e8fb8055180229bc25140978c1e0ec2040c2c5003901ee01281d118624f02038cf5707aa45ea033c06104661c62005c1690efa1da400580fe80bb069401c404b8072069402540578dbe02cc13f404b80964372027c3790c7e015c4cb404ba7f200e6792803901be3c7201cc0391e4e012c0d892490466013c7948463090a0714a32404b80723c9c02e92490466012c156804f1e523c8c245946480bb013c7948f23091600e479383790a621b2c76f81f30fce20e4287816f029d013e0e48f24809700e401a8f26807300e4794805d08c500e61c5866502fe3c7476f82450072187c79280071e52053c61d91ae8073176476f8fa91e3a00e47839663029e012c2f092030d963ca40e483871f664da2025cf1d10b21fa486b9516807300e42b9920502a64d34215885302ca0ab407e91d30336473c925824f03ed012652b814e805f012409b82eb004a10cc1f78427074a013c033828703e200bc47c828504c61264019885f048e29740ee826b055500be012843303e2180c017801f00020f3c07c81bb2bee1f6c3c3880f082a064c040804b00e21d843b2809b06d2042c96e4067809e04dc01283ef074a007c219807b012e009400f81370866019a04bc0c50002025c04e8b5b184209ac5d08109200d0276a5f881110121ee442f849916ba308c1359225174501ee00f8001012e0094213843319ce2d4403d80c304d6306467487af173501ee01281370866007c1f7836500cf46b403d961a809f0094219801f026e109c1f783a50092013c033807b029d019e0008067029e091c04e826b018e0a14ab682aa818f031c6738c191cea2e6a063d3d524c20f4c5d0409d96b62d441be878503b901ee4758c55015a086c02f406782ce053a027c025026e0fbc2cf89168093) (q (ReplayFast.packedGroup 6 0xd43a3957f0012007419e84970086244c582409380aa4aa428885410e8e024c03f861b11ca0254a0880b501b9025602a92a90a8214443a3809300fe239406e81a500fe02fc30d8035007a056c4a981d515b604fc181826b0066125c15b8b048127015495485110a821d1c01f80950a72024c14680790146027400e40a38dc60ce40ec822702ba52ac10d8297036e09945ea409d812a024c03492a90a821d1c29c828d006a109c02a851129aa027439180a5132e52ac5c78303014609ac0448a7114b607740dc80cf0eea21a40578b5109322d72052d4d52552144402a80950a8214e41468329013b00d40ad93dd0bfa52548058001013a03f446a81fd048609ac197409d97ce018c5f08bdf08722ef204ad2a9006a14443a381170de21adc00e87f5014a20dc24e88c71861024e954926d0a82504429c80c703fd01563a38055012659c49df85390b0e109c0594093a552150402a93f9027a5044288935312c2007410480df27f2010a02ad2a9006a15043a38055018e0694378941101c101563a392a9006a039c3038093013a1b8c2a094d5012a49741258df50666498c02a81ca812b4aa42a0807d0129027695486e30e8e109c04e8bd481274aa43a38035018a039c303803d0a2215044cb80ed084e01e41f180b7063e236c04940eda5521d1c01a80e70c0e4efc371815f0aa614442a080ed061a52aa076d2a9006a1d1c073860700fe4efc371815f0aa6150420f8adb012b015c03d82b7012a2f9a073c0350a72045c07392e927ba0efc03f40e7806a1d1c29c86f101c3029400e40c5a55214442a0935328222584062853901bb1fd400e40c5a552150409e8125282214449a9896124da07fc91883cb051e03140a4834481b706bc93140d986da407206ac3ed0065034e00e80d3055a01a402581fb079e3e1c9b440d380d2016c020804b08c611b41e7815901da3e4484f83ad219103461198070819b093c03d40c98602127a006c00d02f502560068094818f00341404053801a014a062c00d1969030e00681cc8183003409940bd801a033205bc00d022502ce0068376815f00345ad40a9801a0bd2053c00d07e90286006834680e70034039409d801a575a04dc00d120d025e0068a9e811f00344d3408b801a34da042c00d29a5020600681f480ff00344024077801a343a031c00d17c901460068d1c807b00343768051007a018c28883990d9e09a40914063801a01dc031808f0836105c0d58007007a30041f7835529560c6c478407780ee018c376807f251a0204006808f082e001c01e80850f4a259ca55831a80ff003403b808f0836105c01e86ed00fe020404287a50116067c252831b192e118a042c00d05150206135946b049901fe03b8063275a426403dc00d11d501de00685c1001a023c20d8417007a0144374909906e601ec223847700ed01ee00682cd064611dc96c4075801a08ea031c00d033a069c1cb86ed011e51cc01e841b03a6093402b403d8dd21b8c499805112a6056c01e929b02321a7201ec6e90dc624cc01e836f00ea018c02889530dda056ca5392ad049a01ea031c00d0a82144401e86ed00a2056ca5392c90dd21b8c499836f100a10140ab801100c646fc94d83ee80f7003437686e90dc624cc0288953007a056ca5392ad14e20dbc03a92c9084e59c494d8255167d01d60068c9b011d00f6006803d03561ba402893bf28e61b8c49989530dda01d402f89131c461eea03ac6e90dc64efca398071039e099a038c00d0b8100f69df86e90dc624cc2a095370079014600684192bc61444047404d801a1232021d29711e100de00681aa80470ac42d5400f81823002006c071008601343a592a709e2008c00780251862190c216800d006e032417580990002014401991b7068612dc68040718046003c026802500860744936935318621d2c00680710c8618fc0cb8037019255dc13780fb16520b34b0d8055a51a02b2026c00d004600dc00780710192190c02a843b1516586c02680bd0159013602a800d004610ec5458037001e190c11a4023801a01c4064864305d618fc21484330132008c04381970066029c00080ad068602f46898b5f19d630940c7949304de093405587d3174a082c91e81eb04a5008e034800d01920264219842905d6008c44b84f100ea0132038c0d90019010e02184330101010e03880f9001a032404c82eb001e00dc0008b15013a010c71483710fae1f5443b886d00f630c403f800f00e203e400682eb0192026401b8001013a010c58a8e2906e21f5c43b87d510da01ec618808504c655bc12b408580e2003417580c9013200dc000809d00862c5471483710fae21dc3ea886d00f610b404b407b9a1634341a181d70039010e038800d0192026417580370002027403d842d008632ca03dc00d019200dc0008b15001e01c407c809905d610ec618801d00f60dc404287d710ee025c13182df04ad025e00680c9013200dc0008b1505d601c407c800f087601ec1b887db0eea30c404b809b08a6338204dc00d0192026401b8001162a0bac1b887db0eea0b8a04bc2e319d101ee61886ff0e7a098c65b8ce919fe1aac6114071801a032404c80710e861cf41318d0b085a10cc0128ce9001e32dc618807b00de33fc474838880e3190c31f8081086600940078c3100e2021403d839d073659c408280130aa6) (ReplayFast.packedGroup 6 0x22401688b5003100b6000808900220f3c0358c2316ba01dc67f802d04d62e8a016c60505de04844df81eb0d2e1f241c2886523860802000c08900220f3c33b8001005a22d402880190116023cb1a402d8112089439c8001011200441e78677005a06e4ad38041116a09ac01d8ba4808302241e7867700d6010401d805c80a301440128091186101760088b5e80830104000405180da265a016c00101120f3c33b806b005a22d4008803b05d100b639c800101120044135802d055e489c42f8a5d044500b60008089116a00641e78677005900ee01680188003022400f8001079e19dc044807b00ba014404c873d003e00440dd808d06860cec17f8ab504f607a43ed87d90eea219424c803b064e02f4154403b85fe1cf42de8625022201fc25e803a80a3026439e801f0022030c17f8371156a1f5c3ed81e910ee1dd403782e30102024c0284081813202f404b803280df0bfc00880930101017604c873d0112007c008805d018601bc17f837101021f5c43b8093823e007202ec09901120174175806f00d2007c1e780251862024ca8e8a930001024e25b825680bb01a404483cf00b9024601981cf060204dc00c82b700fa10d2020c3cf019100be020802e811b0f3c0064089879e00da042c4c721b901fe03780ca80834eac020407990e2422a001c003005d013e08d804e80e7244c03d406b8cee019c24d406586020062031c2d52326006202ac2bd11a900f602a803c80b3097c931405584664c42020c2d3041a006201fc059008200548fb403d846601ac538402f841e0b6c00c402d869200ca00cc01d003200445f48019007a109c0168063005e2f1c5f3824100022f6c055860327ae0244582403d807e00640178bc7007a4f2c008803500c61a145f382410cee26d48c48b8304d6029a01fc03d17ce12f433b8b36807b00b400c802f178e2f9c03187390482004465c8a810372569c5c4826b027602843bb402f97ce018c0178241037e0064008803d084e2fbc3018992807b1cf40168241037e00f4acb8110807b0d0c9a587d50fb221b4432801d02561c7a017c019002200d41b28677003e01ec0718032805b007c00cc019060e0064031802d17ce1ebc5d8402d805a00645ce402d805a2f1c0178be303822f9c01e806317c613c439f83790dee1994088403d838e00be0318be325e6212c3ee802d00ca2f1a016c26b003200b4583401980c600b45f18055005e0b94979884b0fba00645e38b01133d0066016802f17c60b940e0806317ce12ecadb803d00321302017cbe3005e00fc5e3805502fa225a017c02f007e2f1c5f1805500c608dc0e1925510961f74032d0af133d00fe01f802f00ca09ac532405597c613c4279805500f2071a02ac05517c62f1c159884b0fba070c5e38be7192e524a01fcbe3007e13c427980cd00e601e60f086bb17c101ce0e3803e80ab4e9c5f1403f849e01ec017802d007e0b940328236807f018c5f1873f272100be5f38be3097600bc5e3936114ce00be017801917c612ec0de80630172090201ec063005a2f8c05c82e4805f05945f18501005e22f4046402f805a05945f185010a3e00bc0de806324aa2114432826b007a54545c4403d8d0a27245f1402f8d0a04ec2608fc4805b2f9c5f18379005a2c4200cc2eb2131004e0698038802300449548025005e004c03a803f0a221d1ca6a803d00324c34086811500aa02b403d8071017608e402f891307ba280201ecb3d0606115402a81170de249c435c8231065d00be9548011002600f49858183004a04dc01783ef235a260200cc0750161004e00892a9004a150492e807900261b8c0448095010a062c08a8073013a155400c807f246a024a04ec07f24c902560aa928c811346a4008408580262474008802524ba535453380d3015a4202009c07900ea0044954925d0e8e144402a94d5002501fe0ef808480f301d4008874729aa4c2c9fc835101621bc476e8b3c80eb01d4008403f802200fc03ac1fb004900fe954801d002214443a380550936001c01f4055a54650b435b86f0807f4aa4008823314e215043a394d501621bc4116808903662f2c4968edc802708e405880ac8023015401f807900220b3403a8219261a01ea008c01100ea0152008c01d007e0154954807900223ae40c1811b2c3e08cc01e82ad0a22535436580130926525480582210f2647f42f185b9261a02b40fe890d2225004e01f8055255201e40088eb90306046cb0f824d046619f433f866505d60ab428887470d96004c46d810f02b61a3403f900b04421e4c8fe85e30bc216cc2da85b7036a307467f835b0e72068203fc67f0dc652541f5930d0151004e954801100f200fc288854101ea046c126805303060522008c05500f200fc954811b049a19f433f85110a8253548df96710022004c2138163021e0d740db815b00fe15647b7407face2060c11880ad006501e6954807927f200fc08d80550a821d1c16c80b12afe4d4c449407980aa4aa42888079003900fe02a803f05b501e607b87f4807f015433e92a90dc649742a0807f0316050401f807905a6189c03d407f80aa4aa401e854100fe03940a8815a81271d1c209847280ab4aa401a85110a821d1ca6a805501264fe49a99411027a49b404a86e3277e46fc06d8bd500224a344d1822f14e20cba04ad2a90a8214444b080df27f2))) (q (ReplayFast.packedGroup 6 0x600880710006002400c80010306003c03240018032000402b80090066297c2ba801300360014158930b002d006600c801300360ab401381a28033015c130807106ea00240198013055a006c00289e1235a0fbc012401380ca01c2008c0130022006412680530466000400e86770006060c16c824d00a600241808135025e03ac086807b131600ac05d8212803b4da401740138022093400c80df00660024014830100f6086c05640118006002412680110306001402482030f5a09649454011803600cc00282b1055a09340018009004e004c1358010802700cc1588003001201ec48980128037000c1708183056d005e0048ee3000642cc78a8f8b21820e4c10187e5207e027c12c9074802b005c03d400f800a0054024400d8006002400c800d001d002e004800b02e9003684082070019005e0049265039e2dd200ac2030f59004600880139e2a000c101903e802301ec556930503f1003e004814f057600e2006c2b12141001600182c30045000e0018657000a0032001c0050006011400180df000a006421a8032801b4e6c001400580060014038830100e249741bc8057049e0ab406f8009208e05d4988800a800b0014180800504d6073c004800d24ca2dd2006c00301be0024823400580f6003408d824d0436513400482cd04660b2c8c682ad0006037c0bc81e70f2e1df40398033003626040218004801b01ec001800f01be0024823803b1226017c761400b801600241038f0b10e23d6a005c00902ea43f4438907c8007000c005804d0016026c0018019000e00343458009086a23541638924801b002423e82c302fd000e005800700220024006811b0596000c119803d01a20dcc1ba80150136096c12e831303de10dc0db88e7008d000e006811b00060c040354003855a002c003800d0596000c00093af0012046c0a280310f2a21743c891d30022093c009905f002e226c2a58649003a01c400f944d060a086c10a84ce803f002479c820320ad0076005800700120ab400682cb000600049d7905f0026046c0a280310f2a217400b889b0c921b4c3e7801106ca09ac00f834f02ca0c14a26826d1f4d00360058007002200241c18677013607ec274817680170044004800b0466019c068838306e60dd4180823d04ba29c2005c0110012002c0068019003a01c41b98375006600848d4821104c20cc2010c019058210d402c801a803b003400586630021006e0048040801b002c16582cd00060072005c00907060044135800b001a00d400d84e90895006e00c809900120be484082c321fd002e004800b059e0502005c0110012000400d803b00164c4c4db88dc80370ab49d7800a802b002415a82030621004600d8021002a006c008802100f6087c00c8083005a195c345402f9562002479e402d80120cc2010c01100f6087c02b8233003600640048021000e10d4394800111aa26244924021802201ec10f801b0032002404182c10081007e004905f002603a400bc009002d006e008830100f5005e79f820320b9004e00489228023003c008807b0026005604d952c80270024480849e802301ec02b8061001e0b3c0a282ad06ca08cc0048ee3049a079c07987950f9e0044945809b16ae0c140048f0302fe00b423e401180f600240e78b75208d003e0048140801b002400c800f03360b04840400b810a00260d2800900e201ec00580170022007c006803501c60052006c01700160034156801b00d2002c009804b0012034402d9464802f005c15680690016004c025800901a200049b4401786f20034269831d001201ec0058017004e030401f80e32069005e00c83790016004c004807b00e2066c1608015922640d2009c009009e0036004807100f6002c04c80d127f201a41e780130b220be40d29369049e00bc61a400b82360024038824d001a0004156800927f204dc75c811b01a2005416c80072c3e0174948900900a23eac0058796802b236c004807b00e2086c12d800d00020ab49fc81371d7204e408d80d1059a51342478bff028a09dc00a8dad25224ebc3cb9009228a2e3489e400d860600260e78017055a002401081370cee003403e82b6801b008409b8009002e10d400640218012127a007c2bb00a9002600b800900d2004c15d81a50065002606a93f9039e005c1ba800900da04dc1e781e303ca0ab403082c1086a001c15b80d71faa3da480e9025134a295487986572882498c1ca8021202a0c143f087a30eaa3f7424a825b062a403c007842306fd01b609b8017055a4fe413b8007056e00cc06b90f305820362004c137055a25e4a11929b04be14e4004402f84b2453c03c8faa802f006418088b500da127c043802f002e0a62036c019060201849fc8001034a017461a406b80f6244c038405d89364da2028d3f92215013e0008c16808f011c18c40419faa080c77c402f839e48b40c5849f002a077c8ce802e806f001c031402d8da60d3a012c025006d0006020808d005a0004044801f00220f3c33b8051111d010604483cf005a000400f8011116a01ec0388099011a2a8410d804f049900ee12c9046805b00b404c807100f60004044801f002200ec08d808d09d22a8201dc02d013201c403d80010112007c00883cf0cee023455095070436197401d83431a8234e46178d4705e638f201dcadd15b22a1471e8ae0805b) (q (ReplayFast.packedGroup 1 0x40018009000e464a004c001000a0ab40064005800a00040018036800b00040049047000a015c988824f001500160008009208e244c0048015208d) (ReplayFast.packedGroup 0 0x2046c001806306f201d41ac4001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35298 : (runProg 6 (evenMask 217) (s35298,get4 s35298 0) p35298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h52 h70 h76 h82 h84 h88 h91 h94 h102 h104 h106 h108 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R Z7127 u94 94),(R u1 Z3 1)⟩,⟨(R u20 (R u18 Z972 18) 20),Z4814,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1912,(R (R (R Z5589 u38 38) u91 91) u102 102),Z1912,Z1912⟩,⟨(R u63 Z2811 63),Z6292,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R (R Z7439 u94 94) u108 108),(R u1 Z195 1)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5114,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2148,(R (R Z5720 u38 38) u102 102),Z2148,Z2148⟩,⟨(R (R Z3012 u106 106) u124 124),Z6588,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R Z481 u12 12),Z4282,Z7687,(R Z481 u12 12)⟩,⟨(R u76 Z1432 76),Z5329,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2361,(R (R Z5806 u38 38) u102 102),Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R Z6776 u52 52),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z4590 u38 38) u102 102),(R (R Z7847 u52 52) u108 108),(R (R Z721 u70 70) u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5419,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6043 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,(R (R Z6941 u70 70) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R Z7166 u108 108),(R u65 Z28 65)⟩,⟨Z1057,(R Z4842 u106 106),Z1057,Z1057⟩,⟨(R u104 Z2013 104),(R (R (R Z5622 u38 38) u91 91) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6440 u52 52),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R Z273 u38 38),Z3980,(R Z7575 u52 52),(R Z273 u38 38)⟩,⟨Z1268,(R Z5136 u124 124),Z1268,Z1268⟩,⟨Z2235,(R Z5748 u124 124),Z2235,Z2235⟩,⟨(R Z3092 u52 52),(R Z6655 u108 108),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u15 Z531 15),Z4378,(R (R (R Z7724 u52 52) u94 94) u108 108),(R u15 Z531 15)⟩,⟨(R Z1497 u94 94),Z5353,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5839 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),(R Z6824 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4636,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1762 u106 106),(R (R Z5478 u38 38) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2645,(R Z6088 u70 70),Z2645,Z2645⟩,⟨Z3515,(R (R (R Z6989 u52 52) u70 70) u94 94),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,Z7331,(R u65 Z63 65)⟩,⟨(R u18 Z1093 18),(R (R Z4872 u38 38) u102 102),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5663 u38 38) u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u88 Z2903 88),(R Z6503 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z349,Z4126,(R Z7630 u52 52),Z349⟩,⟨(R u18 Z1305 18),(R (R Z5157 u38 38) u102 102),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2263,(R Z5770 u106 106),Z2263,Z2263⟩,⟨(R u127 Z3163 127),(R Z6687 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4450 u91 91),Z7758,(R (R u76 Z615 76) u108 108)⟩,⟨Z1515,Z5374,Z1515,Z1515⟩,⟨(R u104 Z2495 104),(R Z5862 u124 124),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3273 63),Z6847,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4700,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1809,Z5529,Z1809,Z1809⟩,⟨(R u49 Z2718 49),Z6147,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3560,(R (R Z7031 u52 52) u70 70),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R Z7385 u52 52),(R u65 Z128 65)⟩,⟨(R u88 Z1162 88),(R Z5086 u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2130 u106 106),Z5702,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),(R Z6550 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4174,(R Z7655 u108 108),(R u1 Z420 1)⟩,⟨Z1356,(R Z5185 u124 124),Z1356,Z1356⟩,⟨Z2339,(R (R Z5790 u38 38) u102 102),Z2339,Z2339⟩,⟨Z3208,(R (R Z6720 u70 70) u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4518 u38 38) u102 102),(R Z7794 u52 52),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5390 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6011 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,(R Z6885 u70 70),Z3353,Z3353⟩⟩,⟨⟨(R u20 (R u18 Z877 18) 20),(R Z4761 u106 106),(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨(R u104 Z1850 104),(R (R Z5554 u38 38) u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2777 u38 38),(R Z6250 u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3632,(R Z7096 u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R Z7134 u52 52),(R u1 Z9 1)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),(R Z4819 u106 106),(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R Z1922 u102 102),(R (R (R Z5599 u38 38) u91 91) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2824 63),(R Z6330 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R Z7448 u108 108),(R u65 Z232 65)⟩,⟨Z1235,(R (R (R Z5118 u38 38) u91 91) u102 102),Z1235,Z1235⟩,⟨Z2152,(R (R Z5724 u38 38) u102 102),Z2152,Z2152⟩,⟨(R Z3016 u106 106),Z6595,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z485 u12 12),Z4294,(R Z7693 u94 94),(R Z485 u12 12)⟩,⟨Z1454,Z5335,Z1454,Z1454⟩,⟨(R Z2370 u38 38),(R (R Z5811 u38 38) u102 102),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3241 63),Z6783,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4596 u38 38) u102 102) u106 106),(R Z7852 u52 52),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5430,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2593 u82 82),(R (R Z6058 u70 70) u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3458,(R (R Z6960 u70 70) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,Z7172,(R u65 Z32 65)⟩,⟨Z1070,Z4851,Z1070,Z1070⟩,⟨(R u104 Z2062 104),(R (R (R Z5636 u91 91) u106 106) u124 124),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z6454,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u15 Z308 15),Z4002,(R Z7584 u94 94),(R u15 Z308 15)⟩,⟨Z1286,(R Z5141 u106 106),Z1286,Z1286⟩,⟨(R Z2240 u108 108),(R Z5752 u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3096 u52 52),(R Z6664 u52 52),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z551 79),Z4404,(R Z7728 u94 94),(R u79 Z551 79)⟩,⟨Z1503,Z5359,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5843 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z6828,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4654 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1786,(R Z5509 u91 91),Z1786,Z1786⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6094 u70 70),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3524,(R (R Z6996 u70 70) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z7341,Z88⟩,⟨(R Z1100 u24 24),Z4882,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2084,(R (R Z5672 u38 38) u102 102),Z2084,Z2084⟩,⟨(R u49 Z2920 49),(R Z6519 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z374 u24 24),Z4136,(R Z7637 u94 94),(R Z374 u24 24)⟩,⟨Z1311,(R (R Z5161 u38 38) u102 102),Z1311,Z1311⟩,⟨Z2300,Z5774,Z2300,Z2300⟩,⟨Z3175,Z6700,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z619 15),Z4470,(R Z7762 u108 108),(R u15 Z619 15)⟩,⟨Z1519,Z5378,Z1519,Z1519⟩,⟨(R u49 Z2511 49),(R Z5935 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),(R Z6869 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4716 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1814,(R Z5535 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2732 113),Z6155,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3577,(R (R Z7035 u52 52) u70 70),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3831,(R Z7391 u108 108),Z141⟩,⟨Z1181,Z5091,Z1181,Z1181⟩,⟨Z2135,(R Z5707 u124 124),Z2135,Z2135⟩,⟨Z2969,Z6556,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z437 65),(R Z4182 u124 124),Z7674,(R u65 Z437 65)⟩,⟨Z1366,(R Z5190 u124 124),Z1366,Z1366⟩,⟨Z2343,(R (R (R Z5794 u38 38) u102 102) u124 124),Z2343,Z2343⟩,⟨Z3215,(R Z6729 u70 70),Z3215,Z3215⟩⟩,⟨⟨Z688,Z4538,(R Z7811 u108 108),Z688⟩,⟨(R Z1627 u24 24),(R Z5397 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2538 113),(R Z6018 u52 52),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R (R Z6898 u52 52) u70 70),Z3378,Z3378⟩⟩,⟨⟨Z917,Z4785,Z917,Z917⟩,⟨(R u104 Z1857 104),(R (R Z5558 u38 38) u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2788,Z6258,Z2788,Z2788⟩,⟨Z3639,(R Z7107 u94 94),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R Z7158 u108 108),(R u65 Z20 65)⟩,⟨Z1038,(R Z4827 u91 91),Z1038,Z1038⟩,⟨Z1990,(R (R Z5606 u91 91) u124 124),Z1990,Z1990⟩,⟨(R u127 Z2841 127),(R Z6339 u52 52),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R (R Z7480 u52 52) u108 108),(R u65 Z239 65)⟩,⟨Z1241,(R (R Z5125 u91 91) u124 124),Z1241,Z1241⟩,⟨Z2156,(R Z5735 u106 106),Z2156,Z2156⟩,⟨(R u63 Z3025 63),(R Z6611 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4306 u124 124),(R (R Z7702 u52 52) u94 94),(R u76 Z496 76)⟩,⟨Z1471,(R Z5340 u91 91),Z1471,Z1471⟩,⟨Z2377,(R (R Z5815 u38 38) u102 102),Z2377,Z2377⟩,⟨(R u127 Z3248 127),(R Z6807 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4606 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1734 u38 38),(R (R Z5455 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2622 113),(R Z6067 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,(R Z6976 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3735,Z7299,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1075,Z4858,Z1075,Z1075⟩,⟨(R u104 Z2066 104),Z5653,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u88 Z2889 88),(R Z6476 u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4016 u38 38) u102 102),(R Z7592 u108 108),(R u79 Z331 79)⟩,⟨(R u18 Z1293 18),Z5147,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2245,(R (R Z5756 u38 38) u102 102),Z2245,Z2245⟩,⟨(R u63 Z3128 63),(R Z6675 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4411,(R Z7736 u108 108),(R u76 Z599 76)⟩,⟨Z1507,Z5363,Z1507,Z1507⟩,⟨Z2454,(R (R Z5848 u106 106) u124 124),Z2454,Z2454⟩,⟨(R u63 Z3265 63),(R Z6835 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4666 u106 106) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,(R (R Z5514 u91 91) u106 106),Z1791,Z1791⟩,⟨(R (R Z2699 u84 84) u124 124),Z6106,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3538,(R (R Z7006 u52 52) u70 70),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R Z7349 u94 94),(R u1 Z92 1)⟩,⟨Z1141,Z4902,Z1141,Z1141⟩,⟨Z2104,(R (R Z5677 u38 38) u102 102),Z2104,Z2104⟩,⟨(R u113 Z2940 113),(R (R Z6524 u52 52) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4154 u38 38) u102 102),(R Z7641 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1330,Z5166,Z1330,Z1330⟩,⟨Z2321,Z5778,Z2321,Z2321⟩,⟨Z3194,(R Z6706 u52 52),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),(R Z4486 u106 106),(R Z7767 u52 52),(R u79 Z645 79)⟩,⟨Z1525,(R (R Z5382 u38 38) u102 102),Z1525,Z1525⟩,⟨(R u113 Z2526 113),(R Z5986 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3316 u124 124),(R (R Z6875 u52 52) u108 108),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4726,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1820,(R Z5544 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2743 113),Z6163,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,Z7058,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3854,(R Z7396 u52 52),(R Z163 u12 12)⟩,⟨(R u88 Z1216 88),(R Z5100 u124 124),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2140,Z5712,Z2140,Z2140⟩,⟨Z2980,Z6562,Z2980,Z2980⟩⟩,⟨⟨(R u65 Z447 65),Z4260,(R (R Z7679 u52 52) u108 108),(R u65 Z447 65)⟩,⟨Z1398,(R Z5314 u91 91),Z1398,Z1398⟩,⟨Z2348,(R (R (R Z5798 u38 38) u102 102) u106 106),Z2348,Z2348⟩,⟨(R Z3225 u94 94),Z6738,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z693,Z4550,(R Z7835 u108 108),Z693⟩,⟨(R Z1631 u24 24),(R Z5402 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2546 49),Z6023,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3394,(R Z6920 u70 70),Z3394,Z3394⟩⟩,⟨⟨Z934,Z4795,Z934,Z934⟩,⟨Z1871,(R Z5566 u106 106),Z1871,Z1871⟩,⟨(R Z2800 u102 102),(R Z6276 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3645,(R Z7115 u52 52),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,Z7162,(R u65 Z24 65)⟩,⟨(R Z1048 u17 17),(R (R Z4836 u91 91) u124 124),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u104 Z2006 104),(R (R (R Z5617 u38 38) u91 91) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2850 127),Z6410,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z268,Z3884,(R Z7486 u52 52),Z268⟩,⟨(R Z1257 u17 17),(R (R Z5129 u38 38) u102 102),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2214,Z5740,Z2214,Z2214⟩,⟨(R u127 Z3056 127),(R Z6620 u52 52),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4336 u38 38) u102 102),(R (R Z7718 u94 94) u108 108),(R Z510 u106 106)⟩,⟨Z1493,(R (R Z5345 u91 91) u106 106),Z1493,Z1493⟩,⟨(R (R Z2395 u102 102) u106 106),Z5827,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3252 127),Z6817,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1754,(R Z5466 u106 106),Z1754,Z1754⟩,⟨(R u113 Z2633 113),(R (R Z6082 u70 70) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,(R (R Z6982 u70 70) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R Z7321 u94 94),(R u1 Z42 1)⟩,⟨(R u18 Z1083 18),(R Z4866 u124 124),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u104 Z2076 104),Z5659,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u88 Z2898 88),Z6491,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z341 79),Z4036,(R Z7623 u108 108),(R u79 Z341 79)⟩,⟨(R u18 Z1297 18),Z5153,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2253,(R (R Z5760 u38 38) u102 102),Z2253,Z2253⟩,⟨(R u127 Z3152 127),(R Z6682 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4422 u91 91),(R Z7754 u108 108),(R u76 Z608 76)⟩,⟨Z1511,Z5369,Z1511,Z1511⟩,⟨Z2477,(R (R Z5852 u106 106) u124 124),Z2477,Z2477⟩,⟨(R u63 Z3269 63),Z6842,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4680,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1799,Z5521,Z1799,Z1799⟩,⟨(R u49 Z2706 49),Z6130,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3543,(R (R Z7027 u70 70) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R Z7357 u108 108),(R u65 Z117 65)⟩,⟨(R u88 Z1156 88),Z5078,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2109,(R Z5687 u106 106),Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z6538,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4160,(R Z7647 u108 108),Z406⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5176 u106 106) u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2329,(R Z5784 u124 124),Z2329,Z2329⟩,⟨Z3198,(R Z6713 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),Z4504,(R (R Z7788 u52 52) u108 108),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5386 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z5995,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3322,Z6880,Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4754,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5550,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2753,Z6242,Z2753,Z2753⟩,⟨Z3617,Z7070,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3861,(R Z7423 u94 94),(R u76 Z182 76)⟩,⟨(R u88 Z1223 88),Z5105,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2144,Z5716,Z2144,Z2144⟩,⟨Z2989,Z6571,Z2989,Z2989⟩⟩,⟨⟨Z459,Z4274,Z7683,Z459⟩,⟨(R u20 Z1405 20),(R Z5320 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2354,(R (R Z5802 u38 38) u102 102),Z2354,Z2354⟩,⟨(R Z3229 u94 94),(R Z6745 u52 52),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z710,Z4568,Z7842,Z710⟩,⟨Z1659,Z5414,Z1659,Z1659⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6030 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3412,(R Z6930 u70 70),Z3412,Z3412⟩⟩,⟨⟨(R (R Z965 u84 84) u91 91),Z4802,(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨(R Z1894 u38 38),Z5573,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2804 u102 102),(R Z6284 u52 52),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3654,(R (R Z7123 u94 94) u108 108),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,Z7131,(R u1 Z4 1)⟩,⟨(R u20 (R u18 Z973 18) 20),Z4816,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R Z1918 u102 102),(R Z5594 u91 91),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6307 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R Z7440 u94 94),(R u1 Z200 1)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5115 u91 91),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2149,(R (R Z5721 u38 38) u102 102),Z2149,Z2149⟩,⟨(R Z3013 u124 124),(R Z6590 u52 52),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z482 u12 12),Z4284,(R Z7688 u94 94),(R Z482 u12 12)⟩,⟨(R (R (R Z1442 u84 84) u91 91) u124 124),Z5330,(R (R (R Z1442 u84 84) u91 91) u124 124),(R (R (R Z1442 u84 84) u91 91) u124 124)⟩,⟨Z2364,(R (R Z5807 u38 38) u102 102),Z2364,Z2364⟩,⟨(R u63 Z3237 63),Z6777,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z4592 u38 38) u102 102),(R Z7848 u108 108),(R (R Z722 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5421,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6050 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R Z6942 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,Z7169,(R u65 Z29 65)⟩,⟨Z1058,Z4845,Z1058,Z1058⟩,⟨Z2022,(R (R (R (R Z5623 u38 38) u91 91) u102 102) u124 124),Z2022,Z2022⟩,⟨(R (R Z2881 u24 24) u52 52),Z6448,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z300,Z3986,Z7577,Z300⟩,⟨(R Z1282 u91 91),Z5137,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2236 u108 108),Z5749,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3093 u52 52),(R Z6656 u108 108),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4386 u38 38) u102 102),(R (R Z7725 u94 94) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1499,(R (R Z5354 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5840 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z6825,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4640,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5479 u38 38) u102 102) u124 124),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2679,(R (R Z6090 u52 52) u70 70),Z2679,Z2679⟩,⟨Z3517,(R (R Z6990 u70 70) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R Z7332 u94 94),(R u65 Z65 65)⟩,⟨(R u18 Z1094 18),(R (R Z4873 u38 38) u102 102),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u104 Z2081 104),(R Z5665 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6514 u94 94) u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z353,Z4128,(R Z7631 u52 52),Z353⟩,⟨(R u18 Z1306 18),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2264 u12 12),(R Z5771 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3164 127),(R Z6688 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4454 u91 91),(R Z7759 u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1516,(R Z5375 u106 106),Z1516,Z1516⟩,⟨(R Z2503 u108 108),(R Z5864 u124 124),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3274 63),(R Z6853 u52 52),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4710,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1811,Z5531,Z1811,Z1811⟩,⟨(R u49 Z2719 49),(R Z6150 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,(R Z7032 u70 70),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,Z7387,(R u65 Z129 65)⟩,⟨Z1167,Z5087,Z1167,Z1167⟩,⟨(R Z2131 u106 106),(R Z5703 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2961,(R Z6551 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z423 1),Z4176,(R Z7657 u52 52),(R u1 Z423 1)⟩,⟨Z1362,Z5187,Z1362,Z1362⟩,⟨Z2340,(R (R Z5791 u38 38) u102 102),Z2340,Z2340⟩,⟨Z3209,(R Z6721 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z669,(R (R Z4519 u38 38) u102 102),(R Z7795 u52 52),Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5392,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6012 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R Z6889 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u20 (R u18 Z878 18) 20),Z4764,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R u104 Z1851 104),(R (R Z5555 u38 38) u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2778 u38 38),(R Z6252 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3633,(R Z7102 u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,Z7135,(R u1 Z12 1)⟩,⟨Z1023,Z4820,Z1023,Z1023⟩,⟨Z1923,(R (R Z5601 u91 91) u106 106),Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R Z6331 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R Z7450 u52 52),(R u65 Z233 65)⟩,⟨Z1236,(R (R Z5120 u91 91) u106 106),Z1236,Z1236⟩,⟨Z2153,(R Z5725 u106 106),Z2153,Z2153⟩,⟨(R (R Z3017 u106 106) u124 124),Z6599,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z486 76),Z4298,(R (R Z7694 u52 52) u94 94),(R u76 Z486 76)⟩,⟨Z1455,Z5336,Z1455,Z1455⟩,⟨Z2371,(R (R (R Z5812 u38 38) u102 102) u124 124),Z2371,Z2371⟩,⟨(R u63 Z3242 63),(R Z6790 u52 52),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4600 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R (R Z5445 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2594,(R (R Z6059 u70 70) u94 94),Z2594,Z2594⟩,⟨Z3460,(R (R Z6968 u52 52) u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,Z7294,(R u65 Z34 65)⟩,⟨Z1071,Z4853,Z1071,Z1071⟩,⟨(R u104 Z2063 104),(R (R Z5641 u91 91) u124 124),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),Z6455,(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u15 Z309 15),Z4006,(R (R Z7585 u52 52) u94 94),(R u15 Z309 15)⟩,⟨(R Z1287 u91 91),Z5144,(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨Z2241,(R (R Z5753 u38 38) u102 102),Z2241,Z2241⟩,⟨(R Z3097 u52 52),Z6667,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z556 79),Z4406,(R Z7729 u94 94),(R u79 Z556 79)⟩,⟨Z1504,Z5360,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5845 u106 106) u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R Z6829 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4658 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1787,(R Z5510 u91 91),Z1787,Z1787⟩,⟨(R Z2696 u84 84),(R Z6095 u70 70),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3527,(R (R Z6998 u52 52) u70 70),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,Z7342,(R u1 Z89 1)⟩,⟨(R u88 Z1106 88),(R Z4885 u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2087,(R (R (R Z5673 u38 38) u102 102) u106 106),Z2087,Z2087⟩,⟨(R u49 Z2921 49),(R Z6520 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4138 u91 91),(R (R Z7638 u94 94) u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1317,(R (R Z5162 u38 38) u102 102),Z1317,Z1317⟩,⟨Z2303,Z5775,Z2303,Z2303⟩,⟨Z3177,(R Z6702 u52 52),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4478 u38 38) u102 102),(R Z7763 u52 52),(R u15 Z621 15)⟩,⟨Z1520,Z5379,Z1520,Z1520⟩,⟨(R u49 Z2518 49),(R Z5955 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3298 127),(R Z6871 u52 52),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4718,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1815,Z5541,Z1815,Z1815⟩,⟨(R u113 Z2733 113),(R Z6158 u52 52),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3589,Z7055,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3832,(R Z7392 u52 52),(R u20 Z147 20)⟩,⟨(R u88 Z1210 88),(R (R Z5093 u38 38) u102 102),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2137,(R (R Z5708 u38 38) u102 102),Z2137,Z2137⟩,⟨Z2977,(R Z6558 u52 52),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),Z4186,(R Z7675 u52 52),(R u65 Z440 65)⟩,⟨Z1394,Z5191,Z1394,Z1394⟩,⟨Z2344,(R (R Z5795 u38 38) u102 102),Z2344,Z2344⟩,⟨Z3217,Z6732,Z3217,Z3217⟩⟩,⟨⟨Z689,Z4539,(R Z7812 u52 52),Z689⟩,⟨(R Z1628 u24 24),(R Z5399 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2539 113),(R Z6019 u52 52),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3380,(R Z6900 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R u20 Z922 20),(R Z4786 u91 91),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1860,(R Z5559 u106 106),Z1860,Z1860⟩,⟨Z2790,Z6270,Z2790,Z2790⟩,⟨Z3641,Z7108,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,Z7159,(R u65 Z21 65)⟩,⟨(R Z1044 u17 17),(R (R (R Z4829 u38 38) u91 91) u102 102),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z2001 u40 40),(R (R (R Z5608 u38 38) u91 91) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2846 127),(R Z6340 u52 52),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z244 u70 70),Z3881,(R Z7481 u108 108),(R Z244 u70 70)⟩,⟨Z1242,(R Z5126 u91 91),Z1242,Z1242⟩,⟨Z2189,(R (R Z5736 u106 106) u124 124),Z2189,Z2189⟩,⟨(R u63 Z3031 63),Z6615,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z497 76),Z4310,(R (R Z7707 u94 94) u108 108),(R u76 Z497 76)⟩,⟨Z1490,(R Z5341 u91 91),Z1490,Z1490⟩,⟨Z2378,(R (R (R Z5816 u38 38) u102 102) u124 124),Z2378,Z2378⟩,⟨(R u127 Z3249 127),Z6808,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4608 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1735 u38 38),(R Z5457 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2623 113),(R Z6071 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z6978 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R Z7304 u52 52),(R u1 Z39 1)⟩,⟨Z1076,(R (R Z4859 u38 38) u102 102),Z1076,Z1076⟩,⟨(R u104 Z2073 104),(R (R Z5654 u38 38) u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u88 Z2892 88),(R Z6482 u52 52),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z334 79),Z4020,(R Z7594 u52 52),(R u79 Z334 79)⟩,⟨Z1294,(R (R Z5148 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2247,(R (R Z5757 u38 38) u102 102),Z2247,Z2247⟩,⟨(R u63 Z3140 63),(R (R Z6678 u52 52) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4418,(R Z7738 u52 52),(R u76 Z602 76)⟩,⟨Z1508,(R (R Z5364 u38 38) u102 102),Z1508,Z1508⟩,⟨Z2467,(R Z5849 u106 106),Z2467,Z2467⟩,⟨(R u63 Z3266 63),(R (R Z6836 u52 52) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4668 u106 106) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1796,(R Z5515 u91 91),Z1796,Z1796⟩,⟨Z2700,Z6120,Z2700,Z2700⟩,⟨Z3539,(R (R Z7022 u70 70) u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R (R Z7350 u52 52) u94 94),(R u1 Z104 1)⟩,⟨(R Z1150 u24 24),(R Z4903 u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2105,(R (R (R Z5678 u38 38) u102 102) u124 124),Z2105,Z2105⟩,⟨(R u113 Z2943 113),(R Z6527 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4155 u38 38) u102 102),(R Z7642 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5172 u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2326,Z5779,Z2326,Z2326⟩,⟨Z3195,(R Z6707 u52 52),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),Z4494,Z7768,(R u79 Z646 79)⟩,⟨Z1526,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1526,Z1526⟩,⟨(R u113 Z2527 113),(R Z5988 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R Z6876 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z793 79),Z4728,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1822,Z5545,Z1822,Z1822⟩,⟨(R u113 Z2744 113),Z6166,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R Z7063 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3858,Z7397,(R u76 Z172 76)⟩,⟨(R u88 Z1217 88),(R Z5102 u91 91),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2141,Z5713,Z2141,Z2141⟩,⟨Z2981,Z6563,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z449 65),(R Z4262 u91 91),(R Z7680 u108 108),(R u65 Z449 65)⟩,⟨(R u20 Z1399 20),Z5315,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2349,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2349,Z2349⟩,⟨(R Z3226 u94 94),Z6739,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z694,(R (R Z4554 u38 38) u102 102),(R Z7836 u108 108),Z694⟩,⟨(R u88 Z1649 88),Z5404,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2547 49),Z6026,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R (R Z6921 u70 70) u94 94),Z3395,Z3395⟩⟩,⟨⟨Z935,(R Z4797 u124 124),Z935,Z935⟩,⟨Z1885,(R Z5568 u106 106),Z1885,Z1885⟩,⟨Z2801,Z6280,Z2801,Z2801⟩,⟨Z3647,Z7116,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,(R Z7163 u108 108),(R u65 Z25 65)⟩,⟨Z1051,(R Z4837 u91 91),Z1051,Z1051⟩,⟨(R u104 Z2007 104),(R (R (R (R Z5618 u38 38) u91 91) u102 102) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2852 127),(R Z6430 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3885,(R Z7487 u52 52),(R Z270 u38 38)⟩,⟨(R Z1259 u17 17),(R Z5131 u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2229,(R Z5741 u124 124),Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z6623,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,(R Z4370 u91 91),(R (R Z7720 u52 52) u94 94),Z512⟩,⟨(R Z1494 u94 94),(R Z5348 u91 91),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5828,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),(R Z6818 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5473 u38 38) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2634 113),(R (R Z6083 u70 70) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3508,(R (R Z6986 u70 70) u94 94),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3749,Z7322,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1084,(R (R Z4868 u38 38) u102 102),Z1084,Z1084⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5660,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u104 Z2899 104),Z6492,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z343 79),Z4040,(R (R Z7624 u52 52) u108 108),(R u79 Z343 79)⟩,⟨(R u18 Z1299 18),Z5154,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2254,(R Z5761 u106 106),Z2254,Z2254⟩,⟨(R u127 Z3153 127),(R Z6683 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4426 u91 91),Z7755,(R u76 Z612 76)⟩,⟨Z1512,(R Z5371 u124 124),Z1512,Z1512⟩,⟨(R Z2478 u40 40),Z5853,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3270 63),(R Z6843 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4688 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1800,Z5522,Z1800,Z1800⟩,⟨(R u49 Z2707 49),Z6131,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R (R (R Z7028 u52 52) u70 70) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R Z7359 u52 52),(R u65 Z118 65)⟩,⟨(R u88 Z1158 88),(R (R Z5079 u38 38) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2121,(R Z5689 u106 106),Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z6539,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4162 u106 106),Z7648,(R u1 Z408 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5177 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2330,(R Z5786 u124 124),Z2330,Z2330⟩,⟨Z3199,(R Z6715 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),(R Z4506 u124 124),(R Z7789 u108 108),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5387 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z5999,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z6881 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4756,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5551 u38 38) u102 102),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2768,Z6243,Z2768,Z2768⟩,⟨Z3618,(R Z7071 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3862,Z7426,(R u76 Z185 76)⟩,⟨(R u88 Z1224 88),(R (R Z5106 u38 38) u102 102),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2145,(R (R Z5717 u38 38) u102 102),Z2145,Z2145⟩,⟨Z2990,Z6579,Z2990,Z2990⟩⟩,⟨⟨Z465,Z4276,Z7684,Z465⟩,⟨Z1407,Z5323,Z1407,Z1407⟩,⟨Z2355,(R (R Z5803 u38 38) u102 102),Z2355,Z2355⟩,⟨(R u63 Z3232 63),Z6747,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4576,(R (R Z7843 u52 52) u108 108),(R (R Z718 u70 70) u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5415 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6031 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3417,(R Z6931 u70 70),Z3417,Z3417⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4804 u38 38) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1896 u38 38),Z5581,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2805 u102 102),Z6286,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3658,(R Z7124 u94 94),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R Z7132 u108 108),(R u1 Z5 1)⟩,⟨(R u20 Z978 20),(R (R Z4817 u38 38) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1919 u102 102),(R Z5597 u91 91),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6310,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3871,(R (R Z7441 u52 52) u94 94),(R u1 Z201 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5116 u91 91),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2150,(R (R Z5722 u38 38) u102 102),Z2150,Z2150⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6591 u52 52),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4288 u106 106),(R Z7691 u94 94),(R Z483 u12 12)⟩,⟨Z1447,(R (R Z5331 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2367,(R (R (R Z5809 u38 38) u102 102) u124 124),Z2367,Z2367⟩,⟨(R u63 Z3238 63),Z6778,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R (R Z4594 u38 38) u102 102) u106 106),(R Z7849 u52 52),(R (R Z723 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5422 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6054 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3455,(R (R Z6943 u52 52) u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R Z7170 u52 52),(R u65 Z30 65)⟩,⟨Z1059,Z4848,Z1059,Z1059⟩,⟨Z2029,(R (R (R Z5624 u38 38) u91 91) u102 102),Z2029,Z2029⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z6451 u94 94),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u15 Z302 15),Z3994,(R Z7578 u94 94),(R u15 Z302 15)⟩,⟨(R Z1283 u91 91),Z5138,(R Z1283 u91 91),(R Z1283 u91 91)⟩,⟨(R Z2237 u108 108),(R Z5750 u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3094,(R Z6662 u52 52),Z3094,Z3094⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4388 u38 38) u102 102),(R (R Z7726 u94 94) u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1501,(R Z5356 u106 106),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5841 u106 106) u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6826 u52 52),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4648,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R (R Z5480 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2685,(R (R Z6091 u52 52) u70 70),Z2685,Z2685⟩,⟨Z3521,(R (R Z6991 u70 70) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R Z7338 u108 108),(R u65 Z70 65)⟩,⟨(R u18 Z1095 18),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5668,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6515 u94 94) u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z354,Z4132,Z7632,Z354⟩,⟨Z1307,(R (R Z5159 u38 38) u102 102),Z1307,Z1307⟩,⟨(R Z2265 u12 12),(R (R Z5772 u106 106) u124 124),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 Z3165 127),(R Z6691 u52 52),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4458 u91 91),(R (R Z7760 u52 52) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1517,Z5376,Z1517,Z1517⟩,⟨(R u49 Z2509 49),Z5865,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),Z6854,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4712,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1812,Z5532,Z1812,Z1812⟩,⟨(R u113 Z2727 113),(R Z6151 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,(R Z7033 u70 70),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R (R Z7389 u52 52) u108 108),(R u65 Z130 65)⟩,⟨Z1171,Z5088,Z1171,Z1171⟩,⟨(R Z2133 u106 106),Z5704,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,(R Z6552 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4178,(R Z7662 u108 108),(R u1 Z426 1)⟩,⟨Z1363,(R Z5188 u124 124),Z1363,Z1363⟩,⟨Z2341,(R (R Z5792 u38 38) u102 102),Z2341,Z2341⟩,⟨Z3211,(R (R Z6726 u70 70) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z671,(R (R Z4520 u38 38) u102 102),(R Z7808 u108 108),Z671⟩,⟨Z1606,Z5393,Z1606,Z1606⟩,⟨(R u113 Z2536 113),Z6015,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,(R Z6891 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u20 (R u18 Z879 18) 20),Z4765,(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨Z1854,(R (R Z5556 u38 38) u102 102),Z1854,Z1854⟩,⟨(R Z2779 u38 38),Z6254,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3635,(R Z7104 u52 52),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3684,Z7136,(R (R u1 Z18 1) u17 17)⟩,⟨Z1025,Z4822,Z1025,Z1025⟩,⟨Z1977,(R Z5604 u91 91),Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6335,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3878,Z7466,(R u65 Z237 65)⟩,⟨Z1238,(R Z5122 u91 91),Z1238,Z1238⟩,⟨Z2154,(R Z5732 u106 106),Z2154,Z2154⟩,⟨Z3018,Z6607,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z488 76),Z4300,(R Z7696 u94 94),(R u76 Z488 76)⟩,⟨Z1456,Z5337,Z1456,Z1456⟩,⟨(R Z2372 u38 38),(R (R Z5813 u38 38) u102 102),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3244 63),Z6791,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4602 u38 38) u102 102),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1726,Z5453,Z1726,Z1726⟩,⟨(R u49 Z2610 49),(R Z6062 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,(R Z6970 u70 70),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3730,(R Z7296 u94 94),Z35⟩,⟨Z1072,Z4855,Z1072,Z1072⟩,⟨(R u104 Z2064 104),(R (R Z5648 u91 91) u124 124),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2886,Z6463,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z320 15),Z4007,(R Z7587 u94 94),(R u15 Z320 15)⟩,⟨Z1288,Z5145,Z1288,Z1288⟩,⟨Z2243,(R (R (R Z5754 u38 38) u102 102) u106 106),Z2243,Z2243⟩,⟨Z3124,Z6670,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z593 76),Z4408,(R (R Z7730 u52 52) u94 94),(R u76 Z593 76)⟩,⟨Z1505,(R Z5361 u124 124),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6830 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4659 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1788,(R Z5511 u91 91),Z1788,Z1788⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6098 u70 70),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3531,(R Z7000 u70 70),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R Z7343 u94 94),(R u1 Z90 1)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R Z4887 u106 106) u124 124),(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨Z2096,(R (R Z5674 u38 38) u102 102),Z2096,Z2096⟩,⟨(R u49 Z2930 49),(R (R Z6521 u52 52) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4142,(R Z7639 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1318,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1318,Z1318⟩,⟨Z2318,Z5776,Z2318,Z2318⟩,⟨Z3184,(R Z6703 u52 52),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4480 u38 38) u102 102),Z7765,(R u15 Z622 15)⟩,⟨Z1521,(R Z5380 u124 124),Z1521,Z1521⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5980,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3299 127),Z6873,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4720,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1817,(R (R Z5542 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R Z6159 u52 52),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,Z7056,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z148,Z3847,Z7394,Z148⟩,⟨(R u88 Z1211 88),(R Z5095 u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2138,(R Z5710 u106 106),Z2138,Z2138⟩,⟨Z2978,(R Z6559 u52 52),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),Z4188,Z7677,(R u65 Z441 65)⟩,⟨Z1395,(R Z5192 u124 124),Z1395,Z1395⟩,⟨Z2345,(R (R (R Z5796 u38 38) u102 102) u106 106),Z2345,Z2345⟩,⟨Z3220,Z6736,Z3220,Z3220⟩⟩,⟨⟨Z690,Z4542,(R Z7833 u108 108),Z690⟩,⟨Z1629,(R Z5400 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2540 113),(R Z6020 u52 52),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,(R Z6917 u70 70),Z3392,Z3392⟩⟩,⟨⟨(R u20 Z925 20),Z4788,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u104 Z1863 104),(R Z5564 u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2794,(R Z6274 u108 108),Z2794,Z2794⟩,⟨Z3642,(R Z7113 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3699,(R Z7160 u52 52),(R u65 Z22 65)⟩,⟨(R Z1045 u17 17),(R (R Z4831 u91 91) u106 106),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R Z2002 u40 40),(R (R Z5610 u91 91) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2847 127),Z6404,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z249,Z3882,Z7484,Z249⟩,⟨Z1247,Z5127,Z1247,Z1247⟩,⟨Z2191,(R Z5737 u106 106),Z2191,Z2191⟩,⟨(R u63 Z3036 63),(R Z6618 u52 52),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z499 76),Z4312,(R (R Z7709 u52 52) u94 94),(R u76 Z499 76)⟩,⟨Z1491,(R Z5342 u91 91),Z1491,Z1491⟩,⟨Z2384,(R Z5817 u106 106),Z2384,Z2384⟩,⟨(R u127 Z3250 127),(R Z6815 u52 52),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4610 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1736,(R (R Z5464 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u113 Z2624 113),(R Z6078 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,(R (R Z6979 u52 52) u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,Z7305,(R u1 Z40 1)⟩,⟨(R u18 Z1081 18),(R Z4861 u106 106),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u104 Z2074 104),(R Z5656 u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6483 u52 52),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4024 u106 106),Z7596,(R u79 Z335 79)⟩,⟨Z1295,(R Z5150 u106 106),Z1295,Z1295⟩,⟨Z2248,(R (R Z5758 u38 38) u102 102),Z2248,Z2248⟩,⟨Z3149,(R (R Z6679 u52 52) u108 108),Z3149,Z3149⟩⟩,⟨⟨(R u76 Z603 76),Z4419,Z7739,(R u76 Z603 76)⟩,⟨Z1509,(R Z5366 u106 106),Z1509,Z1509⟩,⟨Z2470,(R (R Z5850 u106 106) u124 124),Z2470,Z2470⟩,⟨(R u63 Z3267 63),(R Z6837 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4672 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1797,(R Z5517 u91 91),Z1797,Z1797⟩,⟨(R u49 Z2701 49),Z6124,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3540,(R (R Z7024 u52 52) u70 70),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R Z7352 u94 94),(R u65 Z115 65)⟩,⟨(R Z1153 u24 24),Z5074,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2107,(R (R Z5679 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u113 Z2946 113),(R Z6532 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4156 u38 38) u102 102),Z7643,(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5174 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2327,(R Z5781 u124 124),Z2327,Z2327⟩,⟨Z3196,(R Z6708 u52 52),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),Z4498,(R Z7782 u108 108),(R u79 Z647 79)⟩,⟨Z1553,(R (R Z5384 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2528 113),Z5990,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R Z6877 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z794 79),(R Z4730 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1827,Z5547,Z1827,Z1827⟩,⟨(R u113 Z2745 113),Z6168,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R Z7065 u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3859,(R Z7420 u52 52),(R u76 Z176 76)⟩,⟨(R u88 Z1218 88),Z5103,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2142,Z5714,Z2142,Z2142⟩,⟨Z2984,Z6566,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z450 65),Z4266,(R Z7681 u108 108),(R u65 Z450 65)⟩,⟨Z1401,Z5316,Z1401,Z1401⟩,⟨Z2351,(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),Z2351,Z2351⟩,⟨(R Z3227 u94 94),Z6742,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z695,(R (R Z4556 u38 38) u102 102),Z7839,Z695⟩,⟨(R u88 Z1650 88),(R Z5406 u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6027,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3397,(R Z6924 u70 70),Z3397,Z3397⟩⟩,⟨⟨Z937,Z4798,Z937,Z937⟩,⟨(R Z1892 u38 38),(R Z5569 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2802 u102 102),(R Z6282 u52 52),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3649,Z7117,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,(R (R Z7164 u52 52) u108 108),(R u65 Z26 65)⟩,⟨Z1052,Z4838,Z1052,Z1052⟩,⟨(R u104 Z2009 104),(R (R (R Z5619 u38 38) u91 91) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2855,(R Z6431 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R Z271 u38 38),Z3886,(R Z7567 u94 94),(R Z271 u38 38)⟩,⟨(R Z1260 u17 17),Z5134,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2230,Z5743,Z2230,Z2230⟩,⟨(R (R Z3068 u91 91) u124 124),Z6627,(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4374,(R Z7722 u94 94),(R u15 Z524 15)⟩,⟨(R Z1495 u94 94),(R (R Z5350 u91 91) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5836,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),Z6819,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4618 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5474 u38 38) u102 102) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2635 113),(R (R Z6084 u70 70) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3510,(R (R (R Z6987 u70 70) u94 94) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7324,(R u1 Z44 1)⟩,⟨Z1085,(R (R (R Z4869 u38 38) u102 102) u106 106),Z1085,Z1085⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5661 u124 124),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u88 Z2900 88),(R Z6494 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4044 u124 124),(R Z7626 u108 108),(R u79 Z344 79)⟩,⟨(R u18 Z1302 18),(R Z5155 u124 124),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2256,(R Z5768 u106 106),Z2256,Z2256⟩,⟨(R u127 Z3154 127),(R Z6685 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R (R Z4434 u38 38) u91 91) u102 102),(R Z7756 u52 52),(R (R u76 Z613 76) u108 108)⟩,⟨Z1513,Z5372,Z1513,Z1513⟩,⟨(R Z2479 u40 40),(R Z5858 u124 124),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3271 63),(R Z6845 u52 52),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4694,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1801,(R (R Z5523 u38 38) u102 102),Z1801,Z1801⟩,⟨(R u49 Z2713 49),Z6135,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3557,(R (R Z7029 u70 70) u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,Z7360,(R u65 Z126 65)⟩,⟨(R u88 Z1159 88),(R Z5081 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2122,(R (R Z5691 u106 106) u124 124),Z2122,Z2122⟩,⟨(R u113 Z2955 113),Z6546,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4164 u106 106),(R Z7649 u52 52),(R u1 Z414 1)⟩,⟨Z1343,(R Z5181 u124 124),Z1343,Z1343⟩,⟨Z2331,(R Z5788 u124 124),Z2331,Z2331⟩,⟨Z3200,(R Z6716 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),Z4510,(R Z7790 u108 108),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5388 u38 38) u102 102) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6007,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R Z6882 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),Z4757,(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R u104 Z1845 104),(R (R (R Z5552 u38 38) u102 102) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2775,Z6244,Z2775,Z2775⟩,⟨Z3619,(R Z7079 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3863,(R Z7431 u52 52),(R Z190 u84 84)⟩,⟨(R u88 Z1228 88),(R Z5108 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2146,(R (R (R Z5718 u38 38) u102 102) u106 106),Z2146,Z2146⟩,⟨Z2998,(R Z6583 u108 108),Z2998,Z2998⟩⟩,⟨⟨Z478,(R (R Z4278 u38 38) u102 102),(R Z7685 u52 52),Z478⟩,⟨(R u20 Z1409 20),(R Z5327 u91 91),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2358,(R (R Z5804 u38 38) u102 102),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R Z6768 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4584 u124 124),(R Z7845 u108 108),(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5417 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),(R Z6038 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3418,(R Z6934 u70 70),Z3418,Z3418⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z4812,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1897,Z5585,Z1897,Z1897⟩,⟨Z2806,Z6290,Z2806,Z2806⟩,⟨Z3661,(R (R Z7125 u52 52) u94 94),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3670,Z7133,(R u1 Z8 1)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4818,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R Z1920 u102 102),(R Z5598 u91 91),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2821 63),Z6311,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3873,(R Z7442 u94 94),(R u1 Z213 1)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5117 u91 91),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2151,(R (R (R Z5723 u38 38) u102 102) u124 124),Z2151,Z2151⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6592 u52 52),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z484,Z4290,(R (R Z7692 u94 94) u108 108),Z484⟩,⟨Z1452,(R Z5333 u106 106),Z1452,Z1452⟩,⟨(R Z2369 u38 38),(R (R Z5810 u38 38) u102 102),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3239 63),Z6781,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4595 u38 38) u102 102) u106 106),(R Z7850 u52 52),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5424 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6055 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R Z6944 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R Z7171 u52 52),(R u65 Z31 65)⟩,⟨Z1063,(R (R Z4850 u38 38) u102 102),Z1063,Z1063⟩,⟨(R u104 Z2061 104),(R (R Z5634 u91 91) u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6452 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3998 u91 91),(R (R Z7583 u94 94) u108 108),(R u15 Z305 15)⟩,⟨(R Z1285 u91 91),(R (R Z5139 u38 38) u102 102),(R Z1285 u91 91),(R Z1285 u91 91)⟩,⟨(R Z2238 u108 108),Z5751,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3095 u52 52),(R Z6663 u52 52),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4396 u106 106),(R (R Z7727 u52 52) u94 94),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1502,Z5358,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5842 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z6827,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4650 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,Z5484,Z1770,Z1770⟩,⟨(R Z2694 u124 124),(R (R Z6092 u52 52) u70 70),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3522,(R Z6995 u70 70),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3762,(R Z7340 u52 52),(R (R Z87 u70 70) u82 82)⟩,⟨Z1096,(R (R Z4875 u38 38) u102 102),Z1096,Z1096⟩,⟨Z2083,Z5671,Z2083,Z2083⟩,⟨Z2912,(R (R Z6516 u94 94) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z364,Z4134,(R Z7633 u94 94),Z364⟩,⟨(R u18 Z1308 18),(R (R Z5160 u38 38) u102 102),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2295,(R Z5773 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z6692 u52 52),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R Z4466 u91 91),(R Z7761 u108 108),Z618⟩,⟨Z1518,Z5377,Z1518,Z1518⟩,⟨(R u49 Z2510 49),(R Z5868 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),(R Z6860 u52 52),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4714 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1813,(R (R Z5533 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u113 Z2731 113),(R Z6152 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,(R (R Z7034 u52 52) u70 70),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3830,(R Z7390 u108 108),Z139⟩,⟨Z1174,Z5090,Z1174,Z1174⟩,⟨(R Z2134 u106 106),Z5706,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2968,Z6555,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z434 65),Z4180,(R Z7673 u108 108),(R u65 Z434 65)⟩,⟨Z1364,Z5189,Z1364,Z1364⟩,⟨Z2342,(R (R Z5793 u38 38) u102 102),Z2342,Z2342⟩,⟨Z3214,(R (R Z6728 u52 52) u70 70),Z3214,Z3214⟩⟩,⟨⟨Z685,Z4522,(R (R Z7809 u52 52) u108 108),Z685⟩,⟨Z1622,(R Z5395 u124 124),Z1622,Z1622⟩,⟨(R u113 Z2537 113),Z6016,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,(R (R Z6896 u70 70) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z4767,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u104 Z1856 104),(R (R (R Z5557 u38 38) u102 102) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2781,Z6255,Z2781,Z2781⟩,⟨Z3637,Z7106,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R Z7142 u52 52),(R u65 Z19 65)⟩,⟨Z1037,Z4825,Z1037,Z1037⟩,⟨Z1989,(R Z5605 u91 91),Z1989,Z1989⟩,⟨(R u127 Z2840 127),(R Z6338 u52 52),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3879,(R Z7479 u108 108),(R u65 Z238 65)⟩,⟨Z1239,(R Z5123 u91 91),Z1239,Z1239⟩,⟨Z2155,(R Z5734 u106 106),Z2155,Z2155⟩,⟨(R u63 Z3024 63),(R Z6610 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z491,Z4304,(R (R Z7700 u94 94) u108 108),Z491⟩,⟨Z1470,Z5339,Z1470,Z1470⟩,⟨(R Z2374 u38 38),(R (R (R Z5814 u38 38) u102 102) u124 124),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3247 63),Z6806,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4604 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1733 u38 38),Z5454,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2621 113),(R Z6063 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R (R Z6971 u70 70) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,Z7297,(R u1 Z36 1)⟩,⟨Z1074,(R Z4857 u124 124),Z1074,Z1074⟩,⟨(R u104 Z2065 104),(R (R Z5652 u91 91) u124 124),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 Z2888 104),(R Z6474 u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4014 u38 38) u102 102),Z7591,(R u79 Z328 79)⟩,⟨(R u18 Z1290 18),(R Z5146 u124 124),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2244,(R (R Z5755 u38 38) u102 102),Z2244,Z2244⟩,⟨(R u63 Z3127 63),(R Z6674 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4410,(R (R Z7731 u52 52) u94 94),(R u76 Z594 76)⟩,⟨Z1506,Z5362,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5847 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R (R Z6834 u94 94) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),(R Z4660 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1789,(R (R (R Z5512 u38 38) u91 91) u102 102),Z1789,Z1789⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6099 u70 70),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3536,(R (R Z7004 u70 70) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R (R Z7348 u94 94) u108 108),(R u1 Z91 1)⟩,⟨Z1129,(R Z4888 u106 106),Z1129,Z1129⟩,⟨Z2102,(R (R Z5676 u38 38) u102 102),Z2102,Z2102⟩,⟨(R u49 Z2932 49),(R (R Z6522 u52 52) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4146,(R (R Z7640 u52 52) u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1324,(R (R Z5164 u38 38) u102 102),Z1324,Z1324⟩,⟨Z2319,(R Z5777 u124 124),Z2319,Z2319⟩,⟨Z3190,(R Z6704 u52 52),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z634 15),Z4484,(R Z7766 u52 52),(R u15 Z634 15)⟩,⟨Z1522,Z5381,Z1522,Z1522⟩,⟨(R u113 Z2525 113),Z5982,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3300 127),(R Z6874 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4724 u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1818,Z5543,Z1818,Z1818⟩,⟨(R u113 Z2739 113),(R Z6160 u52 52),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3602,(R Z7057 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3848,(R Z7395 u52 52),(R u20 Z160 20)⟩,⟨(R u88 Z1212 88),Z5098,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2139,Z5711,Z2139,Z2139⟩,⟨Z2979,(R Z6560 u52 52),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),Z4258,(R Z7678 u108 108),(R u65 Z446 65)⟩,⟨(R u20 Z1396 20),Z5313,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2347,(R (R (R Z5797 u38 38) u102 102) u106 106),Z2347,Z2347⟩,⟨Z3224,(R Z6737 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z691,Z4544,(R (R Z7834 u52 52) u108 108),Z691⟩,⟨(R Z1630 u24 24),(R (R Z5401 u106 106) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2541,Z6022,Z2541,Z2541⟩,⟨Z3393,(R Z6919 u70 70),Z3393,Z3393⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4790 u38 38) u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1868 u108 108),Z5565,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2797,(R Z6275 u108 108),Z2797,Z2797⟩,⟨Z3644,Z7114,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3701,Z7161,(R u65 Z23 65)⟩,⟨(R Z1046 u17 17),(R Z4834 u91 91),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u104 Z2004 104),(R (R Z5615 u91 91) u124 124),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2849 127),(R Z6408 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z261,Z3883,Z7485,Z261⟩,⟨Z1248,Z5128,Z1248,Z1248⟩,⟨Z2212,Z5739,Z2212,Z2212⟩,⟨(R u63 Z3037 63),(R Z6619 u52 52),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z502,(R (R Z4334 u38 38) u102 102),(R Z7711 u94 94),Z502⟩,⟨Z1492,(R (R (R Z5343 u38 38) u91 91) u102 102),Z1492,Z1492⟩,⟨Z2390,(R Z5819 u106 106),Z2390,Z2390⟩,⟨(R u127 Z3251 127),Z6816,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4612 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1737 u38 38),Z5465,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2632 113),(R Z6079 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,(R Z6980 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3741,Z7306,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1082 18),Z4862,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u104 Z2075 104),Z5658,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 Z2897 104),(R Z6484 u52 52),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z340 79),Z4032,(R Z7602 u52 52),(R u79 Z340 79)⟩,⟨(R u18 Z1296 18),Z5151,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2250,(R (R (R Z5759 u38 38) u102 102) u124 124),Z2250,Z2250⟩,⟨(R u127 Z3151 127),(R (R Z6680 u52 52) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4420,(R Z7743 u108 108),(R u76 Z605 76)⟩,⟨Z1510,Z5368,Z1510,Z1510⟩,⟨(R Z2475 u40 40),(R Z5851 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3268 63),(R Z6838 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4678,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1798,(R Z5520 u91 91),Z1798,Z1798⟩,⟨(R u49 Z2705 49),(R Z6128 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3542,(R Z7026 u70 70),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,Z7356,(R u65 Z116 65)⟩,⟨(R Z1154 u24 24),Z5077,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2108,Z5681,Z2108,Z2108⟩,⟨(R u113 Z2947 113),Z6535,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4158,Z7646,(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1337 u94 94),(R Z5175 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2328,Z5783,Z2328,Z2328⟩,⟨Z3197,Z6711,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),Z4502,(R Z7784 u52 52),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5385 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),Z5991,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R Z6878 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4732 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1833,Z5548,Z1833,Z1833⟩,⟨Z2750,Z6234,Z2750,Z2750⟩,⟨Z3616,Z7067,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3860,Z7422,(R u76 Z178 76)⟩,⟨(R u88 Z1222 88),Z5104,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2143,(R Z5715 u124 124),Z2143,Z2143⟩,⟨Z2987,Z6567,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z452 65),Z4270,(R Z7682 u52 52),(R u65 Z452 65)⟩,⟨(R u20 Z1403 20),(R (R Z5318 u38 38) u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2352,(R (R (R Z5801 u38 38) u102 102) u106 106),Z2352,Z2352⟩,⟨(R Z3228 u94 94),(R Z6743 u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z704,(R Z4562 u106 106),(R Z7841 u52 52),Z704⟩,⟨(R Z1655 u94 94),(R Z5413 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2549 49),Z6028,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,(R (R Z6929 u52 52) u70 70),Z3399,Z3399⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z4799,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1893 u38 38),(R Z5571 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2803 u102 102),(R Z6283 u52 52),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3651,(R Z7118 u94 94),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R Z7165 u108 108),(R u65 Z27 65)⟩,⟨Z1053,(R (R Z4840 u38 38) u102 102),Z1053,Z1053⟩,⟨(R u104 Z2010 104),(R (R (R Z5621 u38 38) u91 91) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2859,(R Z6438 u52 52),Z2859,Z2859⟩⟩,⟨⟨(R Z272 u38 38),Z3978,Z7572,(R Z272 u38 38)⟩,⟨Z1267,Z5135,Z1267,Z1267⟩,⟨Z2231,Z5747,Z2231,Z2231⟩,⟨Z3087,(R Z6654 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z529 15),Z4376,(R (R Z7723 u94 94) u108 108),(R u15 Z529 15)⟩,⟨(R Z1496 u94 94),Z5352,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5838 u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3255 127),Z6820,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4620 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1761 u102 102),(R (R Z5477 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2636 113),(R Z6087 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3512,(R (R Z6988 u70 70) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3758,(R Z7329 u52 52),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1086,(R (R Z4870 u38 38) u102 102),Z1086,Z1086⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5662,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6495 u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z346 79),Z4046,Z7629,(R u79 Z346 79)⟩,⟨(R u18 Z1303 18),Z5156,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2259,(R Z5769 u106 106),Z2259,Z2259⟩,⟨(R u127 Z3162 127),(R Z6686 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R (R Z4436 u38 38) u91 91) u102 102),Z7757,(R (R u76 Z614 76) u108 108)⟩,⟨Z1514,(R (R Z5373 u38 38) u102 102),Z1514,Z1514⟩,⟨(R u104 Z2494 104),(R Z5860 u124 124),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3272 63),Z6846,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4696,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,(R Z5525 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2717 49),Z6139,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3559,(R (R Z7030 u70 70) u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,Z7361,(R u65 Z127 65)⟩,⟨(R u88 Z1161 88),Z5085,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2125,(R Z5692 u106 106),Z2125,Z2125⟩,⟨(R u113 Z2956 113),Z6547,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4170,Z7651,(R u1 Z415 1)⟩,⟨Z1355,Z5183,Z1355,Z1355⟩,⟨Z2338,(R (R (R Z5789 u38 38) u102 102) u106 106),Z2338,Z2338⟩,⟨Z3201,(R Z6719 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),Z4512,(R Z7791 u52 52),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5389 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6010 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,Z6883,Z3326,Z3326⟩⟩,⟨⟨(R u20 (R u18 Z876 18) 20),(R (R Z4759 u38 38) u102 102),(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨Z1848,(R (R Z5553 u38 38) u102 102),Z1848,Z1848⟩,⟨(R Z2776 u38 38),Z6246,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3620,Z7081,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,Z3864,Z7432,Z194⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5112,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2147,(R (R Z5719 u38 38) u102 102),Z2147,Z2147⟩,⟨Z3009,Z6587,Z3009,Z3009⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4280 u38 38) u102 102),(R Z7686 u52 52),(R Z480 u12 12)⟩,⟨(R u20 Z1412 20),Z5328,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2360,(R (R (R Z5805 u38 38) u102 102) u124 124),Z2360,Z2360⟩,⟨(R u63 Z3234 63),(R Z6774 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4586,(R (R Z7846 u52 52) u108 108),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5418 u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6042 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,(R (R Z6935 u70 70) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R Z969 u91 91),(R Z4813 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1911,(R Z5587 u91 91),Z1911,Z1911⟩,⟨(R u63 Z2808 63),Z6291,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3663,(R Z7126 u94 94),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35298 ok35298)
