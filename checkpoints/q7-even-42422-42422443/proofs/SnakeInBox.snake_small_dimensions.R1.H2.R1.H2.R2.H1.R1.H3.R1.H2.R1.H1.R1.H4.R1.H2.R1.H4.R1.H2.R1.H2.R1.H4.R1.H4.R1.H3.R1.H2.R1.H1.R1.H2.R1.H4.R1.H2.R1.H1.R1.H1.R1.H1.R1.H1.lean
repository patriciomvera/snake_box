import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 111063828348996) (lf 57349)) (node (lf 12953329821) (lf 7822203205952626606120) (lf 12953329821) (lf 12953329821)) (node (lf 1695889) (lf 1004396185324437524) (lf 1695889) (lf 1695889)) (node (lf 16577880243) (lf 7305712368694143107080) (lf 16577880243) (lf 16577880243))) (node (node (lf 9740061023700435124228) (lf 16107462768) (lf 107759119401020) (lf 9740061023700435124228)) (node (lf 129204361715851) (lf 138551351017536) (lf 129204361715851) (lf 129204361715851)) (node (lf 1108007568553853078) (lf 14966636582) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007735) (lf 8707664920497642422284) (lf 1007735) (lf 1007735))) (node (node (lf 1224996691971784712) (lf 9664462864) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772715033) (lf 9298113881832055013440) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 1004423675128807474) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 7305712375291212873748) (lf 3391773) (lf 3391773))) (node (node (lf 12550643867) (lf 136353803845656) (lf 12550643867) (lf 12550643867)) (node (lf 15369674949) (lf 9127583752) (lf 15369674949) (lf 15369674949)) (node (lf 1621357445551800360) (lf 1062960569982378058) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3408207) (lf 8117477209723059650596) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335431) (lf 92369915805720) (lf 14093713490) (lf 1335431)) (node (lf 1315106069256880132) (lf 136350716756008) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410819158163) (lf 909832138022010900) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130775) (lf 8117450172732132589576) (lf 16712130775) (lf 16712130775))) (node (node (lf 9597722763) (lf 105564055797824) (lf 129749620686908) (lf 9597722763)) (node (lf 1071961176664260774) (lf 138552693194836) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357895706) (lf 891817740988891178) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 882782499758440460) (lf 1958079) (lf 1958079))) (node (node (lf 10134659219) (lf 981870486713761816) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 136353669611596) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 105015709433912) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 8707745989688981749780) (lf 3211559) (lf 3211559))) (node (node (lf 51131384569869) (lf 105563585773596) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 945830694914506760) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 129749620686943) (lf 15772246187) (lf 15772246187)) (node (lf 3359067) (lf 108862791794726) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 16644595736) (lf 891810589734125618) (lf 4630683653)) (node (lf 127005338427527) (lf 1134999473396383784) (lf 127005338427527) (lf 127005338427527)) (node (lf 7852499029) (lf 1004393987374891044) (lf 7852499029) (lf 7852499029)) (node (lf 8389615675) (lf 6567707499954620760076) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321394720907) (lf 117660831187030) (lf 1062957271984472132) (lf 86321394720907)) (node (lf 12416606357) (lf 136351119409198) (lf 12416606357) (lf 12416606357)) (node (lf 53332555816989) (lf 13154902084) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162371) (lf 76973599424524) (lf 3162371) (lf 3162371))) (node (node (lf 10182981046451145187332) (lf 622616) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 532543) (lf 136353267056718) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 1004413780731969604) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 11006345252) (lf 3522871) (lf 3522871))) (node (node (lf 990878240020267148) (lf 9298023790048298139676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129207314768011) (lf 860280996711710732) (lf 129207314768011) (lf 129207314768011)) (node (lf 138554371817700) (lf 630578722407284744) (lf 138554371817700) (lf 138554371817700)) (node (lf 3490145) (lf 7453367404769078444074) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4765048839) (lf 1134999476013858856) (lf 882806689014251576) (lf 4765048839)) (node (lf 57728185999369) (lf 105565599039546) (lf 57728185999369) (lf 57728185999369)) (node (lf 990909030104334484) (lf 1004411579561197604) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329366077) (lf 91268860657676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9731956875) (lf 9663873040) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 981886979791339578) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718491165) (lf 15839518828) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178765) (lf 7748398204264028389396) (lf 3178765) (lf 3178765))) (node (node (lf 12282159239) (lf 1135009369000722456) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231119008) (lf 1135026961187078234) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449944167) (lf 1004418178912763974) (lf 7449944167) (lf 7449944167)) (node (lf 3227973) (lf 828752499174735908) (lf 3227973) (lf 3227973))) (node (node (lf 1564823) (lf 1134992876326617116) (lf 1564823) (lf 1564823)) (node (lf 12249052438445024641036) (lf 945860934504169484) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1974385) (lf 7231889363602151653384) (lf 1974385) (lf 1974385)) (node (lf 3260781) (lf 108863999754296) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 548869) (lf 3416479) (lf 13154287684) (lf 548869)) (node (lf 319523) (lf 9297996775047603634216) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 801722101760671764) (lf 1728595) (lf 1728595)) (node (lf 1126035163082014898) (lf 801715507442368520) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 92918464454791) (lf 16912449603) (lf 108858631045180) (lf 92918464454791)) (node (lf 1053937981793255562) (lf 14630469708) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6510272537) (lf 1004411579695415334) (lf 6510272537) (lf 6510272537)) (node (lf 2105591) (lf 8707691942095406694412) (lf 2105591) (lf 2105591))) (node (node (lf 9731940489) (lf 837748701971038224) (lf 9731940489) (lf 9731940489)) (node (lf 12416639145) (lf 1117012567240949824) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450695200) (lf 105015306780722) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3359007) (lf 801722104512135188) (lf 3359007) (lf 3359007))) (node (node (lf 12550627467) (lf 136355548889112) (lf 12550627467) (lf 12550627467)) (node (lf 47834057990151) (lf 860288693024784392) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 115455701016658) (lf 7315742763) (lf 7315742763)) (node (lf 3162451) (lf 945846089486581796) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1597579) (lf 100066497314840) (lf 129757136912476) (lf 1597579)) (node (lf 1026913085091496068) (lf 7896161319033439420456) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8929206032956583854226) (lf 1004418175557320724) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 8117477194329896861704) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 13087014988) (lf 8707755023276515573828) (lf 11476787339)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 1004418177033715754) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067553) (lf 891789699013197836) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013723795) (lf 11274616856) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 119853210615884) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 108864469516348) (lf 1876131) (lf 1876131)) (node (lf 3260715) (lf 909808495569223700) (lf 3260715) (lf 3260715))) (node (node (lf 85837127663781805736230924) (lf 117658213859356) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613961) (lf 1004423672310235144) (lf 1613961) (lf 1613961)) (node (lf 62129722712141) (lf 5460866824533992112136) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490139) (lf 11141021734) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074084997) (lf 878301993364799516) (lf 909824989048946738) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 116559910174766) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7852433429) (lf 12819136548) (lf 7852433429) (lf 7852433429)) (node (lf 16980599003) (lf 666609717644263436) (lf 16980599003) (lf 16980599003))) (node (node (lf 79174300680324) (lf 1135024766928781398) (lf 108859436630086) (lf 79174300680324)) (node (lf 12349489316) (lf 1117010367009701934) (lf 12349489316) (lf 12349489316)) (node (lf 68725718605901) (lf 14966898758) (lf 68725718605901) (lf 68725718605901)) (node (lf 3285391) (lf 6567779561946705330196) (lf 3285391) (lf 3285391))) (node (node (lf 10537312389) (lf 14630469656) (lf 10537312389) (lf 10537312389)) (node (lf 1581247) (lf 1117012568583127124) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 1004423676336767044) (lf 7047258149) (lf 7047258149)) (node (lf 3178813) (lf 115459727441956) (lf 3178813) (lf 3178813))) (node (node (lf 188431) (lf 981870486714155036) (lf 188431) (lf 188431)) (node (lf 1053962173196812426) (lf 860285394758287372) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 7231790284410349322248) (lf 7584210991) (lf 7584210991)) (node (lf 3195235) (lf 93466273841194) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 8707773031077955321912) (lf 13355786375)) (node (lf 101716168319113) (lf 12483035194) (lf 101716168319113) (lf 101716168319113)) (node (lf 7986667603) (lf 945846088077295652) (lf 7986667603) (lf 7986667603)) (node (lf 114852675792889672121417788) (lf 101164465455116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11745222795) (lf 79171279847440) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 1135009369001033786) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733455517) (lf 860288695843356722) (lf 121510733455517) (lf 121510733455517)) (node (lf 3375377) (lf 97866467393556) (lf 3375377) (lf 3375377))) (node (node (lf 31337759285257) (lf 105559559241752) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 1135043461646352496) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 108858631249990) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 90166933291044) (lf 3162439) (lf 3162439))) (node (node (lf 8191210140627507527822) (lf 100066832859176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 61028197556295) (lf 1004423672578670604) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723052) (lf 97865662087176) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3375473) (lf 12348883000) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 13288407110) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 7896071247040891846696) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222141603906) (lf 860288693830090772) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1675403390463279188) (lf 8707691939896383438856) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 9731907717) (lf 136352529498158) (lf 111057654333500) (lf 9731907717)) (node (lf 25841409253391) (lf 16912449612) (lf 25841409253391) (lf 25841409253391)) (node (lf 1549291054145634328) (lf 1062972118746890278) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056439) (lf 945832893065166860) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1117010364996435984) (lf 1204243) (lf 1204243)) (node (lf 136901614297257) (lf 1117024661869035584) (lf 136901614297257) (lf 136901614297257)) (node (lf 827459) (lf 891817741928415288) (lf 827459) (lf 827459)) (node (lf 3522847) (lf 882786895388966932) (lf 3522847) (lf 3522847))) (node (node (lf 1286173) (lf 7084306414808068325404) (lf 1286173) (lf 1286173)) (node (lf 12027736550504384708614) (lf 1004410478170505224) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 115456506216511) (lf 16040960235) (lf 16040960235)) (node (lf 3342675) (lf 90167738957860) (lf 3342675) (lf 3342675)))) (node (node (node (lf 872488965) (lf 113262784528408) (lf 15838642284) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 1117009267095404584) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5704933445) (lf 105013293416468) (lf 5704933445) (lf 5704933445)) (node (lf 17181909238) (lf 8707809033486695284744) (lf 17181909238) (lf 17181909238))) (node (node (lf 13624500363) (lf 138551552344140) (lf 909834884653596740) (lf 13624500363)) (node (lf 12550856883) (lf 16107044960) (lf 12550856883) (lf 12550856883)) (node (lf 8191345281055680184474) (lf 122606955954218) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657838145) (lf 909804097522712588) (lf 8657838145) (lf 8657838145))) (node (node (lf 14161436819) (lf 963862685005709336) (lf 14161436819) (lf 14161436819)) (node (lf 1126004372998013082) (lf 138546787385420) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892515) (lf 122610311200828) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 990873288862040084) (lf 3506479) (lf 3506479))) (node (node (lf 88521223348365) (lf 138548935098396) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829174317131) (lf 1062924286098661384) (lf 58829174317131) (lf 58829174317131)) (node (lf 13429734148749317144652) (lf 630578718649188360) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3277149) (lf 11408998442) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13221601413) (lf 136352529350684) (lf 945853786067976242) (lf 13221601413)) (node (lf 22542605918217) (lf 105565330604086) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135043605) (lf 1004400584444756004) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 7231862344203410636812) (lf 16846250203) (lf 16846250203))) (node (node (lf 1171471) (lf 16644333664) (lf 1062960570519355466) (lf 1171471)) (node (lf 1499191) (lf 136351656280118) (lf 1499191) (lf 1499191)) (node (lf 68725987057749) (lf 14966997074) (lf 68725987057749) (lf 68725987057749)) (node (lf 3350935) (lf 8707601874500905631764) (lf 3350935) (lf 3350935))) (node (node (lf 954848892909928580) (lf 16912449560) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11806492703664705601592) (lf 1117024663211212884) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 1062972120760156228) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 11006804004) (lf 3408193) (lf 3408193))) (node (node (lf 1319055) (lf 8043735265026314502172) (lf 1319055) (lf 1319055)) (node (lf 42336231399437) (lf 122604942229516) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 8707529810309797806088) (lf 16175194319) (lf 16175194319)) (node (lf 3342691) (lf 111062620389426) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355901063) (lf 13825761358) (lf 990893080876646456) (lf 13355901063)) (node (lf 101166412513416) (lf 12885524544) (lf 101166412513416) (lf 101166412513416)) (node (lf 103367511432038389123694614) (lf 105014367158308) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140754468946156) (lf 111060070252556) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 13892968591) (lf 1116978479158755344) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 1135012667535753280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510666338460) (lf 891817741525762098) (lf 121510666338460) (lf 121510666338460)) (node (lf 3391763) (lf 108861583835156) (lf 3391763) (lf 3391763))) (node (node (lf 84626873552489231146975240) (lf 116553870311448) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1663171) (lf 860268901815189512) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 108864469893190) (lf 16577781927) (lf 16577781927)) (node (lf 3293511) (lf 7748515306650433257508) (lf 3293511) (lf 3293511))) (node (node (lf 6509830173) (lf 113260972589096) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339913230) (lf 1062972117002059788) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140753663541484) (lf 108860778528776) (lf 140753663541484) (lf 140753663541484)) (node (lf 3539313) (lf 13288128572) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335429) (lf 963877532305375248) (lf 13556842570) (lf 1335429)) (node (lf 1315073083908046852) (lf 954855485617045544) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 120410953392339) (lf 1004410478975811604) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986798647) (lf 1062924286098374664) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885787659) (lf 963877535123947578) (lf 115456506216508) (lf 2885787659)) (node (lf 91277957943849737030778894) (lf 117661971955796) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133398278219) (lf 860285396771553322) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 7305793435686459179020) (lf 2023663) (lf 2023663))) (node (node (lf 5570207763) (lf 837755296490422296) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184553) (lf 136353266909260) (lf 136902151184553) (lf 136902151184553)) (node (lf 876579) (lf 945860937456959544) (lf 876579) (lf 876579)) (node (lf 3260709) (lf 7453367392674450538516) (lf 3260709) (lf 3260709))) (node (node (lf 33537319477269) (lf 756690505747988508) (lf 33537319477269) (lf 33537319477269)) (node (lf 13893165191) (lf 909832137216704520) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 1062970471157170268) (lf 16040943819) (lf 16040943819)) (node (lf 3211609) (lf 97867675353126) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1409392645) (lf 119859854393368) (lf 8707746006181656166450) (lf 1409392645)) (node (lf 100616656707719) (lf 9298122875837170237480) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327135158341) (lf 1062972117538930708) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754200477880) (lf 1062924286098735112) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 42332338626571) (lf 963886881576763476) (lf 990899677141106756) (lf 42332338626571)) (node (lf 16308986035) (lf 138554572243056) (lf 16308986035) (lf 16308986035)) (node (lf 1810525) (lf 14966784056) (lf 1810525) (lf 1810525)) (node (lf 17249018097) (lf 8707809035685718540300) (lf 17249018097) (lf 17249018097))) (node (node (lf 83418980732527781374738436) (lf 11677319192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723570860061) (lf 1117009269645541454) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 14966227004) (lf 1990851) (lf 1990851)) (node (lf 3309875) (lf 747687702123823140) (lf 3309875) (lf 3309875))) (node (node (lf 720662262378037388) (lf 9297996768450533867548) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99739700883462732043010058) (lf 666609717040283660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1135039063399416036) (lf 7748263089678137262088) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375457) (lf 11409358890) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7231862348606289805445) (lf 11274838056) (lf 97864320352306) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 12214599734) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330671253) (lf 882795693293994020) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072701) (lf 8117306059743079727116) (lf 2072701) (lf 2072701))) (node (node (lf 5301739535) (lf 136355549569136) (lf 120954064535644) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 1116998273186922554) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057693) (lf 1564776) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211529) (lf 6567806583544469602324) (lf 3211529) (lf 3211529))) (node (node (lf 5838659603) (lf 136351656099864) (lf 5838659603) (lf 5838659603)) (node (lf 106115624272032) (lf 136353803927638) (lf 106115624272032) (lf 106115624272032)) (node (lf 15906676901) (lf 909835982755938374) (lf 15906676901) (lf 15906676901)) (node (lf 3522881) (lf 8117369123332002562084) (lf 3522881) (lf 3522881))) (node (node (lf 1269903) (lf 981870487116922908) (lf 1269903) (lf 1269903)) (node (lf 59929625468997) (lf 891789698409218060) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911055) (lf 738665109706276872) (lf 16040911055) (lf 16040911055)) (node (lf 3309929) (lf 129754318340146) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13745036271621) (lf 14362894422) (lf 891820483057057852) (lf 13745036271621)) (node (lf 10994736874783047434250) (lf 119859653066816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804116066455) (lf 1062972118612672548) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754468831452) (lf 129751768203276) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 18143082815497) (lf 9664299024) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653868811560468630) (lf 7896161332227578953792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 945860937054306354) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 9932963860) (lf 3293461) (lf 3293461))) (node (node (lf 3959644179) (lf 138546787221528) (lf 3959644179) (lf 3959644179)) (node (lf 11953868503918561476612) (lf 1004392885984198664) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1621357445551800420) (lf 990902975072010314) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293515) (lf 7748524313849688014884) (lf 3293515) (lf 3293515))) (node (node (lf 4362346513) (lf 11275075624) (lf 4362346513) (lf 4362346513)) (node (lf 16040714439) (lf 1004392886789505044) (lf 16040714439) (lf 16040714439)) (node (lf 7852679251) (lf 9127657480) (lf 7852679251) (lf 7852679251)) (node (lf 3277173) (lf 852028) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 120959433146436) (lf 90117)) (node (lf 12953329809) (lf 1116992774420742184) (lf 12953329809) (lf 12953329809)) (node (lf 16174932113) (lf 12819005460) (lf 16174932113) (lf 16174932113)) (node (lf 16846315731) (lf 7453286321284087955464) (lf 16846315731) (lf 16846315731))) (node (node (lf 9740061028098481635332) (lf 16107724912) (lf 1062957271447273532) (lf 9740061028098481635332)) (node (lf 129205167022219) (lf 13825065036) (lf 129205167022219) (lf 129205167022219)) (node (lf 9076798001593970114710) (lf 1004400584578973734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 7231952416195958210572) (lf 1007727) (lf 1007727))) (node (node (lf 1224996691971768328) (lf 16644177936) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953443865) (lf 963875879816708160) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827035) (lf 105015306682418) (lf 1827035) (lf 1827035)) (node (lf 3473693) (lf 7453286327881157722132) (lf 3473693) (lf 3473693))) (node (node (lf 14698127515) (lf 136354072313880) (lf 14698127515) (lf 14698127515)) (node (lf 14295801989) (lf 14966390792) (lf 14295801989) (lf 14295801989)) (node (lf 1621357445551783976) (lf 122609103437898) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3457359) (lf 8707773020082839044132) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597575) (lf 1335320) (lf 129756465823826) (lf 1597575)) (node (lf 11342749829) (lf 1134999473396219944) (lf 11342749829) (lf 11342749829)) (node (lf 8929206034056162730178) (lf 909808494965243924) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 8707745983091911983112) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403029131) (lf 136352529645632) (lf 7453376426261984362564) (lf 10403029131)) (node (lf 1071961176664260750) (lf 14362083414) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733439179) (lf 891806191083634730) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445859000902036996286) (lf 8707745985290935238668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10403094675) (lf 85768349646872) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949035) (lf 1135023662652096588) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 122607895478328) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 882786898610257940) (lf 3326247) (lf 3326247))) (node (node (lf 85837127537679366701088780) (lf 10469605404) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630405) (lf 1004418174752014344) (lf 1630405) (lf 1630405)) (node (lf 9224444023324234301610) (lf 12818743400) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391835) (lf 115459861659686) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 138551552344088) (lf 891810590539431986) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 105564793733166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241820693) (lf 860280998322323492) (lf 6241820693) (lf 6241820693)) (node (lf 8255135803) (lf 7231790286609372577804) (lf 8255135803) (lf 8255135803))) (node (node (lf 86321394720901) (lf 1080981571400237142) (lf 8707773038774536716358) (lf 86321394720901)) (node (lf 12013838485) (lf 927837187193028654) (lf 12013838485) (lf 12013838485)) (node (lf 51133398294605) (lf 13154115652) (lf 51133398294605) (lf 51133398294605)) (node (lf 3187075) (lf 1062926485658894348) (lf 3187075) (lf 3187075))) (node (node (lf 10537312403) (lf 13825064984) (lf 10537312403) (lf 10537312403)) (node (lf 516155) (lf 1135043459364651086) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 945863679390810175) (lf 7315726437) (lf 7315726437)) (node (lf 3211577) (lf 107763145932836) (lf 3211577) (lf 3211577))) (node (node (lf 990879889489035404) (lf 927827290380402716) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1053962173398212802) (lf 765688908842614796) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554573168868) (lf 81372987424776) (lf 138554573168868) (lf 138554573168868)) (node (lf 3514795) (lf 891806192492920874) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 11678277678) (lf 8707746009480191049784) (lf 9597689991)) (node (lf 101716168335525) (lf 12482871354) (lf 101716168335525) (lf 101716168335525)) (node (lf 120960574849172) (lf 909832139095752740) (lf 120960574849172) (lf 120960574849172)) (node (lf 68727329235005) (lf 8707610877302113878028) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9731956871) (lf 783705503086870544) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957911) (lf 1117012566838296634) (lf 101717107957911) (lf 101717107957911)) (node (lf 105181121531399715726983244) (lf 1564788) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3244301) (lf 8117333085738890510356) (lf 3244301) (lf 3244301))) (node (node (lf 14429642887) (lf 927847081589604376) (lf 14429642887) (lf 14429642887)) (node (lf 1597507) (lf 1135043460169957466) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 990900776048754758) (lf 7986815079) (lf 7986815079)) (node (lf 3260741) (lf 882795691481989156) (lf 3260741) (lf 3260741))) (node (node (lf 1826967) (lf 1117024659453116444) (lf 1826967) (lf 1826967)) (node (lf 12249124504285601153036) (lf 945832893937762316) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856946281) (lf 8117333079141820743688) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309933) (lf 111063023042616) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 155655) (lf 3539325) (lf 111063962566726) (lf 155655)) (node (lf 352291) (lf 864783492532666408) (lf 352291) (lf 352291)) (node (lf 63227757764691) (lf 860285395295158292) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724936101522781798484) (lf 8707664918298619166728) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731907719) (lf 16913031292) (lf 108859436351548) (lf 9731907719)) (node (lf 1053944578863022218) (lf 786508) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510256153) (lf 1004413778718703654) (lf 6510256153) (lf 6510256153)) (node (lf 2105583) (lf 828739305035202572) (lf 2105583) (lf 2105583))) (node (node (lf 10805715085) (lf 864770299735310352) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 1080969471202164800) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 122607492825138) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 8707664924895688933396) (lf 3408159) (lf 3408159))) (node (node (lf 14698111115) (lf 138555109113880) (lf 14698111115) (lf 14698111115)) (node (lf 12027736550504854511682) (lf 1004403881100640264) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449960523) (lf 1062964973599031378) (lf 7449960523) (lf 7449960523)) (node (lf 3195219) (lf 990882084955062308) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1597587) (lf 105564055535640) (lf 14764900444) (lf 1597587)) (node (lf 1368103) (lf 8043735271623384268840) (lf 1368103) (lf 1368103)) (node (lf 8929206034056095482002) (lf 990896931314827284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 8707773004689676255240) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624270987) (lf 131954482479180) (lf 891820486144081988) (lf 13624270987)) (node (lf 11289668611578869858322) (lf 14630518874) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003407855819) (lf 1004423674591936554) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 8707754992490189996044) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161207443) (lf 864783491727163416) (lf 14161207443) (lf 14161207443)) (node (lf 855786745484361882) (lf 136354072313932) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 122608834625596) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 8707773011286746021908) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 10469769244) (lf 86322065875085) (lf 86322065875085)) (node (lf 13289160840) (lf 105012488110088) (lf 13289160840) (lf 13289160840)) (node (lf 68726792478797) (lf 6272523563778688778248) (lf 68726792478797) (lf 68726792478797)) (node (lf 3539291) (lf 882796790993616934) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221568645) (lf 89620667269148) (lf 8117513246216660074546) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 11677728814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672045637) (lf 11006631972) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 8707529812508821061644) (lf 16980598971) (lf 16980598971))) (node (node (lf 85771571798154) (lf 119859854442586) (lf 8707809069770579001418) (lf 85771571798154)) (node (lf 12349489300) (lf 136351119573038) (lf 12349489300) (lf 12349489300)) (node (lf 51133398229021) (lf 13557555274) (lf 51133398229021) (lf 51133398229021)) (node (lf 3293443) (lf 7231862348601457147924) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670533) (lf 786456) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564859) (lf 9298140914424935563348) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 107764958167108) (lf 7852630117) (lf 7852630117)) (node (lf 3277117) (lf 120957285662756) (lf 3277117) (lf 3277117))) (node (node (lf 86441664369572614215221262) (lf 85768350040092) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 801717705861644300) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 7748299118475156291592) (lf 7449731119) (lf 7449731119)) (node (lf 3228003) (lf 101167015591986) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 945857083797553208) (lf 11208351879)) (node (lf 828755251310133384) (lf 131953878499386) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5839151127) (lf 1004418176631062564) (lf 5839151127) (lf 5839151127)) (node (lf 139105067180253) (lf 9395732492) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13892706443) (lf 136349105717264) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 1135043458022473786) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 1004403883919212594) (lf 139103053766813) (lf 139103053766813)) (node (lf 3457297) (lf 101165002326036) (lf 3457297) (lf 3457297))) (node (node (lf 1677893641) (lf 1080969471201902616) (lf 1677893641) (lf 1677893641)) (node (lf 680003) (lf 122609640030271) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 1062958376529264710) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 1062939679261163556) (lf 3211591) (lf 3211591))) (node (node (lf 2214830105) (lf 102265856147496) (lf 2214830105) (lf 2214830105)) (node (lf 43435743043599) (lf 105012756545548) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200706664) (lf 101164197019656) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3457393) (lf 129754720993336) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 129755660517446) (lf 1106053)) (node (lf 1400995) (lf 864783493874843688) (lf 1400995) (lf 1400995)) (node (lf 102157552558725185994768402) (lf 1004403881905946644) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936101522781798484) (lf 882780298319200264) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11342520453) (lf 864791194952532022) (lf 1062960569982206012) (lf 11342520453)) (node (lf 61026049810471) (lf 13825212494) (lf 61026049810471) (lf 61026049810471)) (node (lf 189121772027928) (lf 122606687518758) (lf 189121772027928) (lf 189121772027928)) (node (lf 2056431) (lf 990868890009960460) (lf 2056431) (lf 2056431))) (node (node (lf 1543675923) (lf 136349106307088) (lf 1543675923) (lf 1543675923)) (node (lf 12953526441) (lf 9298239982621621616704) (lf 12953526441) (lf 12953526441)) (node (lf 876647) (lf 891813887665029176) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 81370840268820) (lf 3178789) (lf 3178789))) (node (node (lf 33537051025429) (lf 756690504405811228) (lf 33537051025429) (lf 33537051025429)) (node (lf 98531217821735768159698950) (lf 891817738707189768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846266603) (lf 115461539659858) (lf 16846266603) (lf 16846266603)) (node (lf 3424599) (lf 1062939679798427684) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 116561319460888) (lf 882803388063383602) (lf 1409359877)) (node (lf 100617059377319) (lf 9298113868637915480104) (lf 100617059377319) (lf 100617059377319)) (node (lf 7852433491) (lf 81370840555540) (lf 7852433491) (lf 7852433491)) (node (lf 140754200477880) (lf 945830696323792904) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7453250302387237781643) (lf 963883583041880142) (lf 8117513256112264724548) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 2031712) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 12819251250) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050873) (lf 8707773006888699510796) (lf 17249050873) (lf 17249050873))) (node (node (lf 1220629) (lf 92365419511832) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 136355548889164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 12818645052) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 8707854076080038838292) (lf 3162419) (lf 3162419))) (node (node (lf 121506840682645) (lf 1116992773615435804) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979623499) (lf 105012488208392) (lf 58829979623499) (lf 58829979623499)) (node (lf 13429788191944845590604) (lf 7231754255613330292744) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3293533) (lf 107763548586026) (lf 3293533) (lf 3293533)))) (node (node (node (lf 11074183301) (lf 1134996726765027356) (lf 990889781536456754) (lf 11074183301)) (node (lf 57727112241189) (lf 12214435894) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510330785989) (lf 828752497765449764) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846250171) (lf 7305649320498383061004) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140973579) (lf 16644595808) (lf 990907373722501202) (lf 1140973579)) (node (lf 31339772796967) (lf 1117005969499996214) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767837) (lf 14765514844) (lf 53332555767837) (lf 53332555767837)) (node (lf 3482023) (lf 91269397528596) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 927837185984806936) (lf 1237015) (lf 1237015)) (node (lf 96718788228421268288241696) (lf 981902372954128470) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 107764958265412) (lf 7852564517) (lf 7852564517)) (node (lf 3440961) (lf 7305712384087305895972) (lf 3440961) (lf 3440961))) (node (node (lf 1564833) (lf 954848889352650780) (lf 1564833) (lf 1564833)) (node (lf 59929625469003) (lf 882782499154460684) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194287) (lf 666607519426314248) (lf 16175194287) (lf 16175194287)) (node (lf 3178857) (lf 115460666966066) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 13826023502) (lf 1062950674377801784) (lf 13356032135)) (node (lf 101166412497032) (lf 113262583201856) (lf 101166412497032) (lf 101166412497032)) (node (lf 135804116164807) (lf 90166933577764) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754468946140) (lf 115458116829196) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 7600842263877932630150) (lf 92368640737296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 7822347334334842257472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763703452) (lf 1004411580500721714) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178773) (lf 111060607123476) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 117653516156952) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 666607518017028104) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 122608835002438) (lf 15503777959) (lf 15503777959)) (node (lf 3342663) (lf 8117450188125295378468) (lf 3342663) (lf 3342663))) (node (node (lf 2214797329) (lf 116559507521576) (lf 2214797329) (lf 2214797329)) (node (lf 13893198023) (lf 122604942688268) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 111059801817096) (lf 1990771) (lf 1990771)) (node (lf 3178869) (lf 13556596796) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1597573) (lf 107212048171024) (lf 129755928952906) (lf 1597573)) (node (lf 1315106069458231330) (lf 963862685006004264) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 133605092925651) (lf 891817739512496148) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986667575) (lf 74774575808520) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033271307) (lf 107214866743354) (lf 120953259130940) (lf 5033271307)) (node (lf 131403384971431) (lf 14227865684) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033349713947) (lf 860288695306485802) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023647) (lf 7453367388276404027404) (lf 2023647) (lf 2023647))) (node (node (lf 5570256915) (lf 864776894657298456) (lf 5570256915) (lf 5570256915)) (node (lf 1116998273120780456) (lf 963886874261880908) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942147) (lf 1004418177973239864) (lf 942147) (lf 942147)) (node (lf 3309861) (lf 7748515297854340235284) (lf 3309861) (lf 3309861))) (node (node (lf 33537050976269) (lf 9297915703657241051164) (lf 33537050976269) (lf 33537050976269)) (node (lf 15503909063) (lf 909801897895477256) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 1062970465587028060) (lf 16040943787) (lf 16040943787)) (node (lf 3277145) (lf 101166210285606) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483134469) (lf 13087014936) (lf 7453376416366379712562) (lf 2483134469)) (node (lf 127005875314855) (lf 981877084186689576) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734814781461) (lf 105013293514772) (lf 46734814781461) (lf 46734814781461)) (node (lf 17181909176) (lf 1062924286635638792) (lf 17181909176) (lf 17181909176))) (node (node (lf 42333143965709) (lf 116561319559252) (lf 990899677946413124) (lf 42333143965709)) (node (lf 133603213598867) (lf 16913465468) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555817045) (lf 1564732) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018049) (lf 990868890815528972) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182981046451145187346) (lf 12214255640) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 68723839311901) (lf 963883576398102606) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 891820484734795844) (lf 1990819) (lf 1990819)) (node (lf 3326259) (lf 93469494558756) (lf 3326259) (lf 3326259))) (node (node (lf 8117288054694580748428) (lf 864776895462899740) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291179273090748661770) (lf 860277698176778252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135039063399416036) (lf 8117197971152999383048) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408225) (lf 129753781469226) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 13087604776) (lf 909828284765143096) (lf 1105927)) (node (lf 31338833158153) (lf 131953610063926) (lf 31338833158153) (lf 31338833158153)) (node (lf 120960574963908) (lf 1004410480049553444) (lf 120960574963908) (lf 120960574963908)) (node (lf 68727732084845) (lf 738667311682322444) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5301723147) (lf 138555109113923) (lf 129750157590632) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 136351924715578) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556749) (lf 852063) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260681) (lf 7231889370199221420052) (lf 3260681) (lf 3260681))) (node (node (lf 5838921751) (lf 864793387331960856) (lf 5838921751) (lf 5838921751)) (node (lf 140750441922744) (lf 1117024663345430614) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369543845) (lf 1004413780866187334) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 801730900605157412) (lf 3547567) (lf 3547567))) (node (node (lf 1564827) (lf 1117012564825030684) (lf 1564827) (lf 1564827)) (node (lf 51132458639373) (lf 1004411577950584844) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911023) (lf 738665112659066888) (lf 16040911023) (lf 16040911023)) (node (lf 3342697) (lf 11946328114) (lf 3342697) (lf 3342697)))) (node (node (node (lf 22541129293829) (lf 14631067738) (lf 909834881834975292) (lf 22541129293829)) (node (lf 10994736881380117200906) (lf 12885688384) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568553951430) (lf 105014367256612) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056891) (lf 9396191244) (lf 1056891) (lf 1056891))) (node (node (lf 10035172900632860393480) (lf 113259361976336) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1515577) (lf 954868680561950784) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 945853784658690098) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 129752305074196) (lf 3326229) (lf 3326229))) (node (node (lf 6107389979) (lf 136353266909208) (lf 6107389979) (lf 6107389979)) (node (lf 11953940561512599404548) (lf 1004393985495842824) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282160193960349040680) (lf 1004423676739420234) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391821) (lf 891802893152731172) (lf 3391821) (lf 3391821))) (node (node (lf 6509830161) (lf 131952670539816) (lf 6509830161) (lf 6509830161)) (node (lf 13893165199) (lf 1004393986301149204) (lf 13893165199) (lf 13893165199)) (node (lf 7852679219) (lf 129751499767816) (lf 7852679219) (lf 7852679219)) (node (lf 3309941) (lf 15838576700) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 13154189380) (lf 155653)) (node (lf 105563922071696) (lf 7084387486198430908456) (lf 105563922071696) (lf 105563922071696)) (node (lf 1974417) (lf 9932890132) (lf 1974417) (lf 1974417)) (node (lf 16846315699) (lf 7748434226463977652232) (lf 16846315699) (lf 16846315699))) (node (node (lf 9740061028098951421958) (lf 2031779) (lf 107759924707388) (lf 9740061028098951421958)) (node (lf 837765199679471754) (lf 14227767372) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510272597) (lf 1004403883113906214) (lf 6510272597) (lf 6510272597)) (node (lf 115457138689183988937637950) (lf 7453313345080875483148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731956877) (lf 138548129792016) (lf 9731956877) (lf 9731956877)) (node (lf 1405158271937216536) (lf 8855401031261475225664) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1827031) (lf 1062954527366152242) (lf 1827031) (lf 1827031)) (node (lf 3490077) (lf 7748434233061047418900) (lf 3490077) (lf 3490077))) (node (node (lf 12550627475) (lf 1135026961187029016) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 860285394489851912) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 1004423677276291154) (lf 1925227) (lf 1925227)) (node (lf 3490127) (lf 945846088681275428) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1204363) (lf 1597464) (lf 14093811794) (lf 1204363)) (node (lf 15369314469) (lf 7822347321140702724136) (lf 15369314469) (lf 15369314469)) (node (lf 8043744303020015894674) (lf 1004413777510744084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 882780301540491272) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476770955) (lf 1135012670153392192) (lf 7748524331441874059332) (lf 11476770955)) (node (lf 1071961176664227982) (lf 131955757547606) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139091) (lf 909832139498405930) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 882782500563746828) (lf 2105473) (lf 2105473))) (node (node (lf 12013707411) (lf 136349911056408) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 117654187327564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 122608700391484) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 891794097059708948) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736280084) (lf 113260167282716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13356277897) (lf 990896930509520904) (lf 13356277897) (lf 13356277897)) (node (lf 1941613) (lf 129755190820972) (lf 1941613) (lf 1941613)) (node (lf 3440987) (lf 11140923430) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9463472261) (lf 878294296783290396) (lf 8117477217419641045042) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 11677564974) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7852433477) (lf 1004396186398179364) (lf 7852433477) (lf 7852433477)) (node (lf 16980599027) (lf 7305577262904345001996) (lf 16980599027) (lf 16980599027))) (node (node (lf 702640716170477700) (lf 136353804476502) (lf 945864780378947654) (lf 702640716170477700)) (node (lf 12416491669) (lf 1117005968963125294) (lf 12416491669) (lf 12416491669)) (node (lf 68725718605909) (lf 14966882372) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195139) (lf 6272631656766815633428) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 14227767320) (lf 117108525670547) (lf 117108525670547)) (node (lf 516151) (lf 1117010369559838804) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 1004418178778546244) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 108862657576996) (lf 3359035) (lf 3359035))) (node (node (lf 270351) (lf 954848888547278876) (lf 270351) (lf 270351)) (node (lf 981897982089117834) (lf 12818939916) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 6567707497755597504520) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 945849388021465130) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134560903) (lf 12215148598) (lf 882806689819557944) (lf 10134560903)) (node (lf 92919941079177) (lf 113262180548666) (lf 92919941079177) (lf 92919941079177)) (node (lf 1761367) (lf 909817291058266148) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 93467883945996) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11745239183) (lf 819734300642705424) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669491) (lf 9298140900131284402234) (lf 135802102669491) (lf 135802102669491)) (node (lf 105181121531399715726983196) (lf 950367) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3293453) (lf 765693307493105684) (lf 3293453) (lf 3293453))) (node (node (lf 14429905047) (lf 954868679756480536) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 136355548889184) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1004423676470984774) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 909817289648865316) (lf 3293509) (lf 3293509))) (node (node (lf 1564815) (lf 1135043456009207836) (lf 1564815) (lf 1564815)) (node (lf 12249124504285601103884) (lf 1004418175020449804) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 70926084186217) (lf 8707628889501600137224) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342701) (lf 115461069619256) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 115462009143366) (lf 155659)) (node (lf 417827) (lf 7600923341861002149928) (lf 417827) (lf 417827)) (node (lf 63228026216531) (lf 801722103908155412) (lf 63228026216531) (lf 63228026216531)) (node (lf 1675407238955417700) (lf 801715508247674888) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 11342520455) (lf 963877534318641198) (lf 945866977925742652) (lf 11342520455)) (node (lf 8633913991695749628042) (lf 16107044940) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 189122443133012) (lf 1004418176765280294) (lf 189122443133012) (lf 189122443133012)) (node (lf 2105567) (lf 882782497342455820) (lf 2105567) (lf 2105567))) (node (node (lf 10805715081) (lf 1116998270368350224) (lf 10805715081) (lf 10805715081)) (node (lf 106115288719529) (lf 136352327532608) (lf 106115288719529) (lf 106115288719529)) (node (lf 876645) (lf 882806688410271800) (lf 876645) (lf 876645)) (node (lf 3473695) (lf 801722105317441556) (lf 3473695) (lf 3473695))) (node (node (lf 14698373275) (lf 92369446043676) (lf 14698373275) (lf 14698373275)) (node (lf 12027664488512300269574) (lf 105012487749640) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255266891) (lf 1062964968028889170) (lf 8255266891) (lf 8255266891)) (node (lf 3277139) (lf 8707854084876131860516) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7158066364012550996100) (lf 10939367448) (lf 15838576744) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 954855486422417448) (lf 30239724216359) (lf 30239724216359)) (node (lf 1744981) (lf 990873288258060308) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 909801899304763400) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476885643) (lf 16644595788) (lf 7748542345840383574084) (lf 11476885643)) (node (lf 11289920813158002606098) (lf 131956025983066) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003407790235) (lf 1062972119015325738) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969249) (lf 7748542315054057996300) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013756563) (lf 92364077334552) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078634) (lf 1135026961187029068) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 122609103093820) (lf 1990887) (lf 1990887)) (node (lf 3326251) (lf 8117513229723985657876) (lf 3326251) (lf 3326251))) (node (node (lf 121506572230805) (lf 131951865233436) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 74773770788872) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 76974940848136) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178845) (lf 7305793449980110340134) (lf 3178845) (lf 3178845)))) (node (node (node (lf 10000375941) (lf 963877533110681628) (lf 945853785262669874) (lf 10000375941)) (node (lf 1384489) (lf 16644423726) (lf 1384489) (lf 1384489)) (node (lf 51132995510293) (lf 14966620196) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 90169349013516) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771370446980) (lf 136354073174106) (lf 990902975675990090) (lf 85771370446980)) (node (lf 11946721428) (lf 864791189114060854) (lf 11946721428) (lf 11946721428)) (node (lf 68725718605853) (lf 14966931530) (lf 68725718605853) (lf 68725718605853)) (node (lf 3318163) (lf 7453223277486374420500) (lf 3318163) (lf 3318163))) (node (node (lf 14295474325) (lf 16107044888) (lf 14295474325) (lf 14295474325)) (node (lf 1564855) (lf 136353669709908) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 107759119622212) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 11006705700) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 136349911449628) (lf 1319067) (lf 1319067)) (node (lf 51132458688581) (lf 1004400582834143244) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194347) (lf 8117233999950018412552) (lf 16175194347) (lf 16175194347)) (node (lf 3260771) (lf 11945869362) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355835527) (lf 1335372) (lf 8707809059874974351416) (lf 13355835527)) (node (lf 101166412513444) (lf 16644522042) (lf 101166412513444) (lf 101166412513444)) (node (lf 7986667591) (lf 990882084351082532) (lf 7986667591) (lf 7986667591)) (node (lf 141304224653533) (lf 107761535320076) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745222791) (lf 85771570872336) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 954868679756578880) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053717661) (lf 122607492366386) (lf 139103053717661) (lf 139103053717661)) (node (lf 3490065) (lf 9932603412) (lf 3490065) (lf 3490065))) (node (node (lf 3825410069) (lf 136352327270424) (lf 3825410069) (lf 3825410069)) (node (lf 1614019) (lf 860264503768612872) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1062958370959122502) (lf 16040911015) (lf 16040911015)) (node (lf 3227975) (lf 7305793448880598712356) (lf 3227975) (lf 3227975))) (node (node (lf 2214830097) (lf 105564391079976) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339946054) (lf 76972794044428) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194349) (lf 9127297032) (lf 16175194349) (lf 16175194349)) (node (lf 3482023) (lf 12348981304) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 107212047581200) (lf 13288505414) (lf 1138821)) (node (lf 1466531) (lf 1116998271978962984) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 122605479100436) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1675407238955302996) (lf 990866690986704904) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 11342585993) (lf 136352529563702) (lf 111058459639868) (lf 11342585993)) (node (lf 11142328850567594852366) (lf 16644685902) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 189122443116568) (lf 12819185706) (lf 189122443116568) (lf 189122443116568)) (node (lf 2056415) (lf 76972793757708) (lf 2056415) (lf 2056415))) (node (node (lf 1812111379) (lf 1134986279256850448) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 1135043458425126976) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 1004411580903374904) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 1062930883168141332) (lf 3195173) (lf 3195173))) (node (node (lf 33537051025421) (lf 7822176177757792567324) (lf 33537051025421) (lf 33537051025421)) (node (lf 14430101703) (lf 891787499385962504) (lf 14430101703) (lf 14430101703)) (node (lf 15906726091) (lf 122609640308818) (lf 15906726091) (lf 15906726091)) (node (lf 3539287) (lf 93469628776486) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2483101701) (lf 117658683621400) (lf 990889780730888242) (lf 2483101701)) (node (lf 96218610196615) (lf 963862685677174824) (lf 96218610196615) (lf 96218610196615)) (node (lf 5704933397) (lf 1062954525352886292) (lf 5704933397) (lf 5704933397)) (node (lf 140754200477880) (lf 990866691792273416) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1155085) (lf 113262784675918) (lf 8707809066472044118084) (lf 1155085)) (node (lf 16308953267) (lf 16912449632) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029609626) (lf 14966734898) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050865) (lf 909804098328018956) (lf 17249050865) (lf 17249050865))) (node (node (lf 15944596496403) (lf 136350716461080) (lf 15944596496403) (lf 15944596496403)) (node (lf 35738222026781) (lf 138555109113932) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 129749620613180) (lf 1925315) (lf 1925315)) (node (lf 3227955) (lf 1062930883168501780) (lf 3227955) (lf 3227955))) (node (node (lf 121506840682637) (lf 837755299040804892) (lf 121506840682637) (lf 121506840682637)) (node (lf 58829979639883) (lf 122604674252808) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091627) (lf 7305541231908302716936) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342685) (lf 108863060230186) (lf 3342685) (lf 3342685)))) (node (node (node (lf 13221666949) (lf 11274616867) (lf 990889782341763122) (lf 13221666949)) (node (lf 31338833174537) (lf 116560447045686) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510330785941) (lf 1004403882979688484) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846119099) (lf 7453223273088327909388) (lf 16846119099) (lf 16846119099))) (node (node (lf 1140973575) (lf 138549404860512) (lf 990907374527807570) (lf 1140973575)) (node (lf 30239992635415) (lf 136351656443958) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057741) (lf 14764728412) (lf 68725987057741) (lf 68725987057741)) (node (lf 3383707) (lf 7231871355800711905300) (lf 3383707) (lf 3383707))) (node (node (lf 3691192343) (lf 963865983540641816) (lf 3691192343) (lf 3691192343)) (node (lf 11806492703664705601568) (lf 1117012568717344854) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6778560549) (lf 122608700784708) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 7453286336677250744356) (lf 3473729) (lf 3473729))) (node (node (lf 1826977) (lf 1117009266290098204) (lf 1826977) (lf 1826977)) (node (lf 51132458688525) (lf 1004410478438940684) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943823) (lf 90169080578056) (lf 16040943823) (lf 16040943823)) (node (lf 3211625) (lf 120958225186866) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7305658333200028598407) (lf 14228414548) (lf 101162855235640) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 116561118134336) (lf 32438747488267) (lf 32438747488267)) (node (lf 118211661586583) (lf 1062954526426628132) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606910172) (lf 120955675049996) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1187857) (lf 102264245534736) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 7896134310629814681664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944732) (lf 909832140035276850) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195157) (lf 115458653700116) (lf 3195157) (lf 3195157))) (node (node (lf 3959660571) (lf 6443073560) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 1004384089891045384) (lf 1613893) (lf 1613893)) (node (lf 1108016365720617126) (lf 945866978798223434) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162443) (lf 8707745998485074772004) (lf 3162443) (lf 3162443))) (node (node (lf 4362346521) (lf 117659019165736) (lf 4362346521) (lf 4362346521)) (node (lf 16040714443) (lf 860277698713649172) (lf 16040714443) (lf 16040714443)) (node (lf 7986913395) (lf 115457848393736) (lf 7986913395) (lf 7986913395)) (node (lf 3195253) (lf 14093533244) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1138823) (lf 136352529252368) (lf 13556940874) (lf 1138823)) (node (lf 10773348921001831055364) (lf 981877083783921704) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211795902611) (lf 891794096455729172) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130803) (lf 7453367386077380771848) (lf 16712130803) (lf 16712130803))) (node (node (lf 2885902347) (lf 136352529596474) (lf 1062970465587003452) (lf 2885902347)) (node (lf 131403384938639) (lf 131955623329876) (lf 131403384938639) (lf 131403384938639)) (node (lf 104575551798932480008470554) (lf 122606955495466) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023615) (lf 7748515293456293724172) (lf 2023615) (lf 2023615))) (node (node (lf 5570453523) (lf 85767007469592) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 981901273039798348) (lf 1531963) (lf 1531963)) (node (lf 942115) (lf 990896933730746424) (lf 942115) (lf 942115)) (node (lf 3326245) (lf 8117450179329202356244) (lf 3326245) (lf 3326245))) (node (node (lf 51129237020685) (lf 95667980976156) (lf 51129237020685) (lf 51129237020685)) (node (lf 14430036103) (lf 1004413776705437704) (lf 14430036103) (lf 14430036103)) (node (lf 16846250187) (lf 1062972122370768988) (lf 16846250187) (lf 16846250187)) (node (lf 3293529) (lf 11140562982) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4630618117) (lf 131954482479128) (lf 7748524321546269409330) (lf 4630618117)) (node (lf 127004935774343) (lf 9298140890235679752232) (lf 127004935774343) (lf 127004935774343)) (node (lf 64327135158293) (lf 122605479559188) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056315) (lf 6272559594774731063308) (lf 2056315) (lf 2056315))) (node (node (lf 9887797105876965343236) (lf 136353670520916) (lf 1062957271447568452) (lf 9887797105876965343236)) (node (lf 8929061901273685835922) (lf 864786791067549742) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817037) (lf 778300) (lf 53332555817037) (lf 53332555817037)) (node (lf 17248952513) (lf 8707854071681992327180) (lf 17248952513) (lf 17248952513))) (node (node (lf 10182981044251920580612) (lf 12482723864) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1423205656064114716) (lf 1117010369157185614) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1597603) (lf 1004411581708681284) (lf 1597603) (lf 1597603)) (node (lf 3424567) (lf 97867541135396) (lf 3424567) (lf 3424567))) (node (node (lf 990879889489084564) (lf 864776896805077020) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291233316286277107722) (lf 738667311078342668) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131957302051044) (lf 630578721601978376) (lf 131957302051044) (lf 131957302051044)) (node (lf 3440993) (lf 11409457194) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617319431) (lf 819747502097350696) (lf 7453367412465659838520) (lf 2617319431)) (node (lf 57728185999397) (lf 16644489270) (lf 57728185999397) (lf 57728185999397)) (node (lf 120960574963860) (lf 891817740586237988) (lf 120960574963860) (lf 120960574963860)) (node (lf 68727732084797) (lf 8707601870102859120652) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5301723143) (lf 138555109695612) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407757334) (lf 954865382027067450) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995575837) (lf 1826920) (lf 51132995575837) (lf 51132995575837)) (node (lf 3293449) (lf 7305676346494193844244) (lf 3293449) (lf 3293449))) (node (node (lf 12282159251) (lf 963872580610506776) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231119008) (lf 1135043459901522006) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 129757741613220) (lf 945864786217418822) (lf 129757741613220) (lf 129757741613220)) (node (lf 3178821) (lf 801730901410463780) (lf 3178821) (lf 3178821))) (node (node (lf 1826971) (lf 9298140883638609985564) (lf 1826971) (lf 1826971)) (node (lf 59928551661581) (lf 909832137485139980) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040714415) (lf 91268592222216) (lf 16040714415) (lf 16040714415)) (node (lf 3178861) (lf 12348522552) (lf 3178861) (lf 3178861)))) (node (node (node (lf 22541666230281) (lf 1335392) (lf 945863679390810172) (lf 22541666230281)) (node (lf 102816082649227) (lf 131954281152576) (lf 102816082649227) (lf 102816082649227)) (node (lf 999917328870719638) (lf 122606553301028) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056879) (lf 7231925394598193938444) (lf 1056879) (lf 1056879))) (node (node (lf 1224988445433233416) (lf 116557896908816) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953558569) (lf 8855392024062220468288) (lf 35737953558569) (lf 35737953558569)) (node (lf 778331) (lf 1004418177570586674) (lf 778331) (lf 778331)) (node (lf 3424537) (lf 9933062164) (lf 3424537) (lf 3424537))) (node (node (lf 10537361555) (lf 963886874261880856) (lf 10537361555) (lf 10537361555)) (node (lf 11953940565910645915652) (lf 860280996443275272) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040680) (lf 111057654505546) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3539277) (lf 891802893958037540) (lf 3539277) (lf 3539277))) (node (node (lf 6510092321) (lf 16644374568) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092016033906830) (lf 860280997248581652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 9127755784) (lf 7718199347) (lf 7718199347)) (node (lf 3342709) (lf 950332) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 129755526299716) (lf 286725)) (node (lf 303139) (lf 7822257249148155150376) (lf 303139) (lf 303139)) (node (lf 16107815056) (lf 14966489108) (lf 16107815056) (lf 16107815056)) (node (lf 16309182643) (lf 8117369107938839773192) (lf 16309182643) (lf 16309182643))) (node (node (lf 9740061028098951421956) (lf 16912769148) (lf 909835981346619452) (lf 9740061028098951421956)) (node (lf 1053944579064422562) (lf 14362001484) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5839167513) (lf 1004410480183771174) (lf 5839167513) (lf 5839167513)) (node (lf 2105595) (lf 828739304229896204) (lf 2105595) (lf 2105595))) (node (node (lf 9731956873) (lf 1116992772810129424) (lf 9731956873) (lf 9731956873)) (node (lf 12953526455) (lf 1117010368217661504) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 1062972119552196658) (lf 1827023) (lf 1827023)) (node (lf 3522845) (lf 8117369114535909539860) (lf 3522845) (lf 3522845))) (node (node (lf 14698111123) (lf 16643784728) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 1004400582565707784) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 115461539561554) (lf 7315742795) (lf 7315742795)) (node (lf 3539279) (lf 8707809048879858073636) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1335435) (lf 107214061027352) (lf 14764802140) (lf 1335435)) (node (lf 15369281669) (lf 927833888658145320) (lf 15369281669) (lf 15369281669)) (node (lf 8929188018558074372242) (lf 945860935041040404) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 891787500795248648) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624254603) (lf 117660831105100) (lf 8117459212916736180292) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 16644751446) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733439131) (lf 945860936517435434) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067569) (lf 7453376395475658784780) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161191059) (lf 1134992876326060056) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 136353803845708) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 108856349286460) (lf 1876163) (lf 1876163)) (node (lf 3244331) (lf 8117477200926966628372) (lf 3244331) (lf 3244331))) (node (node (lf 85837127663781805736280076) (lf 116558702215196) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630345) (lf 990866691188293640) (lf 1630345) (lf 1630345)) (node (lf 68727060930667) (lf 129757338304620) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473755) (lf 129753513033766) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000343173) (lf 10940022812) (lf 909824988243640370) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 113261375242286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5704818709) (lf 11006369828) (lf 5704818709) (lf 5704818709)) (node (lf 16980599019) (lf 7453151215494289850380) (lf 16980599019) (lf 16980599019))) (node (node (lf 702640716170477700) (lf 136353804738646) (lf 990900776652734534) (lf 702640716170477700)) (node (lf 101167016476820) (lf 1117009267498057774) (lf 101167016476820) (lf 101167016476820)) (node (lf 51133398294557) (lf 13289119814) (lf 51133398294557) (lf 51133398294557)) (node (lf 3219847) (lf 90169885884436) (lf 3219847) (lf 3219847))) (node (node (lf 14295408787) (lf 14362001432) (lf 14295408787) (lf 14295408787)) (node (lf 516143) (lf 981901273442500692) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 990899676537126980) (lf 7047258181) (lf 7047258181)) (node (lf 3506491) (lf 111061680865316) (lf 3506491) (lf 3506491))) (node (node (lf 221199) (lf 963856087936237596) (lf 221199) (lf 221199)) (node (lf 1053955576127045770) (lf 14966423564) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 666607515668217864) (lf 7584211023) (lf 7584211023)) (node (lf 3162467) (lf 990885384295252010) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208302727) (lf 12483584058) (lf 8707755016679445807160) (lf 11208302727)) (node (lf 101716168335497) (lf 116560715481146) (lf 101716168335497) (lf 101716168335497)) (node (lf 5839151175) (lf 945860936114782244) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672658288700) (lf 97865930522636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892722831) (lf 864770297587499024) (lf 13892722831) (lf 13892722831)) (node (lf 101717107859607) (lf 136351924879418) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766869) (lf 1826932) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326221) (lf 8707628896098669903892) (lf 3326221) (lf 3326221))) (node (node (lf 963870385950048390) (lf 963875879145439256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 138555109113952) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 108864469794886) (lf 7047274535) (lf 7047274535)) (node (lf 3342661) (lf 990882084149493796) (lf 3342661) (lf 3342661))) (node (node (lf 1826959) (lf 95668786282536) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 990868890211549196) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 765686711228645384) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3285391) (lf 120958627840056) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 120959567364166) (lf 286739)) (node (lf 1351843) (lf 7822284270745919422504) (lf 1351843) (lf 1351843)) (node (lf 50033618214931) (lf 1004400583371014164) (lf 50033618214931) (lf 50033618214931)) (node (lf 1675407238955417684) (lf 828737105206640648) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 92918464454789) (lf 107214061436974) (lf 990902974870536252) (lf 92918464454789)) (node (lf 1433647) (lf 2031692) (lf 1433647) (lf 1433647)) (node (lf 1549291054145634328) (lf 1004423674323501094) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2105535) (lf 891789696731414540) (lf 2105535) (lf 2105535))) (node (node (lf 720655664502898824) (lf 7896161305839299887120) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136902151184567) (lf 1135012667535917120) (lf 136902151184567) (lf 136902151184567)) (node (lf 942181) (lf 1004410481391730744) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 828743702276407316) (lf 3490079) (lf 3490079))) (node (node (lf 8043618171440365453450) (lf 6862945485923151052828) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736546106338197510) (lf 882780300131205128) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 1062972121699680338) (lf 7181262891) (lf 7181262891)) (node (lf 3293523) (lf 1062939679261524004) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1089541) (lf 13086851096) (lf 950376) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 8855392010868080934952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241820755) (lf 1004423673115541524) (lf 6241820755) (lf 6241820755)) (node (lf 9150697582724241866934) (lf 8117513223126915891208) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624369291) (lf 138549404860492) (lf 909834883848290372) (lf 13624369291)) (node (lf 11289920815357025861650) (lf 16644784218) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675210) (lf 105014769909802) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969217) (lf 8117477196528920117260) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161240211) (lf 954855485616750616) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 16643784780) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 122609640030268) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 945837292588253204) (lf 3359023) (lf 3359023))) (node (node (lf 121506572230797) (lf 16644276252) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033081294923) (lf 1062954524547579912) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630630988) (lf 6789032397843495747592) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3244381) (lf 101166478721066) (lf 3244381) (lf 3244381)))) (node (node (node (lf 11074117765) (lf 107212853477404) (lf 8707809056576439468082) (lf 11074117765)) (node (lf 31338833174565) (lf 138550143057966) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327672045589) (lf 860285396368900132) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 738667308729532428) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771571798148) (lf 1135026963804553306) (lf 1062960569982451786) (lf 85771571798148)) (node (lf 12349374612) (lf 1116998272918487094) (lf 12349374612) (lf 12349374612)) (node (lf 53332555767885) (lf 14094426194) (lf 53332555767885) (lf 53332555767885)) (node (lf 3326211) (lf 738671709728833556) (lf 3326211) (lf 3326211))) (node (node (lf 14295408773) (lf 2031640) (lf 14295408773) (lf 14295408773)) (node (lf 1564847) (lf 1135023662652194900) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 1062957271447494724) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 129753378816036) (lf 3375425) (lf 3375425))) (node (node (lf 1319063) (lf 1134992876326453276) (lf 1319063) (lf 1319063)) (node (lf 59928551710789) (lf 76972189777932) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194343) (lf 666607518621007880) (lf 16175194343) (lf 16175194343)) (node (lf 3309923) (lf 107764085456946) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208417415) (lf 1597516) (lf 945857084602859576) (lf 11208417415)) (node (lf 92919873962120) (lf 138550948364346) (lf 92919873962120) (lf 92919873962120)) (node (lf 5839052823) (lf 1004423674189283364) (lf 5839052823) (lf 5839052823)) (node (lf 1153060609606910172) (lf 108861046964236) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13892706439) (lf 702640711807500304) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418967) (lf 136352327368768) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553297944788) (lf 1004410480989077554) (lf 138553297944788) (lf 138553297944788)) (node (lf 3522833) (lf 107762072190996) (lf 3522833) (lf 3522833))) (node (node (lf 3825410057) (lf 1135012667535654936) (lf 3825410057) (lf 3825410057)) (node (lf 1630403) (lf 630578720997998600) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1062972120894373958) (lf 16577781959) (lf 16577781959)) (node (lf 3260743) (lf 7453367401470543560740) (lf 3260743) (lf 3260743))) (node (node (lf 4362346525) (lf 11274911784) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339945998) (lf 1062926485121916940) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952557) (lf 107761266884616) (lf 17248952557) (lf 17248952557)) (node (lf 3506545) (lf 13153894460) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204357) (lf 10939924496) (lf 120959835799626) (lf 1204357)) (node (lf 1351717) (lf 9298023796645367906344) (lf 1351717) (lf 1351717)) (node (lf 102158438020455122562727954) (lf 882786897200971796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 74773770502152) (lf 2023543) (lf 2023543))) (node (node (lf 756683911430455428) (lf 1135007172595253302) (lf 115455700910140) (lf 756683911430455428)) (node (lf 11142328850567594819598) (lf 138552290541646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794139) (lf 14966669354) (lf 1794139) (lf 1794139)) (node (lf 2056383) (lf 76973599064076) (lf 2056383) (lf 2056383))) (node (node (lf 3422724115) (lf 10469212184) (lf 3422724115) (lf 3422724115)) (node (lf 16711622825) (lf 954876376337989708) (lf 16711622825) (lf 16711622825)) (node (lf 942187) (lf 909832140437930040) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 81371645575188) (lf 3227941) (lf 3227941))) (node (node (lf 18143888187405) (lf 8043537106642709839900) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503843527) (lf 1004411577682149384) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 120953259155548) (lf 15906726059) (lf 15906726059)) (node (lf 3178841) (lf 765703200144965670) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630585349) (lf 117660831105048) (lf 1062947375842558002) (lf 4630585349)) (node (lf 127005338443943) (lf 1117010366607048744) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132995624981) (lf 1062930883168428052) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712122552) (lf 8707854069482969071624) (lf 16712122552) (lf 16712122552))) (node (node (lf 15944059559947) (lf 136353267867726) (lf 945863681672626244) (lf 15944059559947)) (node (lf 12550824083) (lf 16644964464) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956382669815962) (lf 12819300408) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050817) (lf 945832894541742092) (lf 17249050817) (lf 17249050817))) (node (node (lf 10182728842672787832836) (lf 1134999473395925016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723839311931) (lf 954876377143345230) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 129757338239036) (lf 1925283) (lf 1925283)) (node (lf 3277107) (lf 91270471270436) (lf 3277107) (lf 3277107))) (node (node (lf 121506572181645) (lf 1116994972638724124) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233317385855918146) (lf 860268902083624972) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139104396091621) (lf 7453115184498247565320) (lf 139104396091621) (lf 139104396091621)) (node (lf 3318163) (lf 120957688315946) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 11275624488) (lf 1062947375842918450) (lf 13221798021)) (node (lf 57728185999399) (lf 117659958689846) (lf 57728185999399) (lf 57728185999399)) (node (lf 117112149942421) (lf 882810541331480612) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298289549712696230074) (lf 7748371178268217606156) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3154255887) (lf 138551552344160) (lf 1062970465587101788) (lf 3154255887)) (node (lf 65424633258023) (lf 864793389479493690) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555702301) (lf 14967079004) (lf 53332555702301) (lf 53332555702301)) (node (lf 3178761) (lf 93468420816916) (lf 3178761) (lf 3178761))) (node (node (lf 5838675991) (lf 136351119163416) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705568800) (lf 9298140915524447191126) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676933) (lf 909835989198389318) (lf 15906676933) (lf 15906676933)) (node (lf 3506497) (lf 7748434241857140441124) (lf 3506497) (lf 3506497))) (node (node (lf 1269911) (lf 9298113862040845713436) (lf 1269911) (lf 1269911)) (node (lf 59928551710733) (lf 891817738975625228) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 6567779555349635563528) (lf 16040943791) (lf 16040943791)) (node (lf 3260777) (lf 11946229810) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1122313) (lf 14362632278) (lf 1062950674914705464) (lf 1122313)) (node (lf 10994736881380318601250) (lf 117660629778496) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 135804116164759) (lf 1062939679261450276) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105000063196) (lf 9396092940) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 9346855575561) (lf 105562780467216) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 1117005970171084864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297895580) (lf 945853783786119218) (lf 138553297895580) (lf 138553297895580)) (node (lf 3277077) (lf 120956211920916) (lf 3277077) (lf 3277077))) (node (node (lf 6107144219) (lf 16643620888) (lf 6107144219) (lf 6107144219)) (node (lf 11953940565911115702338) (lf 860277697908342792) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 62129454243881) (lf 1004418179181199434) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244363) (lf 7453376408669798318116) (lf 3244363) (lf 3244363))) (node (node (lf 6509830169) (lf 119858042454056) (lf 6509830169) (lf 6509830169)) (node (lf 13893197967) (lf 738671709124853780) (lf 13893197967) (lf 13893197967)) (node (lf 8255348851) (lf 120955406614536) (lf 8255348851) (lf 8255348851)) (node (lf 3228021) (lf 14764703804) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1204359) (lf 107212852920344) (lf 120960372670546) (lf 1204359)) (node (lf 10773348921001831055364) (lf 92365419806760) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605361361107) (lf 1004411578487455764) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130791) (lf 7748515291257270468616) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033517067) (lf 963875884313002048) (lf 120954064437308) (lf 5033517067)) (node (lf 855780147877691534) (lf 16644735060) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961242) (lf 1004410480452206634) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 8117450174931155845132) (lf 1958111) (lf 1958111))) (node (node (lf 82814444134824463330082835) (lf 927827290380009496) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33539064487979) (lf 116554675683404) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 105015709335608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 882786897804951572) (lf 3162407) (lf 3162407))) (node (node (lf 51131384569877) (lf 100066027552796) (lf 51131384569877) (lf 51131384569877)) (node (lf 15503777927) (lf 945860934235734024) (lf 15503777927) (lf 15503777927)) (node (lf 16846250155) (lf 122610311397468) (lf 16846250155) (lf 16846250155)) (node (lf 3342681) (lf 107763280150566) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483200005) (lf 16644333592) (lf 8117459203021131530290) (lf 2483200005)) (node (lf 100617059360903) (lf 136350716919848) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241820741) (lf 747687704472633380) (lf 6241820741) (lf 6241820741)) (node (lf 8389615707) (lf 81373255860236) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887797112474035109892) (lf 981902379597906006) (lf 107759925002308) (lf 9887797112474035109892)) (node (lf 12416606373) (lf 1116998272381616174) (lf 12416606373) (lf 12416606373)) (node (lf 68725987057755) (lf 1826876) (lf 68725987057755) (lf 68725987057755)) (node (lf 1157563659344281792) (lf 1062926485121990668) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10182981046450943836164) (lf 12885426200) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 981897974907617358) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 909834883244310596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 101166076067876) (lf 3506487) (lf 3506487))) (node (node (lf 990879889489084556) (lf 1116998271173656604) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99740291233317385788735498) (lf 1004393985764278284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554573168874) (lf 8707493781512778776584) (lf 138554573168874) (lf 138554573168874)) (node (lf 3473761) (lf 8707664936990316838954) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764803079) (lf 136352529449000) (lf 7748515317645549535288) (lf 4764803079)) (node (lf 57727112224777) (lf 138550679928886) (lf 57727112224777) (lf 57727112224777)) (node (lf 117112082825364) (lf 891802892548751396) (lf 117112082825364) (lf 117112082825364)) (node (lf 68727329366109) (lf 738667312487628812) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5301985295) (lf 702640708586242064) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730988573316399126) (lf 1117009268303364154) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718556701) (lf 15839256684) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326217) (lf 7453250299084138692628) (lf 3326217) (lf 3326217))) (node (node (lf 14429642899) (lf 136351924568088) (lf 14429642899) (lf 14429642899)) (node (lf 140750441922720) (lf 136354072363098) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892455) (lf 945864779774967878) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 8707691955289546227748) (lf 3195205) (lf 3195205))) (node (node (lf 1237135) (lf 136349911613468) (lf 1237135) (lf 1237135)) (node (lf 59929625468941) (lf 909804096918732812) (lf 59929625468941) (lf 59929625468941)) (node (lf 8855513644349823500462) (lf 93467615510536) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3244397) (lf 107764488110136) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9739988966106397196292) (lf 1597536) (lf 990899676335603772) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 16644571200) (lf 129205167055019) (lf 129205167055019)) (node (lf 1108007568553951382) (lf 12819152934) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056831) (lf 801717706465624076) (lf 1056831) (lf 1056831))) (node (node (lf 1224996691971784716) (lf 117657408552976) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558553) (lf 1117009268706017344) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 990896933328093234) (lf 778327) (lf 778327)) (node (lf 3375389) (lf 7231925398996240449556) (lf 3375389) (lf 3375389))) (node (node (lf 10537361547) (lf 136353669611544) (lf 10537361547) (lf 10537361547)) (node (lf 97926681115943859833552900) (lf 12818907144) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1621353597059760168) (lf 1062960575552520266) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3359055) (lf 7748542328248197529636) (lf 3359055) (lf 3359055))) (node (node (lf 10805813393) (lf 138549740404776) (lf 10805813393) (lf 10805813393)) (node (lf 1974479) (lf 765693306889125908) (lf 1974479) (lf 1974479)) (node (lf 16577880275) (lf 801715504489578504) (lf 16577880275) (lf 16577880275)) (node (lf 3252619) (lf 108864805060676) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p30382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ea757c3ab07f20e8274fceaf1d663a7c1e78ebc9d673abc75983cd1d4546062a3837c9d670f4c757ceb31d5e0f6474d517f9dd605ac6f5517d8d221a1c31c517b807a45da8bcc20b013e09ea8bbc54d06fd45d61ee854d0b120d941058099007a09ec392837e8ecb1edc3b251738ed204f237cc7b70df145c63b386fb8e9a1bea8b7c057019d45b629185250cad1b562b986d4a2d71adc1af51698d560d4a8b3c4fb0d5a14228b2c20306bd458e2a580351f2545862a586610b65457e87e8712a2bb0dbc28385050741456e0b58449027945662fd8449022e184c3b582ae8e67200c3995157951616b455a515582d63bba8a9c13108550b6e1a282daa2a31b643af4971890a12244b8512d868244b28a7c03706f545361b7806d01e20e828a5c2e10da9452602780cea28f029c1e251458a0a170c016817d03d1450e407872ea28313ec28481a3227f1eec380c8090e0144f63f4877e8453191c322853e819f083c11440cb8196005406742478422091a89dc0a7078d1b5610886d486c30d2435d830f06c144e61a48360a26f05dc2505135814e0f22899c64d083e12ca898c4fb03fa44b4284912f8eae1f063e187c0a25b07f41ab512b809a002401651298b9a1a8a0e1c0e50406043a0e0c1c1039a070a882c51f220a16ca893c451022e04fa10fc549043d01862b480610721449610e91238102446e38a86d9900a1b6231dc40908b518de31d86890c6d44463ef8716a217197c1ef85b2a20f447c3ae51058fba200c3e351038cbe113c3094221840e00ec11050ff8b0e16c27c9c20704413e1e1bd85b31ed71d843efc7ff0fbd397e33086128e4b397c39246c98d921fe43094ed18c5a059417a47758eea397e401875c930b14e4292838492a710f408c813e9287154c11047798c5a059423f47698e321bde3f386f68d9b07440e782a50d320bda363c5d305491b0e32484b2860b0dc42d080b1078d01ee2a286d90dba1b1c36687f50fb2184428a857e80f3194c1964007800e001488d4009824604840f4400381a203d406c807900f6035c00180090d8600d4182836d006600bc06780c90146029c3b483850ef23b1c06480a7014a033c0db83a3128617b41ff8c490546254a4a1c5bf0b7a164c2c886730d1a0ff4203477998f23b447c181b708ae3e4c7b586771f1a3e1c2588663093226123b4c0350aae3d3a361c009220a0c1601983050ef200bc2ad836d070a033c0a683a31de2159488b87690d861f4c2bf85451df91de6017855b06da0e14067814d1df10c16182803700663bbc01780c9014a033c0db8fef1f66400c16190091f9e151433185fb221e18343b5c73310061fca38fd0ff0e3d0c1601b9004801300dc01a80310012440c72883a31cbe394c2a291228013442c883803100660e8c73791170ed61b1c3c58e3f005e156c1b68385085a115c00480051cf639cc2fc911080070c1406b807b00f2036407a80d10ef2000c4a19104a23b0d3c1514943805e032405383a3128624e433cc5070bba0ff233bc6770d0e19e2391c0710059000e0198723000644742a183a31de2448e2b28771222d000e01b803300063bba88dc5fb0559000e2a180028e4700cc77c8723223a00dc804472380663be488e911a8da31b44391511d805e447288dc03700663bbc2a58003806e00bc06780c9036e02940538fc120023fbc8018fb307a6000a3bcc07b01b2446c3bc9102a237036488d5101a2021c923f4c80f0fd144864018774a23700c488d8e7aa23b156c1b6911d0709446e03d802f22160db42ad8385220e446c216854b0062002400084591cea0e8c32f8e6f221215941c7911f8d861da2887c007000a443a88ec14d122d446e01880331c7d44663b490ff90061f4a182c305032203d487f50fd90061c923b8c7710afe1b343ec47798a8600d401880371ca2002400083a31ca615941c7876910061de2182c305006200d472647798fa615fc2b290fc860b064407a90ff0609000e0048007000609e4392872b0d861b343ee87790b660eec33090b09f8316242c38fc0a2131f4c3f98742860b4424182910a8f1b1b243c651178012000488ac565071d0c162ad836d00f601e40188033005e38fc16282c31cf639a47338e6b0a8a17ec1828611085a0e12182c007000a0c12889c57f0fab1b1c3ea47438afe145430543058fe61fd436186c70e661d0c1578335060944462338414a21303d40c89108a21f0c7c2fd82ae8e6f1b2439b510d8d8e1daa885c037006239b2884c02f019e441e0188e76a20b00dc01a8f42a20700d40188e5aa203200c3ee4721900a1c8214fc34f053d43fe01780cea1fb0e8c72950f9a1f2396a39ac8030e3d1c9e39a87ff0e4d43ee2b3857ea1f3156c75050f7820643d63df86eb8fda1baa2e1c15f02c600b22dfc5c30a4616fa879c16102ba00b21afc34906bd43c63248183096543be06b81008dab01cc12446d384020d7a1aac34106a9023e2e486ad09fa035c0fd85090f721efc36a86d30f421bac3f584a101fe0f5c2f440898112023c01650ed891612144c05069839e075c0df506392ee2cbc2448b26a0bb418c83483dd20b9418e1eb83d120c543ae2a2860aa1d306b40d981e8a1cf07440ec81be843b081c10e50e582de25da871c68f0d0e060419750e18d1e1a3486fc06b00de07a286ec05107093cb6218843f1e59) (ReplayFast.packedGroup 6 0x47a289bc5d3054144c610a91a2853b0d3c14e472d84161cb27c3c3651f0d1d0e2a28742811f12f404742a384220a8a894c34f230d449e10891aaa22b08348ac510b83e24502884c5452211440e019915a9287152c88148138a96442a408c3412261203e28191c8901b0f748bd4809806e4602323c6472251201e1a39192900b0d048b4480386ca45da400c365229d1ffe27e91368d9b074c36647f986ce44523f6c03f12851fae2a98f92843f081c10f47c38082449a3dbc61f0c611ea63598672855708341554219840e08621abc34106ad0a561a3829484ef082c13b427b841609ea13cc20b04f10efe1b483be8eb707e4877450989f614221c5c36707150e461b3839085bb0d1416e4231841208c2117c209045d0a5e1a3829687770da41dd42df868a0b7a16cc34505b10a661a382988437081c10d42af841a0aba1a9c34106a50d461a0835086f70d941bd437786ca0dda1bfc36506fd10561b58414871b0d9c1c6438f86ce0e3a1c9c367072510461b5841088270dac209449d89fa1272250c4fd09410fbe28083ee8de31d6c37847598eb61d623a0c75b0e811bbe3ad86ee83971f0c0e547058f861c123c2c7c30f091d363e187a88ddb1f0c37640118e9a004238ec74d0e391b9e3a686e68dbf1d3436f473b8e9a1cea365c7b70d951ece3db87b28f3b1edc3ce46e58f6e1b923c7c7b70f1d1f9e3f687ea8f071fb43c1479390021e4a08fc809023d1f4640488068f4720243d1477b90121dea3e5c80f0f951b3e40786ce8f43203c3d0477f901e1dfa3a2c80f0e891f3e3f387f88f631f9c3d8479b8fce1e6a3a5c7e70e951ebe3ff87ae8eef1ffc3bb46e38ffe1b8a3ccc8050f311c4640187108d83200c360478990061e22342c8130d091f3640886848f972034342451f8f9a147a3e4c7cb0a3d1f1e3e4851e8e231f1c28f470f8fa2147a386c7cf0a3d072e38781ca8e131c340e546f18e22072a367c7090395047e378811e80231b3c00846cb8d960042362c6c500211b063608010a407015422c8384864b0d0c192449f89fa127a238c4ff08e10fb628083ec87e314041f843b986d20ee21dec36907790ede1b483b6882f0dac20b4f2d888e3cb28eec36d23b9473613291cca38b0d2c8e246c38a061b0a50ac26514290d761a4835ca34308448d050dd86da43728d9c36d236546de10991b6a3370d2c8cd51af86e646ba8a5c573229548060fd9166a25b1ac489651798b1e45e28a3c371228d454e3039152a26b0dc489a51ff8a9e088289dc371227501861b38060930b01444c251338a0644ca363c34f0d8d01e61a58078a1e313ac87842a1869e0a82153c34f054d0ff628383fc850b084c142428984260a22143c213050d12be28184ae870b0db41c243cb86e20f2a1e2c37107890f0e1b883c285e70d3417942f7869a0bda17cc34d05f1108e1b9842286670d2c199432d86960cb2195c34b065509261088248848b0844122424b8422092a145c213051510ae1b9842a884b0dcc21242438422090a241c50509051206282848088ff141423f42f1869a0bc217ac34d05e91b4e1a586d2857b085415e428d84260a321d0c36f07410f1e1b883c687930dc41e4442986e610a223dc50508f511f6282847c86b70d241ad435986920d6225bc503096d12ce28184b28963140c25844b58a0612d28ebc36f23ad46362ac9148959f084c8c6453d8a7a2b3a8fec20122d51de628287789da30d3476851fb8fe618428fcc7bd0dfb200437e42a3848609242b682a2a3ef1b541d5470b8e16072a8fac04106f947ce09f91f1a2e20df239ec8010e7947be3b582aca3db479430851eb8ba617c28f4c61123cf0df48f2c7650ff5478e08b91b0a3c308041af51df8df21fea8eec5570709476e2da85b70a7d4766033807307550a76351829d03d1475e03985730741475610a864b0c8a0af28e9c0ed01d200b21bec36506f9474677b8ff7033639d28e7c4330892111478d442786e6109a76ac449088a3b528e6c20f0092468429080cea39705d40d251c9831603840f451c783e21f140d287078eb61c1a8e2c64b065937362e785cd0a7d36c66d88dcd033e06846d44dcd9b9a066c6dd4db19b8e36c40ce8e14a387019c02380969d6b0f3c1ee8eb4a2df156c8b751c18d121a4433751b186ca010409e917106f9109e30384269407280c8d851bf86e60db422f51bda36a26ba8ddc5050c520e6c2405025a0123bf421d9024884f04c421351b991460cd444e51b786e2168429f51b594fe0cd45364acf8a5e008c124432f86960cba50ac04900ce025a396c5890132147c13c87d10e9a1cb2501ca1506060bfc5014a15942a0c0456751b380ae0e128d8c959126a0bf44b651af824e10a28d6c01b0046025a8d5d19f234146a60238151234f007c04b51a598de10bc63551a3857a00b413e8189066146860338248a33f15c42b686a2855b08341564adf93aa2b7c19a8afea33b0dcc0938426a337192c19751998b12082c88251298d6a44a21aec6b706b9465e1b98426a32b156406750e98aca017c2bf80830fb21b763db86dc8fd31a7434d90e88e5f1fa4397519381ae0a5a198c34b066146461a5864b0661463e0c081bea31b1684058828a854b0d3c152518b869208041ac51898a8e15fa8c3c2a1230b176c2eb853ea307119c249437986ca0de2759c20b0132)) (q (ReplayFast.packedGroup 6 0x17ec30852f78d1e1a7431852f5869a0d3c979c06704854bc62e485e8a5df0d0c32087caa5db084c10882a08c03181430052eb807e0862974c0df24bd4b9e34486990be14b9601a825b0aa64b8e041911ba2360872391c1e902561c8a970c6b30c69038607080e30059489e9138356a5bb05d43208324a5b718ac17c52d78d5212fc28450e18d164384152527783f649da8b2c61b02b60b72407c319101d1b4e15292430d161b4a3f7c20301ca1fbc96d911c8fdf45941018aaf0fde253a96ac20306b14b1612d8f4c96d315541be4aaf862a203e35d913890173d3c6fd825f20591fbe5b492c525aa1fbc35481f70406039440792dd053608ac96780b5135e1364405835f06b21a1c18386d514ba055454784d925561ef43dd873d0ef60f8c1d683fd05b22a5415483af065e0634557480ba5ae202a5b4d2c5080a1fbc10180e5101e029496e92cf22d60d24061918b0b7e0d7c1838b69035e2a3c26a9028a58b10143f792c5156d4b5e5368339135d4b5610182fb06b14b267a7825d2059202e536880b135d4a066f58fe904be3cfa5b4c53d0d1a1a1c87081e904924a0496447ef840645ac97092d723160d7c92c83150d0e16fc0fb8b3516d24b0c2008b4325aa0c143f7901b0f820ebc2848b63097248ba970d16b04061a943569139062a10145b452d784064b5c183835896bb12245ae52dfa1e600b415982f4a5bb0a9496dc68b06bd4b5e96780e504060d7c34582a5101e029496b52d98b86120296bc109019a01448fb52d596d22d0c59a92c325a7171c2f4512b814a084c89552d1814a03328abd15715614b3e101831306b14b360278272901f070c04a880f22cb459435d8ab2a503084c13e9281065d4b2e0b2848294af05540ab8a56a59314ac145412f82fa06e2095c12f025607a2961c5ad1575277626a84d7097a27728c7c9510b5a2532407d18f038603948b2868b054a019c35e86bb0d1a1a1c3448203258645ac1a48359060e468436a852b101e4b248fc92cb25994b2627a92c8901f203c0c681e9065e04a40b392a1883211ea407cacf05160094056880f254212da964c0e5054a4684296853d0b7e019c9678acf07524b224bcc97909aa136448e497992f2135c49352cf8426039413e92cf03d20cbc09482c12262012c23152cf830a024401652cb830247e60a681b8a31f45948b581c30d76039434582a50d1a1a9410192c300ee0d24965918b05f60c1c8d0852b231e12e42778183037207a40998153129e07dc28491f902e1463e0df918f259b05fc14552cb8386080c07292c32596100418252cb83860ea48b286bd0d7645ac27b85bf25933a7c54752c789aa135c26789d69d3f495474f52c58b5a2a3a961d11d053e1a2c2ed913906260c1c8d052c18026007406652bf830206e295ec34b030207a295dc18106614ae605292b6a51b4a341bd52b78b2e0a22911c1fd244548ce3219232a49702ec92552b581b2492e0f6924b256743d407f52b181da08fc152526fa4de03fa957c41908fd4ab602e82308f0f17743c352ab83e2492a94cd29903494aa695489df09c22cba954c4d909aa2732953c7830f7d4a960b28480958b036406b8ac4a40f1aa490352a3a3a60a92950c41902cd4a7e2448b548f0f03c415246f18de21e1a90ad21502012b8e320863f15c51c0e080870303494a76186913925371a243459294a5331c143a3480b82ea190440581a6a40b01f490252978faa1f1a94ac233054a077c17b472b8df21caa949c4190ef148460789210a52302f4947c6e70ecd4a362bf928b8faa1d7a944c05123b949761a5925ca50f011c8d1802ca50b468c04b528383fa4882940c129005949fe2918288a49f493c1f7524d8a1243d4926527d8f461eea93dd227225949e61aa81a70e0a1d5a93bc0d901fd49d6920837c811305f40bf8088a28b030c8a2527382fa05fc0165271845609c28b5c20322d549be3758708a4db1e8c3c0526b83024642934c6e70fc9499e73a8e6d079a39c2932c3d1200d498e31286a2a4c30ebc92fc5cb07dd4976327832f0c031804351525b8402496635e835e852b172c14a52578afe1f5438a5255a4aa0f6c1ea9000a4ab400c1e89016a4a7194c198518181ae17248c0525186761aac1aa524fa42a03fa926c0d701fd492e26c86a90a1149263498330a48f165c14347d18d5619a61aa86690ea31f443a8524580221dcc1c85243853e0a942eb828aa4831c743b3523f8c860ebc250523da1e60bda91dc0df07e148e632a84b6a46f12dc25a841909ed48d602680c68577193c0c282bb0665202e3348707101548ce0bd84a0a463019c1235207a40e1422917c183096917ae0c686550969179e2f5867d0bcd48b60f88508a45707bc914c6af06a9489e3768756a1e3141420c90f0a44b039488e52238d620d52910c6b106aa44be8978508a43f011490ec0a70199486e32484b48fe31d643f852198a12485e3e087eea42b1dfc37452138ba64472908c5dd2239483e2e58296a41b1dfc1f85025a39e4092905cdef088a37f2381c6eb0e0548263c68762a40f19a43e887baa40b43d408051c984b23d32386c7650e1946ae1009138a347018c03281e8a3271b2c38650f7a1ee48028c3c1cb0f99460607f85e90dde1fc28bdc01d012d45de2a891e8a2d30e54240515b81b204028accf43229f15447a851418082) (ReplayFast.packedGroup 6 0x2f72047c34b069a0af40f0869d041a17ec240919712be25f404784331ab925f61a5834f051a1594489857f188625743e9495f8bf6359c6388d87006a119c219811d043a2f0420a495d8aca0d9c88f87110ff2163c2c483e7078e35fa4accbb3175e2e4c5d58b7716fa2e142c483670aca081c2fd8955a52e15fa489c5650afe1f6c38e8746811f359c62e8cf11ae200d42fd861125f6087a025c04b1226023a19fc977067e2b42489c68f0d3a18c428d49118e3a087a3b8c0170709146e2329062867f0bfc57741138a5a0af2047c04b0d3a31fc99d81e10902023c14c8317164d023e347869d0c722c9a025cc7f267607841a5868f069a1a741a7834900960ea4240808f0486091414c805b003a007c295852d0abe18e414682bd1406326c6748d111a3e2e2428d8d19067e17f4089451b88ae30446908325822e1b2c13ad1df2205044e1b3842d07221dcc3b7878d0226304422b93011a31044e105834b069e00cc08b816b0022257413a8954811f31fc02583a9022610b41268325011e146c5b88bab176615942a2857f0fa61f5c3c487cf0d962e1498d8b9f08ce04642fc84148d971514365451b86ce012c192824d085a1a5c0ed805f25ee146c6188bb7187615942a2857f0fa6447c3fc839107ce119c613931b08a6302c615820d0bf61dc438884b50b0a44ea28dc05f049a10b4019816b01061b6c37b879b0a36368c0b591831b0e440c98d81171a05146e126803300be05ac04186db0dee065c28d931b1a12045c09e48e58722145420a48e3872210543cac78d0edd1d062a4861ba4ae087a047c24d18fe4cec0478b9282b7260c25e8986811f31fc99d8c1b02d600cc6b3869d03c21204216868f069a0d243188d710a8a26044ac896d0c36056c0478409263611c467887950e824c4c8b2408f983605ac1a48d7112da0d2c4af834f12ae1514019842d1aba04642fc88e30c1644243fd87f50f121b743ea8987010e160c20b817b0c86023a471c3371a510c9602583a906491dc62a2857f0fae1f3c30584d509922d7a3a3c035043d1c262448b5e8a37017c04186d7223e15940cb839108ce364a288c01d0191044e63f81130752012c22b81db0d2e480c259868f069a1a741a783490c6214441218245003a14ac1e48a03063634741ea8d168a23012c192c45724061a3c34e863103b61a5c259933b03c212041928b93174a2e7c2338b59097a2d52192c24d06490cfe68884671a310c9699d8cc719b2333c671805f0aca119c2a2877107210b7e48888eb0912244a089cc7f0096044c60142998d1e0d3434e834912f9065e2a290e882270ea45bf803918fe10b40b58511049a1edc02f80830dae1b6c87e911f0dee146c5dd81150226050405a833f032e066c05d88e311ca0a643fc8d328533140406f85cb17921c24398873f0e8e1e0c14c82df24be1a04192917891cb07940e9834d021e23925e4c50101be072a471c1e503a60d3c08788e2977700e409e451b8072146a3dbd33b198d146e08b80830db61bdc09e4511a6760d2c1a6834f0486091402d801d003e14ac296828d057a05ac01c842d0f6e3284678820b0132045c09e86f30df21b043fd85110a364c8c6b847b782d600e421683670f6e083408b813d0de61bd436086d9017201fa3dbc3670abe00e464c820b01321edc67c8467023249123dbc0b50d1e074c0ed8453037633fc3db819d124925f6318831a921f05ac04146cb8bf64c8a025d33b03c20d2c1a6869d069e46cc1c28013002a005c017805500960144121824b049a14ac296855f051a2eec1e383c907ce100424b8481232e1b2c5db8be117ae2db40b58467086a25f2365c69d03c212048cb834b069a0af45f58367121e30c45b88bf517fa302c613854900be081c04c811d0d960872487c367232e243c04c8bc918422dda487c367232e2df46538bc908ce10d405c890e98430d9c04c821917921c4c5cf911f08ce0e2a5f5cd67183631746788d5d0a92045c2fe8435043a105c5e0c78f0e352eee1a5834d057a078434e8bbb17820da404d8c2117d62f246b38ca118ba33c42a4820b0b1e08742408713232e1c442fe8d5c97d70da41a5834d057a078434e8b7716fa2eac5c282070b1e1524240821d232e1c4c5f58b9e98430da41a5834d057a078434e8c3117ea2ff46058549040e163c240821d232e1c4c6138beb8bfa1c425e4c05f06960d3415e8bc91886313c10581170d8205ac36b80829793017c1a5834d057a081c5e4911f0d820e4408c811717bb11948cb8cf897931c4c9754bc19842355c6528b9918c633d41b3820b0132017c08b86cb25d52eee5f58bb717ae2f245ee8b6d17762f041b3820d022e017c04f821f0d971b2c38d533b869a0d3c99cc57300e6092a3b4c03f02d21da299bc34d069e4cd61e183c5266714ac998c01d04954cbe00e80c6a65b05bc041532ba4ea3e4a994c56507154c9e2519134a64b05b409e532388921842990c33914c14c7e38c931d8f9e183298dc34b069a4c66098860705794c2e1a5834f26154c5e53f82ff14b94c561a5834f248d4c4e2fd811726260ab439991faa6270bfc988c13d23be1842987c099017d4c3618f8eb38b123aca985c0a505091da609e8769043d4c262b2805f07214c1e347869d0c714c162b29188a60717f4980c11d08294bfe7c992fd8c224bee3e78718a5f3))) (q (q (ReplayFast.packedGroup 6 0x362e92a92669b0f38fc77983d11ddd35fe35c86389ae34a2c2be4d6b8a8e359e12b857e9abb15149914bf581360f545fa4d578f121bca6a9c78f0e71352e0cd89529a6719242574d298b2e1702690c5970b79347e2ca83c69a3b182c68cc5ad0af1345e29582469a2316841e44d0981360f5c05e4d05830612da3a3c25f0e8d33d604d858719e90e3e2b2805f071d340e60d819b0ff61be44a94cff85c2092267cc56725591c8639086c499eb0f5c1dd4cf1a2e647fa674c3dd06f5334e34886890ce1332e31692ca998f00ec01a8db2995f00940664ca7894646ba5b4c04316d132964be82cc99431f3c3654c9b83de49e2633c11d18cd32662aa80431f2531fe2aa8c7580864caa633c5fd082d318e1e785870b65317600682ae95cb16542e049b995ca2ba426089b88e771f3c3f0470f855e1cec3874c578e661d22537c33b14dd313e8f3861292bf0ab44af87388da31b443b3497d92fa31246718cc1189e4c6c16182bf19760d2c347869d0692300c667804108a217e408c8633236a18448ef813e989f338c2a88cc092fb25f42aa85531aa5310e21a9324987716242d84c35804a005c0644c2b802e00940634c2786fe3dac2d8497d998225f46018ce300864c6c7c98ccf184317e421e92fc983710f45b6c5f91cbd25f666082c10096010c4be87fd0e3a08741278cb692fb4c6c60d8043009625f41278b6c983711142188d9292fb0b044be85f31a421844160931b1a4210e468c4c11a4ea087a605c44706f9204e2c4881297eb12641de4beb8e3a086a5f0d1110b612f762b2857c97af046409e4bb7976e08725e0d15106f92e4e01b837d22a20202089c04316d9012e0258c7f1726044a5ddc6c90edd2e4e5c9933b07552ebe29585c0974b004c0674b9f86960d341a7828726660a125ccc6dd0b552e4e13292f48227012c0898b930a92151c62b4b939a9615546384113822633621d8c52b0b710a363ea9188822731fc62483b11732010c089821d0e2a1f548c4933b0aca331a089c04306ca081c1a5834d069e093412f8243048a4bd40898bc1003a14ac5c2828d0bf62df43f58713223e1c442c78b929733012c6604b898aca15fa488c5e10b7d0ec663f804b189224441d887db0e3a08740218d529223093412f92f517650ec61d8804b1aa50ec663f933b1ae215942be8c7f00960ec462485650086087438d876506fa1b74389911f122217841a6834f1766019c1258b718a4214ac2de497d86960d344aec1250579244602f85ab090e0e42397d2f10e5e201a3dbc5952275186e22891e28b57017c041440b807e05a412d92e28763330420585ab0f6e33644ae8c7500860ec45d792f5049a24421d8c0430aca17ec106836500be097c4be861b223e1c441be837b071e112c21c83e7076236646c58d7f09464cda4aeccd9189217ec1a5834d069e023c126825f0486091497a8b99003a14ac2c4828d16f916ae20585ab18e2340c021931b0226361c1268b708b570d9499d895d18ba33c46b5820700864c6c0898d5d049a17e421c821d0e261c6c38c87650f9e20244018613178216ac388495d99664c6c089824d12ba31d46c5804316e310e45b6d27504392576089824d263615941b2834b069a0d3c0478c670bf210e44ae824b0a5614b415e8025024a0a345fa8c430082082c2c4870d06f925761b2834b069a0d3c02d801d003e019c15e8b770a662024146875d1886082c4ae411386960d341a78243048a007c089491197120872205d33b06960d341a789111b4632cc205801f00ce0af429682451aa635c45d98c7b1b4a093401b8b710439102e6598cc106960d341a7824b0a5a0af40928243049a4c6c99d8b9f081631746ae8b6d18352e7e63a8d8b186a2db6021821f087649d2205c34b069a0d3c125852d057a00942af852b048609346248365040e010c10f87130e361c545b8911f0eca1f545dd837d06f615f466585a9078e2db438883e708160e2a4afc76506f9244666c89111892330499d804312be2ebc6b592f5049a087c5c4c7150faa4c124afcbbb1996257c5c4858919292e265dd8ccb173217cc2fe8043069a0d3c5b6824d0486091497a8b93003a14ac5cf911f07921d74251837b07b22e925b6c043069a0d3c5eb8b9f043a1c6c3b2837b06fa0f641ee842d174a2e245b64bd780860d341a78067049614ac10e871b0eca333c1bd83d907ba334c9938bc497332eec0218365178208343e3870f221a1c745c9824d043d2e4e99d834d069e090c12292f500b600742958b9317320f1c5e4c3e70ff12f0699d834d069e157c2b2824b00ce2e4a5ddc3cf00863e4c5dbc71b0eca0dea488c91104be31ea488d33b12212e2625180a708520f2400f852b04952dc601b871b0eca20041ee83cf16e1186e01a861a96e3159402f87130e361c5488f86dd0faa1fe404180810afa07cc06c85e3249d25f601a8713043d257e1a5834f12b31684058828c9223354c6b88c7b011f010c047461b92221d9a047c5650c35012e63f933b06960d341a7804b0a42150429185250ab6155c122824b049a016c00e801f00ce0a3415e89590702023c6b88da31a1231ec6d28caf06ce159410680350b120874389911f0e220e442fe8465232e364a047c34b069a0af41a7828d011e33c46278d03193234141b38565040e00d42c4821d0e26447c38883910bf2) (ReplayFast.packedGroup 6 0x30e463c840f0a8e10346a8440f99ba06ec61c822118f24c8c6c783cb195a2a2405a85030a0e0f0c2c2840d1aa200f4207875d06fa10e46d3440f8416103a206c5030a0e0f0c29183cb2406367465686950d1a07540ee85031b4e19bc16183311a6e06fc683831f0cc626e2110c1bb19ba1b942068a8904424c8c6c74a898a0a141c2b38565192108861108549040e140c283840f0b0a0f0a110c7130441103e1b587110bf2369a206cc07183e162404c81bb007633742a482070a06141c99183c50786334400e852b0a4645746648565081a0f7c1ee8cd724063312206c36b0a0a140c2838a8915062a1c2078389081a464a65fc5f91aa9325e22c8920983f06ec1e58c968dcb368c0dd449b93f227d42448928837706ec603849b183e00ec66e8549040e333467091ff07ae161c04d8d5b0dca10b422c9278983f00ec66e85492666331460f87670e3a088260fcd5b183e35dc6c1843906f9126e0dd8c07093632fc01e8cc4997f11646268c278ab646ca24dc1bb180e356c66e849b19ce32fc6c78c790bf2014c219920d1aa21164613520d8a8a47a2684c11d055d32fe0dd8c072666333466283d122a11f9628184ef09ea10b40c8837f251e02fa24dcce70376126c3f28ccc984f156c1c247e58b0e0f5c61386e70fca458465f4c2787ae026c28180bf032213c2279c5030ece1d8437384f28937126c2c38ccc8e074d243af449b999a06ec6038459085a33742a18d5b0972026c1eb8cc5183e309c381875d0ece1d842f1807722421b9c3ef8cd119ea0ef468480bf22c2126c06c80f9075606941c3920d0dfd1c0e1eb809b0a86307c3ae87670ec2448437387df19a233d41de8d09017e458424d80d903da1c0a93cc3690e261c6c3b2932b1a8a355431d85f90e211b96281871b0e2e1b94279c7df017e16cc0c8865909e515de2bb87109adf159c02e8259045d32466b791d7192147ee2a385451aa947b62cb828a9ab711548884c8b8ace1594620cc4123ae318260fc3d106f5260e10687110bf630f24aacbfb187a17e44aa43b58d1a141434d85030c62260a0ddc0b503aa07741da8c2f184a06ec6454bfb8a0a141c2b3856517f6475c60f4c8b87aa1a3434d86311ab60eee4e684c1165d0ed61dd83b519160f548a8c68d0d3618c46b2c50520c5356e2818b2a9917322c649c68d0d3618c2645d3251aee141428183a31ab6119c5aa8b59097a2c9a5fac5050a0e159c2b28c8b23ae356a378c6f107dd18ee28285070ace159464391d71a790ed61dd8cdd0d1a1a6c318863b1a8235546498c8717ea159c10484410a8a0da424c8d4511c60ed42f98c8e99273554220854506d21414281850723ae34f42b28bf5093235141b9915311c633bc1da85f3041a323e38891fa97eb1414281898396aa2d7c24489829753475c1d5463b8d361a3431883bb19ba1b2431d4b17880a16f2364c03d0a8e140c28a85670aca1c2458b844b08b649e45a48b4d0ec612fc3644b17807a444421691ed24f11c2628285071926475c6b9463b87b600f42a383650a0a140c31d8d83087e49e43ae91210e122c5c1b991531a1608343888b2b076b141428383b516822cf424492ca962f140c22d8d9509322d22471c5050a064542384c5050a06145c2f98bf522a2365231dc03d0a8e140c22592790ec61f3c31d845b16922d3425f86148c77112c2a385050a06049c21585f30c210eee66e85050a0635ec6cf809b0a8a0eec21688e30e12352431d8d8506e6454c68085fb23d118ee6bd809b077633746cf88e30c761c2666e8d9f0a8a1a3434d93251b0a18c49a383690a0a140c2838b1708ce35948eb83a5191e2ea4104805d04b215fc3e987d90d821b74207870901052c5e28285030a0e2d5459e83af164d238e21693470002001401e80311a922ea499283a51b0a35942fc846711c50eee1dd803d006235241d48ba88777367c8888d850bf233742a28d7b01364d449a793531a9210e41e885050a06141c58d8b1d162e0dfc20783b507761d729a9c05523b94d468888d851b3a0f5c6cf868d0d3618c42198b20a69f081c1068c6f058634029a3c5050a0e159c2b28c8f23ae35921ddd12106d20eec360871100b60e249a3534d821e101a110c54904414d2e12e821ea6931f542bc53478abe45746b25345a61e4a3c40144138a06141c8a3438ba23e1e2420a84130a2a0ebc1c553438a2e0ef29a0c505168a12245a6533f8bf2499c4a9530583224c1299ec3cf06ed1dc62928770a66f1b243b14baf8a422eba999c55724054cae1e8837ea64b115c88853238a0a140c28383c507860094299842aa627116427843cb8a06141c05885a107954c1632c84f487d30fac1f49186a603140c96583af13054b2e283897a9243140c28383c5078600542918384923f140c283891d12420ebc48f52ad8a0a140c72f527987b60dfa93ac13d24cf477c309525f83aa07742818983098212ec492897f24af05340de525585ea0bdc15a924f847614fa922c6950d1a19ca14ac0df0529478e8b881388ea306dc06546678ea2199a88dd11b010d4546093842aa2771f3c3eb51118a0a140c884c1270849397e1b991529b4b0b441564bbf97b6475c5df4da38a06141c6ccc5950785364e32a818d0661256e19d833912b5001e2a887f30ff61ccc3b2800706f919a6355863f0cd1309e2c3854d184d)) (q (ReplayFast.packedGroup 6 0x146c603897f08b21b5a28dc3a50d361a34318870d0a361b5c229897e8daf261c92f93468a370e942b285670e121c3428585150c221fec37c851b0e5a046488187e5027a1b9c27980390ab609a48a486e2874b1a6c34686310e1a146c2b285670abe4d044718955026605ac36b845f0dce0e94644826700ce33fa4aac5670aca238c396869b0d1a18c438693410e121a5428180bd0376301c37184f3029a1cec31d845908264d1c3398bf5093235944ed84e116c51cee28585150e75238e2b285670e121c3428585150a0a140c1b991530dae06ec60384f3264a1cec31d46d78aca159c384870d0a16145430887f30e66146c2af816b0dce236c31d83a5191233cc36b81171b49236e285851522811f9601f813c8b5f1d843ef85ae8e1b15942b387090aca159c219844108921cb49a38d5b180d146e2b285670fca1cb428d84330e11146e2b385650fca1cb4372851b037613cc12e8c07017a1b8c28585150a06204c31d841317ea1c2438687f30ffa1e2438e821d000a105c24c9347036e4c4a409c04318211f9628d81bb09e6301c2b385650a16145499291110e1218ec216873b808647a228dc5670aca1b9434d868d0c721414281850702da210428d8119022e1cb48a98cf323ae320a28dc5650ace1b940b6869b0d1a18e44c3850513021214281850b0a2a141c28d930117ea451c371870900724c42396c5050a0e32348eb8d608e1b142c28a86108dcf14142838b9723ae2dea372c5050a0e34548eb8c848dc714142838bbe8daf099c8d046c98e6a1b5a33ac25304be2dea2bdc5330a4a1702279c5050a0e322a207c0a505110ed612f8b8287671b7c3b9436980ba4b8a146c46716a906ee105840f009e06ec66e869503ba140c2838c3d0a8a13cc8a38c2506d215ec61c918d06260afc1348317182a303c1978b75041a0a3460c91dd0cea0ed41d99150851b093461e80370d92151428191e9237a10b414684ee8af716941058507081e140c8a38c250d1a1a6c318857a8d93141428185f90bf61a166148e5f181d13ce66e820b081e06ec346869b0c66140c2839147184a13cc2bd467588a645bc614824d12a915ee61c8c3d0d2a1a342818507182a19c43308b4316c60ebc59a44f3987a15145fd804f0a06463412684f305964ab461485f9051a13bc2df842d0bc2184489d857a851b15145fd865909da183494487f5051a3062279c6950d1a07540ee80cd014a305489c83312379082e207804f0376337434681d503ba1a6c2818d5b036e13cc6d1933305860b1427884f5019a47ec319919b227210b432c801d014a46f469c8d2f193a34b42fc861506d6082c2c787f30e22157c2b2915d1a5513ce0dd840f036e1a5434685030ce213d2207c0bd178d10363e9911f00c108860fd90f683771a5434681bb0cea06ec110840d1b4e367c3328d38881b103432f86631a6d10366ce86611a610886603868d0d36140c162863319ae2d9c5b184bd166906ee05e8c0703761a3434d82c50c662a3a0ddc55919ba1a54346822106d206ec5f49347269e4634161824d0ce6367c68085bf0b8215142fd85e10b0a4a5c2bd41bb8d2a1a343398221079a1a6c28182c50c6606ec5ea8bd117e64c943318be509322d8a0ddc5590b7e17042cb81bb251210141a1c14d019508866d186950d1a1a6c2818d7b1a5a0b143398d830c66198c5b384bd16c506ee0ee869506621a3434d8c9f1a92349416182c51aaa18cc3398cef0cc60c7c57540bd8376368c05e840d0376337434a868d0d3630f43188221185e19bc1ef865f1669088661e83cb180216241058bfb0a860dc4110842d0686114c614836b0bf2323a1a1c42d0a0a140c60c845f06ca20348a9875d1306303a110c3cb1802150c4908c19007a13cc222837c817b103411081bb0796337405e8c45068631bc2078c5b264a31ac8d28c7d0a8617e4409873b0f91103e3728c7c86870f2c62285890132150c64b8c5b007a0f743f240bd99ba10342a181bb0796140c283840f0d92356c37180bd193e18ec6a2820b0b120dac3e3872d221a0a3c1e283c3003a14ac8ae8d3d08ce0e44030805f190e2e441328246817b33740dd840d081e1b243718d5b079602f41a1843119510d0e1e583431961169e2d385788687150c01e83dd06f61d8c3e783cb0c16198464e40bd99ba10342a1803d07ba06ec20786c906f61d843ef87670dce1d7487e83650dc612e434684f90d36140c10580990b123acc05e8f87261e16c4388863106860c745718175067207b42f185e50ac6069438386848dc7356c28b870d0dc6150c01e83dd079632a404c87e59f0e19643f2470d9ab632fc6a244f38b1202641ee803d09e51b262078cdd07961b2464f803d19560f7c2a1843f06f61d8c3e7870d19621f2632f860a8e1b17cc4718ca90dc717e467346c9881e337436485f311c61c3467346c9881e33742a186950d1a1a6c33786310f921b8c36493468dc70d942c4820b0dc61c446cf875d088a20323e4c5890416150c31d8d491aaa0f7c32f88db22091b8e1ee803d06ca162410587c90e224414371875d261e137c406470d8b12082c2a189b906ca1b949a38d85087217e4386880c9373162410585431a8a18ec6a4836b07be197c2fc91048dcb0d9422588131ed62032207c0b50d1a1a7c2f881e703aa141c1d4934c881b08840dd80b519ba) (ReplayFast.packedGroup 6 0xce458753af824e054216cc15505b14eb62b583a0a7570f4479053a98e6a31ba9d3c0e300e9449601a9124a74b07f40f881f712352efe5df92de9f0f073c7c3539f8a424e7a9d1c021003a004c11c90f300e94b669ac92d8a74325a40f589bc9d5f3abc2b583aa835307c40d4539f8a46177a9cec4e1099a2ca29c9c6a10d261a7c3459392a73716641e353998d421a7c9cbc0a3014207a29abc0a326ad166e2cd8288a72b135c50c5393a33e092a9c8c1ab01994e3e158919b271b075c17a538b86e60db422d5389a53a117a8c9c37323254e1e02680cd270b00940a8538382a60be29c0c5d326d14dfe26b910a9b0b0ae46c24bfb89d22fea9bec21505f14dee108820f04d5291e06b8a46a6f3073c23f4c5798ae0cf29bbc18905114dd60e6835ea3df253c8f78ab28d87075c3615373872a11ea9b8c5910b754dbe0c082b1065d4db6108821505e54dae350869f035a052407081e8a533310c19c817525314da62c885bc8bb30e5499745d58bb217529b3c2b9065d297e17f8a5ea6cb1a8434f800902a12fee20f8bfaa6c70e9c13953618302466a9adc30904664d6a9afc6930d32106c304535d809a05429adc2b505e54d661b9836f08f54a7610a83730c0e14fa366c30d253a08cc366482586260d6a411c823104a14fa43fc87d10fe14fa9abc1af01994d5615a82f4a6a31224552534f89162ac29a6c3a100e20be29a4c9f9268f27cc2458928a67f0e841d5533d842608446bb532f883611ea995c53f08361de2992c0f303d14a36240928d08f54c4e0548288a4db320c9368c84a6030cec4d552dd862e4302965c4eb245d4b161588ed0a487059417c508fa11e490a8e3d1c70a114a9e119826c946f122451b43b380be4c241d98080a54b45ac2df5297a3fa16fa947c4ed0ce54a360af8428a4f308cc184826ca4c30ac48cd525f8562466c928c1d705f11b1636c86c4a47f12d42578187232d0d4e35883529d130074744522186263b0a906c5650e81449e2918521224d47ee0048166a3df122c54f511b8702157282ec03522353a26184824a9d0b04b40f44e83a0ba3a2474183cf1d09196e32d87caa3d31114401c3cf100547760c681850851448e01a874700be448a5f5cbeb0fb53a8e021803b1d4544be0b282f6a1eb00d401d8dbe976f010c5db40fba1ea03ea867d0cf1d7e0f4485e4353a25e0d4a8d9c6930d1619c28d2c0bb13dd44fe18a89fc83531364955913f035145368eb914d053d2d6e5b2898909122d6a7c1c06f04913dd605380c89cbb3dd472e83d11f05464e20e802c96a326245a8848b16c946264b68b0d09162bfa7c6c18d066536766ce8f831eea0f347c6515380e6091a870c06f21c1450602880cca11f03a4847471f8ace35bc38f857ca2770e9c24051278802177a888c013265d44168ec8248954f253c5598489154d43de2d689b0a1c30b9c12450d180be2e4a860c68b0d3218ca6edcddb1d9d257e2fd811712bd376e0b58ddaa11f029414f507b870e0eaa46fc8df1f0f077c0874ec3840644e26d3c5dd080d3696095842a9b3f1a2c34c863091bf148c29086a11a96043c46f80e50bbd36766ce8f7307a63dba6cec3cf07b23e026c2c181065d360e4ff85ad13dd35ee53e8a810b5a29c26bbc0e5053d35c64f689ff066e27aa6b5cd6b1ede0f5c7284d6b87ba0f3c72a4d65814a03226b0ca9114c60cdc5384d4b839a07640874d49a18243441e88ec29a7b0cc495d818901991b2601b805d1ade1b240404d37821234c602280c89a5f07fc0dc4d2b80821144681c5fb22ed340639982ae99f317ec08b82ae99e335c41bd4ce9857e0cba663c1ff021d24164ff898d067627b247ac8ed11ea0ce44824cbf887a4cfa658c547251932b601d8cf0995715347c347c98a961f22409c547102532a601e8ce8993f152c681472f8b921cba047c547011d327697a9126992f11146124c918a9a4cf24dcc1fb1371323e01d821c991b00fc10e4c8b8a8e47d2644c5671ad5321e01c8d4a98c7153463140ed81da4382642c0df24c1320e0bd923e990307ec9104c398aaa30e263cc6bd22712efe0b08bbe98df096467c4c458086331a621c33925b931060f79250901b0d94406480986ca20223f6c2070fd9082e099820a9873010c1bd4c2f8a8e2002614c051243909e604c858904f130962a8837c983f128c1e44285a4860a1260ac62d2549303e2748c0e98230294050911c87e3142495383f0981f10645fd4c01804a005c08581b5018d2fee0c184b297eb1a6434986091b992fa635086990a0a058c2408bd180da07a25dfc23905ed2e5e13092c496f70c2c18b824496c70b040de4b43809609445bf48df8a0e039c0f4483784220dbc2b98228906b20d441b853e91a307bc0fc81f511bd2316462848911a12b8e57183d9079e423a571d07f07a641ea544d0ed130e43b42438b588bab175429f49b981ae4acc90048118d6220424c1c0d90b8e0fc24aac0a50515247e34586930cdd238e359863091b711242238d548ee30bfc4c344258ee210923f2c5fb05591da63c484148e77119c981470da5164622384c16b123d1b8e08b85fb23de1b2a36bc5050a0e310231dc5050a0e33248eb8c808a37457c8bc440b84be15243b4800b081513ce08c8c42874b15942b3870d0e120e9431d88db0e7606ec27943a5874a1a6c34686310e1a)))) (q (q (q (ReplayFast.packedGroup 6 0x2cae7d2824f1e992c461298f9a811f023c8d946c99fd63f7c1ee8e6885372884a058aee811f101436490c116220a6ca0385910b4a4fc42de8b2b05361b241ae8b110d324d94501938f074e023c4a789fd237a0c0c9479188a6cb3fb479f8fdf088a31fa595c6c90592085416786930d1619cc14d808b06ba2c4434f8699193a4fb4175938f0bba4d94947845526d611fc8eb91bd1fe23fbc7fc93ef1e810eee1dd8b2aa8170c0c4bb5409889232b2a03c04923292d165a28b4c918b231441f46c9880a1b22047cff91fde3d049ee808f1fe12a664a28a9b09122a62893d127280b11142238efca8071214245894690ef14fc411887f091221da364c6c923651b8e77d902d1fb21b8c81854018b320f0a531ca7114c6268a364d16b27fa0bec588869911c60c6c2d286c8a7ff094c40946c9853612e434c88e3074e305436453fd8d161a4c339536b89721a6422a847f0d931b245ad53658a4e039414d86a10d3e04349b2800926d54fee8d784eb275d4d960239364a5f74bec30a44b383ae12ca3d7c7af0ec12d1e26584d7168d3d967b28e4ea3cf1544020845123ce18529fbce7704a639829eed3dd1ff14fa69f48efd08963bba9f4c44f089a40229eecf4104a63e7214dc40505354f5e0f787f0a7ab0afc17c456d8ada0912582c48916091b262e286c9251e2ba43f893c78bd22c325dbc453184d28de51b89348fe31fc45db539f8562471251ac48714694d566f58fe904b23e6a14dc29b2365482e6fd825f1e9d452e4f6881113f13b562b583f90bbd2d469aa8a7a91bf1fc491446c9a3122a244088b4c85374da42ab83ab0d32238c200939f0fde15642a0868b0b4a0a6c58880f50d263e1c46f81ff278e19cc36482cf16a20bda364c6930d164da4339869911c64e7c14785590aae15042d286c905824f545a8d1d708fe11545a846c9859a452c9f493d70d92375490593dd10251b263648ed51e6d4f1e36a93f696a3171434c8b5123124f1c3f8c7f127a541868308a7ca7f329d44d3833514cd3d967b183d11ec90d76101835ca7e3155c9b44a1ba7e20c6a496ca1b091224b29f4d3e91bdd0a6e202829aa7ef0c6c5018deb1f364f4479f5241823210ec8d84c99993230e69208c38a7eb00dc68153cf859e4f3c16453f3859e4fc617082cca7df0974047429b8d261a2c14d8670a7bb47249ee8df8a733154c2a490da9dab45649f4803527a23ea47698ed527314fb62b68246a7d740c42288efa85370a6c9b453e99e864f447cf53e78ace4f961298740a7c300dc8bb53d79bf23d349e88fa4a2b345642a9855520111b2612c86c89ba717e42fd8e049b974f5c6e48dcb0872374a9ebd3d708a210ec71953d79c4a10f470f53d184a24f4214dc29b23654e661be87670dbe05ac03f800b2361449e80484491ddd2c3e0268455275d0a6e2938541162203d435086930d3e1a2c8c68557224e0a3c072810b2732030c060867327ae06dc0d7829b059a07a4587805b00e24f849f1d1c91bf24f746ea51c9a7c6472479b53e384be09447d253e1a7c237e46ea8def011e37c29f0d1251e6e3d343648f42a733155c29392c127323aba9efcdf904ba3752868cf4521a23d0a9ccc557075632bc9608b11231a155c893810b01ca45ac29386a10d3e1a6447193df27c211d420c81e9273203340c7804d059e0b34158831aa7c30394350869f0ef2117c8fb912b1aed4f7e34c8b11231a449c4718caf0216039429286a10d261a7c34593df08ea10a40f484a70ce54f7e8b5877906364e1c1674caf802e32ba9eec25f04a637729edc5f90c254f660c6919aa7af1a4c34586730a52149c29286a10d3e49ac06180c1036e06bc16681e9025243cc15e53d585920be418d53d180ba4492587c215161d4f2e020845122ed4e36303938ca74b153c10e52dd844a1572588c68b16221a4c3384ae995d24b729d0d2c11a954cf62608b1ca5bb4e949d04a63866a298a830d3cb13592c462c893d10ba64864072933d0d261a2c58881ff012a043c06180c10b7a149c339826f036e08d4830802ca43308942de4bb78d5e0d5a5b2c555176d2c469e885d30d1648842d292dd012a09cc17d86930d162c4425c8672962317145b28b0d16224e942f4c6ad243217a25b2c5c50d324f1c408875516ca1f9c9e9c6af0bd14f462f693d0a51f1a4c345928ea42f485c2f353d18b22449c2de53cf824a05429e6c03b0e814d569aa89aa968b2d14244897ea7970cd45355355866a29a292ac30926da4952927c30926da05948979355249d4dde8e2937723354f1e57493c705f64f249c791bd244648a45b253c9a62e253a9e3c3570d5e2ada9e2c36f06da0eaa574d3a503ea07bc49149b595d20cdc19d89b495d32ba419a89e0a78704c422f4aeb8c7e05dc266849e936726cc17f892495ab4abc27a47718ee22b52451c8a3108126de5758337067626da575c9e5066a2baa9e0cc2707554efe20f84f6a77b139c33753bb829a0702241c39509052b0e06c80d715854ee613982e704dd2c3e587802c81f703ec28453b7872a30529c6c13108512436158938d065d241e48688eb05fe241a2ecc6990bb217529dac48915914ece093845aa7630ad43044d098bf63422451c8a305fe2252758c3cd07b63ac2830cb0f05993a1615a82c8961f1a8434f81291d092b5e8398e8707ba41824dec9bd15ae) (ReplayFast.packedGroup 6 0x34641ef81330b4a02d40b58677206a07040cd8661124d04e61d1903c816f05ac08c836b0072017c2338dd70a3a14541c887730df61b7c0088139016e01fa6ebc16b023200e402f8467082a52743c84d198752381a656c16b26212e661eb83df184e346482e8017022200941c28523173205ac65694092092307c82a4cad9eb2307c7aa4b99a0ba309c68c83a3022200e40b58cad086a2e62656cdd7195a3d6a82ed4a120ba346461383a31bae41347ad816b023232b26ebc03902d6375c7a98f5700be119c98481190ee6527637d86df027202ec03f505da93a417468c8c2707ae465ca4d8465293d527682e8d1907be528c825919708ca5272a51d49d08ce51861d1903ea4c7465c2329263293651847ac5263a4c63d52a50d05d1a32309c01c83d707be05ac21a8b99232e1194a4e949b293f3d541d1904724c7498c81d549d984e3d641d1905328c340fc931d42b26112e666138f570746413481e874704be2e6438d505d9a32309c1eb83df0a6614941c2801520ba112421a83a320920f24931905309464132931c533078e0f241f3926309464152931cf57207a50ac1c7505d8a4a0e1400a85330be634641eb83df20ba0e8c82990472082307c1e383c900be41341f384970232119ca308416a0bb34640b58525070a005429985f3184e0f5c1ef8dd71eb23d541e483a3092e3d4c82e8c1f1ead417608c84170f2a51ba6ebc54300721d1c12f871b20ba1be436e80bb0106002c09c4d19984e498c1d483a31c1238042b28dd70a9e38348ff87190e2a1f3c3ea8d190c29498e1d49262a937128c214526388923832915c3352455448e17f87f0a20316cc8809178834f05d419c81a68c87097c89140bf813606841ea80be87df141493141c58c020af20bdc3af0c8605ec641927d0f4e07143c183eea933118c60f845ea62317e408c931088f311e41d0410383fe06f207ec0fd038a040aa4bc44308823bf290ac1d7065d326e3558177099a326a4c1c0d9242a260a93ec50924fa1282a4ac97f29271aec18a835aa9231af41ad53678c9e4d9aa47c203155d523603382a2a9170174a44c5471725176e0728d77223a07a42ed8f82a42f485c900513da27a3212417c30f0c4618e2416c82f105a00b2a19c11d2865521e2ca83c8a3f747ec0f45485a71a0b22a41c54d21b7151c2a890daa9034b0c55b53f184264fc2a3fc7790da951f660a8f9b21810c4635c83110c7151ee15982f0a8f349cc0dc47219b9a17c2117c721045d2b361168acca8ef00e40cd80be97c3153c5f08c8e91d307d40fc88e8a8eb16242d9419d833a38fc0cf8e6a855b271459184d9163d08c62b382d304ae15fc3e987350e6608c400582aca8e749a498754718a0e04242035291a5222002a37c467261151b60528d369227152412f8912a8d71af42f85463839e44e2a20c62108f5062e0c59462a5d70114a205173a5d600fc08b9172a8d3063432a832ea8cf1124619546580aa0e12a31c187005948e620c8625254211f4348862903ae170c29f83c1096d19460c692388c9b1934328853ea8c31e541c652098aa24822a2fc0af07914e1600a9384a8bb11046a3545ba6522e52a1dd3292876512a257c5930b2a12baa1ed43d288551663a38c68a8af1c743cf545588922dcaa29c6110f321fd2a28c50109fa027c2c783bea86b0edca1a943ea89f1ae4a0b544d803e05426c6cd8d161e30daa25c4ff09f61232a24c7630f3650e2a23c455235d511622a8ca6a87f13f427d943ea41310e41be9209288713f427f85f908215106053802ca87f197c271543d8f121e5aa1dc79b0edd0ede28084fd0b0e0edaa1cc16b091d4ca628084ff265150de3cd848ea86b44843d6417980be0e3204ed0fd013a09ec0bc86c0a86717f415654318d6e0d6aa17c587077950b63898746a8571dcca14c71d0e8d320626c833b19010a5e06f829686a707f41a95427869a188c35142dd8c2e1a6416e822b054934460588d10a1bf437c125515fa2be3e4aa12c6290901354e2e986c71aa60a8297fc55325fd3cce7998f21079a3caaa11c305283e0f1a80bd029202e0f5c73a45ff8c0617fc35154219a3e0c14a0fc0e92239354e074828a8fcb17ec08e87e51aa61052a0ec1430292474a907c0df241d506e30f861d0a7d506635d83152355489e0fc9226a82f1884318541583f201f4913d2270201504e34888e2810f18842404085810e000404254118aa21f0c2fd9266a68b0f749a24b2ba05610fc8044b1196222cac12e82571e6d503e2b786a2a81b3f9c7f5865f1fd9502e976802d23a6019c15253f184220a9a14bc5cb25d2050414b53efa7d2400c81584511ded0ec629083b096233fa45888f3e8877400c80f843b1ded4fb62ce83c2a6d7164c2dd536589da19da50bc6930d0e17c23c2c6870d2218c214ac29525d205063c2873082770504002813a940b0744363498f866e263a0cec19d03423bb24dec991142e0ce450249b5936a26f2589c6ad0d522c4a9adc45118fd4cbe8028e7707a24062605c033181532a62a68ca89837152c60d4c9f8072327a965c5ed27e12c3e0db8b0ea51f1adc412523b8c4e4d6a312c625265d454e2e5923a992f00dc64b4c8f8a9e323a5fdc64d17f536163278d84a25f192496550c18c5a44ba7cdc57322a51c8e1b787228de31404378470f841a1c3a757d3c51d5d)) (q (ReplayFast.packedGroup 6 0x14e401580230a4e00a429a852f003620d441683af0b96209c06386b10a1249f43dc86830efe1e841f684670939172e1d78347190a172c06f87810de21e8c235849c8e7f122443c453d89720dbc1b8837319964d6423e905f0c2e1a24348869902a6075c0e781df096e0ff442d889505b61cfc46688b711b2214445688d3075e14f246cd05f06de0dcc23e837126b2075c34884b7119a210430b8153112a0b6c39f87c111a6228e24581f720b213b496b88dc912b0dbc1b9905f1996225242dc2fb10b514f63e0874d0a79222e852836f06e631fc7bc488383ba1a8a439c62305e521be08e8727863e0abc393917890bf0604195485ba272228a424c08f244921162c383cf0b61209615882f305e21a4490a43118c460c42366c54d0b623dac400453d8ffe19ec606429d829a46fa063c0c70fde21aa063c86b018e14f4366829d24b620944248844904b1af4412484986da0dbc12691ad07550a76424829d10b60c4c42883618d760d6a14ec361097250640f982d1004614bc8c591e1053a0c4c3458249054a034446985090f7e1bac42f81f300fa0402424c81f28322102366c53d10d62124366885ba35a4f12424c84928322252407c5c70bd116ee17482488a7b21ac29e85ba8da7122445b905f116516ee1b085bb017621ba2ddd10d10e6222c29c85270a6a14bc95a887e8a7b21ac06383610a7a4434947852f0a6a149c29c887f03da12e429c85270a6a14bc43988831046216c06c9205240114f6a48928f0d6e0d7c2e9834f03a207542dd86c70d460ba429e4361a9262072100c1cd2271031e4358201018d0a7646986ad11b108068fe880f0402008c29786d304920d8414e46d384020d6401486d303b2080429a91e116c61a2c871828b0541203e10091fd101e0a7629380290a6a0db400d83710192170474f88ac818f21ac014801b018e0a72455c6ed020116ee01485350d26192c145911c853b22ac2dd85270a6a498c99685bd0d6e008c297932b053a4c94a48925919fe281214ec02b004600a429a852f1aa60a2c0c78249242607440f381df22720ba414e532b805214d4325828b26564962996c37106e634ca931c5270a6a1702455c36d06e2498a2ddc36d06e216ec45585270a6a4a3c2e0532b83a2484a455ce9f115622c635e91ea8b7716ec2f085270a6a16f445853258d6e4dd48cd48b186da0dc474f928f116116ee2f085270a6a0db41b886590b76498e74f886e834f02ec0d3524385620b228f8c0bb044144362ee836f06e203c41fe506583ae073c0de505f8c424d6282ec64b0ce541662449059117a188445c505989124d6445c467981e219e2187c30f0c460bd40e78360a0ab14842968720a0a305f40a181bc9cbb16b42f44d6b9ad63972825c4df1395412618592c489571a8c2559042a08f19b433586a295ab2b5427b504587e6347a821c5ff0851274625e84d7099e2742820d23709e940fe26c81f1240d3a6e74d8e55007a3dba74dc03b00863a6a81dc4a50cad40d626a84cf146516462c885930d450fc606f85cb07e13f4e9cb93249a3334641af4f5da30a14fc2cb911c9eb31a1c3044f578cd6118a7aac66d08c53c8e31192e0961716442cb9224960b1e1c9cd8f2292d725ac5828b0a9ea70a042eb92249e470c141504f17888e044a417c6bb105d3c467918f11088a3c5a791c44708924212786c78706093c1e20e845e946f28dc51f4f05a0be10cc8324ec99e46110478e4e098ade18841d04e03892e319a6ebc4f709ea359e251845e850f165c143461b8aa2186a68ec36f07364caa68cc1d10549345e60880cc83271a249bc41158326045409f4965a92a259262ec31f18ba09ea143d1ed050e02a415241138aaa044a2e8c5d1275918e63108638995b1acca098670994f03941524c0d83e213042844c098b2e25525ccc6b523d508c62fd82308f8f47c409d478b8c5a490a385c4a32719169e2b38d6686d701741b544a9a8fe475a05bc435016d02661ee80991f9d0dae12a932c840f0f2409c8d1682b3167425483c88273344490883c481f350dc3b740f781560fdc1e2409d89524fb204cc36b02720f5c1ef83a90132411478190471c06480c2ad89131ea902661d4836b0272169c7848dc50a860264782800f1e1902661b5805f006204e41ef8f07181a30241b3840908a6128c6138d111d923b6410380990b12190ca16942b0d8203e407b809d2612056408fc11f0e15169e1d4836b070e0f5c1ef80550b4e415470390530a96003c8258457024e309c1c2852524c5169e1b5920308b2150429185250ab6329c2d3904d1eb6346482c803b00be119c21985f90f161c4c3f5478ba23e1e241c6841107ce125c1e145a787520dac5cc800f1eba3834a15946e801f119c2b28367086617e43c5800f00160e443b7911f221a1f3c3e987c70b4e182a5cccf57122638121b5c13907ae0f7c5cc854307520e8c7008f01207e40ec90184590a4a156c8218f5304be1d1c38c87150f9e1f542c185ad0e8610cc653903c82730dac09c8b998746410209cc3df17320dac09c842d0072150c1d483a31c0232b4821451d8bf24bfa09cc13908a651821b5cb99085a0dac229851d1bae3f4c08c878b8bf215942a58467082a1e2c3c487d50fe634726ebd04d016e34661d48e088a3b2e641b58453085a414405b83a91c190dae1ef905507be) (ReplayFast.packedGroup 6 0x1976215845c8ca30cdc433460b908e0cd443345fd8b8e4f5a2e5c303282916e607885dd27e116be26b92828b1b08547e642f185e60bc41f5c68928c506360c683ea8b171ac491342018d221a24100832e8a7b3c346bb4539865e0cac2cf840e8a6b0c4c8c5452f836e149e05392348a27144c2d7451d8ace1524129857e8a3315548a744b1808212c2286d4971ded12c68f1837c88d71aac333835088d3374c70685fd1c6510be2c480371955105e222843321650fb6220843f085e42da0cec19d23a10fae10a82130caa0cca07dc1f109ae02ec07d43e9896e12c432484f6877b39c480083dd20350ee60fd918087131ae431843798b9244f49e943738c460bda1b8c6910ce50dbe85c8ea107aa42ba1b6cd491d6a42c41eb8ea486c72b8c8499083079a42721a2c6c501050c3e88c8b88853b1d5c376875a83d7023c65341a589da11820cac7f327b5047e2a28bbb0ff1036e35e91aa80570ce48e540298ed21fca00dc36d06e6006c39f802908b60de2014c73f0052417c06d4029805200ac460411b9e5a3c742178f1a8057006c9c583888053006c9c5802a8037006c0148d37278903767828445086241ba011c5fd10dd006e06e80230036231c2448840818f0cec941401b818e006c1b6837308be0b1431b40dda6b21a441b8837306de11f40eb84b720be008c08d88cd0d32077c1fe86d319961a240e7885b018e006c1b691f910a203741d7845f058a0b0c89c905b065e46e208dd05f1081031e01180c706f2036e2458840818f008c82f802b8a72149c29a852f0712046c45c40238046006c1b6837308be0b1431b88d28047008c460905f11a5008e0d288ba80371cfc06d8485003606542938535004616e40158345077900ae00d80db032a149c29a80230b721224242846509720e24273802b102a02ec08f402b880220c41f688388047036c2448485003600ac15484b906da0dbc1d583ff080a01dc14e81f1004622f445b881d01b202ec07d81eb0d520ebc46e84e71199008e1b7836d075601dc011852f102a0d8c063886b061e46b4125831904d90d8e05d81f10d6203ec06c80d708d50a7606d8489103e036c242829d068b13b41f4429d81b6006c931819482af1ab42e381568037006c06d419586da0dbc1b9829d068a06541eb83631d390a761b78373053a0ee41e88eb908ce3aaa1b1c4671d3106561b6836f06e20dcc0ca434587ba0f3c0f5429d86da0dbc1b990b508ce42a20f5c36f06e20dcc75384671d59036e43c905f01b622b20abc7cd0f82303206ed05f1159036e015887902ae06441b793590d320dc41b9847d03be0ff40eb8691096e22541a2815320be12e41b1836d09e210b442081eb11a6233445b83af1d36036c3d387a10f061ee4974850911221ac406340db82ee08343ff849d0d06047498186f10f22036c06e801082af417c42082a906de4d6434c837106e611f40ef83fd03ae1a4425b905f0972234c42888cd116e228c3dc87a119060cbc44e40e787a24252015c53d01ce0fac426829d02ad006e01580230052006c454848910590fae0d280e7077a0fac244883301ce0a741de43eb853a22ea1f4c8bb091220ca1dec84f0912207a1dcc36f06e20dcc86584672185039e29e80e702ae0e260d288bb06f3416441941a5890a121c41d41578a72149c29a852f1172230408dc48b1069039e29e84b906e20dcc073811b118222fc0f8865109ce2264464887f2531046e073842d0efe046c08fc36d06e6047c2338e5718fe3a7208fc36d06de3a6463f8e52823710b41b6836f06e20dcc08d811f02ae31fc0cad0ad08ce428a0abc36f06e20dcc7bb84671efd047e08f8467085a0db41b781571eda42ac01d851c82af026c1b7803d07a20de43ae9121077a143428b917718ea3df208fc42d06da0dbc1b9811f1ef231fc852411f8136066c0ca81f109fe0dcc236846f023e1aa40ab803d07a231fc1bc8f890eba45dc890934282af026c1b683731ee2350c85b803b0cba1fac97f87130a2e44841f483be823f0db41b9811f1ee242dc01d855325f61faa08fc09b09fe0d8c1b9803d07a20de43ae876322421f3c1de83b90a1a145c28c838907d6182c3608d91023d046e0f8842d09720dbc1b985cb0136055c01e83d106f21d743b191210f121f3c1de942f0a1a145c2c5858d0236481c3059098823707c427f842d0972119c23484171a4e046408d81a50dfe1f2c84586a90c15055e1b6836f06e6055a3bfc36d06de0dc41b988cb0ca2139c44d88a911ae0ce42e5884307a2055e83e846720f1039e29e84fd02ee1dfc07388c1116a443444783471076055c0f584011036035c36788a90dd202ec07f40e78a7a21e429e877f1032122441e80e708d720c4886882681cf122425c846b11161e04418888d01ce2052446c36f06e20ff434c92e105f62042445c6b103e205dc25c91c710ff04cc8df484386de0dcc74784671d2111ae06b86b1068207c40bb84fd085a11ac36787b9181911ae1b6836f06e611ac237888a907b1ac40f884b9116e1004886881d112222b405d924c903312e40638819091200ac01180290036209c4188401102a0ffc41687a310792066063888d1166100440c83ff114e230c3d1c0bb13711e0619d88428eff14f425c83ed0e7f14e429385350a5e21fa2e5c36f06e20dcc843846721190fb60bb81f10e7e))) (q (q (ReplayFast.packedGroup 6 0xed4626487199ba0e945c18c4d0a9215f4a1487da90db0ea4662486983aa077410581bd019514ae43485950a56333229bc0130a21123e02f848e8a570f545e388690a5614cc29b861d0a0a140c4368405186a0e8c2158cc919a212642338b5709aa2d4a437c5450a9231f2436c3cd198921ae2fc85fb1a8a4ab467748698d1a148c29b85330e41219e29585030a0e4c8c8a383c510ce0074490915d10d20f7c5ed8bf317ca152c0078cdc90d312e45f880bd02661172433c8671aa20f7c5ea486787b20f6c5f8486589aa2042431c4bd22cd0c364ad8919066e246a17ad279046648ec1118225061a19443e64201860e080448682f50d0e518a430c01522f5216e51f8a31091624d2429cf9b182921464bd84891679123e233816b0232123c3cb911f0f122392427c5fb0a9619842c486130fe643f43998c5c909b15540218439189d211e22b93529087364c15e484186ee1d0e3b1875f0f9e1f543a1483f862e18da41ec3df200d20ee26a92828d4f1a9c2d692f090731abc91348358b5a1fc20d3c1ed09c2069a3d1c4d70f4520ce20c847c90632a64416d4031296121c551482b95122d12038c07117a120a6356922c904f13548b34823a1220f4c84d428981621684144481f8302040a077c0ef0059207625c8676903707541af4819818634ba40bd2c1021d1b0e20c92af09ce1b0a201c0a700a203242ab8595080616f240ac001001604f2402c6490ce1160e05193908b03135472e450b8b06142c2c047f98066243a2b5c56b281d006e00d8f5c8fd7006c82a47cd80364a8a3c1c01b25d5193600d864c8f03006c91c472180361c820c5c01b03151dfe00d94788ed3006ca05475b803645123aac01b24e51d4e00d941a8e7f006ca0e4737803648f2387c01b24a91bfe00d924e8113006c04445d980361762378c01b27451b4e00d8bbe8bab006c2ea46cf80362fd2070c01b01c11b1600d92de8cfb006c89546518036461231ec01b250d187600d91da8c2f006c6e6460b803644c22e1c01b225108a600d82288b73006c879458d8036170a016c01b005914fe00d853e8b170c1409c9401283d14ee2fd92fe899f0854108830b10e5128608b85fb0e1d11e63108d7e882f076c441424f8a4a093a1dcc441082d0d4632493bc868f15bc23c432396863122190c03b0fd507f60fe88e8861b0574a3d42f18c3a238a16ac6b116250a4600d828f05ae474a127c52d271105ce22a93fa82a713745a340c5a4224532013c4470f8d006600d80c5004e00640b9853b0a5214dc298887d10da496c4349283099e12f443a887b21e221da062c881004e0314434887d24461d5c3e081fd0a5214dc2de886d22ce12f443d801902e613ac33b40c58c2e00640b991fd004e163414882d7068e08541088213102e220443480d70b9207e435792291f623e7465e874f06420c8c36782d50f96054c3698864804f21b429b8529018a17842de8215042605cc8e288670032009c16b8677097213ac43d926d080221c20c6d039013239f2062c027080a2202013c02710ae031444240278de20a4416b8027031a093c449418d842a08443c580270de21b12013c2150422009c17d83030b720632013c81705ae035c1078211004e21f2127c22d049d0a4e0fc86e90dd6450c3aa88070cfa0d5a148c215042605cc8e2886683971ab41dc41758c42238a062c215041e0c5c1644027a392162a010c4cb24d9006600c8215042605cc8e282d70422219c423887d02ea07c40e5858d1f3a0c8c1498291004e2194062886922d60bc40108856804f0b5c148829309f60d1c11682d510ae1ac401341cb842a084c0b991c50c160d42062c4fb05ae0d1c10a82110d62488c3ab874f039612843e54027a51e21a200cc173004e0064186916b102e031442382131cca02ec436430d842a084c0b991c5061a21a230bd16b02e50c363058fb082e71bc410a821306a2221c0b9863d06760cac0c0884682e70c34443835102e614ec29485370a62208c184820f042209bc03b82fb03ea20143a986fd042a083c432815502e204cc16643518de221a20b9c6f102e621a2127c2150422084c7ca831f1f3105ce42b81730de214ec10785290a6e0844298888710ce18f43558f9d197a3d0412783510eae1d3c30b81f5104518f632888688c2f0b5c1a382150422084c7ce8fb11f9a08b414982910642219497781cb0943185c9c1446ba56614220c6c30305fa20a20b9c6f1042a084c0c6832d06561bfc31e8173030211ac4528861112e233c42982fd0e6e1cfc25084cb115d1cfe3d58759225a235239bc46b10c21bfc44b831d05ae08b410a820f0422084c7ce8f371f2a3e648bc872921fa1cdc389873f1f5111ae10a82130656060423588468e7f443c3f54669807a4c3a235c6f108d60cec434446b85ae19a4235822d10ad19a637f886488d708441078f39042a084c7cb832b03020cb431e818d063a1bc4434885710f6211c17e84cd03de326c23586690076154c8af8eb28dff08541088213065a0cac3489250861b083c10a82c885e30854108830d05e11bc6378888480430084107821100323d047ce809704a237b216bc8630422084c6bb82d68de308541078315059116e6439883e85af218c2dc86f1080d0b5619182d505ae461a378c211042644da369c61705f11b16450882b0912227a333c4d92505) (ReplayFast.packedGroup 6 0x1041058cdd0a8e1a3434d8631022236549568d0b022e0e92088c25106ea236c020854709f2140c28393cb10fe17dc2f9811108be2dac9a08b39169a2d240ab87c6822309441ba88db0082141428192ad085604441d2c13f033621d21b5cbe5255a2fcc3658bcc852b09441ba81bb11b633740f3cc8b0ebe1f541288547074a0754a3885e10af1078e12881d519ba151c31d81e3052a102c5ed81e718c251c40dd85e100820df43af87d510fd0a561d381d483c707541d38cdd0c76102c0f381e318c1079e9ff825083c7337431d82510a8e00f4205837d0ebe1f546448d150ec61f3c05e8d730d960afc679417b82f61a34282869b0c622d620bdc1e306d633342828c93118a075434685030a0e368c1e185230a6605ec04a8721080d05ee283850304a21414649828d078a007400a90630826368c1e58a8903c60dac0ea869f03ce025c202911d16b61ab42e38b55159205ec14a8ce122ea2f1a266c22d052d078e146868d0a0a1a6c2838b3b03c618d417d831510222bd21b5c50506d6324c831441586760d4a205c25106ea1b921b5c5050a060ebc6498b5484a3094466241e38a0a141c0f18b3a86d31514233800f164d09461d481d483c71414283885083ab07540f182511721078e0ea81e305f60a3466b868d0a0a1a6c1ba8bb50c6a20ac1b58d5b06d109460ea81e305f61a34282869b176a18d4128882a86d707545da8ba30e1217e420a41d583c6075412d828d19ae0dac216816f022613346aa8459187a102c66e44cd83c6075443692e486d71a6c0f182fb0d1a18d444041d583aa0dac5fc8b7903c60bec1468cd70d1a141434d863518fa20ac544887708b21a121b5c1d516f2078c0b7836b0c3633721b5c1d516f200cc0f1816f05f61334635843509e61bd436c879906d61b5a373c8772795186e62d8547248231ac9568c7d0c36314233ac7150faa2f720f1c1e3170510560ea8b791722010c447436983aa2de421682511722010c22f8409111a17ec447425183aa2de42a9842d051a335c22c845316ea2e8c01f85f90232094420a84670dce33741d286750e810946216828d19ae140c3c887890df61fcc4a9930527b5078e67383690f2a094464981d5051a335c2828a89105611640f18685a7c2316a0f1c7950a0a324c415828d19ae11641608685109a206c2828a8906361414283869b03c60be48eb82d1196a33243f28cd0909b1414544824d022633123cac68504a2324c0ea850515121e5401a8553109a093497e821c909b07541288685192614145448795109a28da3cacbf9006605ac3ca86f90ff6357466e47e588ce1f92396c16b0c351a166498685051a335c6ad85051056114c396816b180d1cb6603861b19891a169568cb484a3324c0ea828d19ae1414281850f0be621dc2fd85f910e61a14544882b02d60944396842b08a604448d8886a8e5b21cc342816b006a1cb466e825f032d1a1628285030d0921ce1468cd71ab60b0467e46e5851a335c46d86e51aaa30f42188d5b1b291b9646d828d19ae11142198c191ab63512319c0350e810da61b48b8b03aa315443980350c66343c37286db0dee133468d8119086a04f2266c28d19ae1a34282869b08a61332372c035110e1b942d5884d84be3372319c5552482346c9568d230c3633aa1b4c6331825094601a825106d118ce34685050d3613341468cd71ab6346c0ea8c550a0611646918d0f0bf2213432c814d09e907560ea8cb903761a6c0ea868d0c662e0c0b4894e9123444c3fa48818a0a20aa384cbb5174610e45c846958dbe1fe20eac1d5037609346738cdd170621b434685050d3618c4544807b0ff107769b3853e83ab06ec16281d503ba140c283916f0d2a36648c68bc7037222046928b911a82066c38448818d2a46348b78bc70a0e140c6cc82c5110206ec66e854711b645441e88d2d173a066c0b587c68d2b1a3434d86310d2a1a34338828d19ae140c27784f522de0b1428285031122397c22f4891a2de078c34685050d36141c1d591d705f2478418d488f972245dc5da488d8a0a140c5c38e5f1745222e1ee8b64910f00d402e82510105221601e837c8daf460c36b4883804a0a2a440c881008200dc5ba4881983200cc5c8479598d62f5c5fc406188ce01843ca930290371a3440d487f874a15e243ec0410f8d0186233806090f700ec97f48778bf217ec43b8c6a90f314142818d071cbe363a43bd2ad18a121d669c92f919d921ce0b5816d171519d6115867504b22de2437c03f27c9133631a882a851b0a3425c81d503ba491492b84cc851b21bc14644c5944612fc50e428d851a140c25d8b291662131458f487192e225cc2458b1a90df12e492244bb90de134425d8b2c90df2c8c25f8b1c899b0a34281886716622ca426689ca90cf14ac4e784bf139114ae26084d91659126624c84d3267912664e484bb13890ed629985250b790a364338ccd079a331414683a319910a3614683a917050a364388867199a3374295868d0d36141c4398c070376211c4378631080e03d41da85050a0631ac24c828c876b017c03b83b5006a020604086df0fb62e22439c68d0d36140c0b5863102b521c64338ccd07a63382433c5030a0e368c43383c290d3155c2de452b90d2141c281852b07863332436c05d00be18ea434c405079a0f542f084b910da33745e3886910e2)) (q (ReplayFast.packedGroup 6 0xb32630c62b0ae9316e53f8303129d31564f6892905fe27a21e5c04b0795214e429878a950f25045438489151531461cd839d121d31367b38e1504be426a61ec7550c35265e25e84d7132d304e26a8c129653109c8124a39869a16e401681e9025a0be2508c5951a3e28440b381e89423062ca2f422da28608b24e8ced31f3e4f2c7d449379422284a453ca39126e1224520440b8816229a116c22d241d131e24c8b29163e131c4e5449993a2126260cc4d32729266651d84cb13310a5614a9280982713844cc4c0d8a8e1c0c1bb4b5782be2d5a4b8c62912e1302e73783d12015301e70d8e131b8e34ac6ff42f7a7aa0bda5fcc013003a49fc0674bf5801204ac22f4bf38b720c6a5f8cc1520c52f96222811297c311149fa4bdb9b3e17c25d2c5211749201640284f697af0f0c1e28523002a033a5eac4d710212f467fc8ded04b23e725e6d1eb0b352f1e7a08ff904be37b223bc47708bd249e1868926977f13b42314bbb84762e8a5dac6b50ce121be2b3886e8c0b18141644ba38b6a16dc1148aa2973b16dc59e4b97a5ce35fa573cb5f16822b9c9368aca972350941254b8b8a86401a5c3c0e1198d2e0e0208ec696f3153c9cc4b759cce02647ec4b6b82da05bc6e14b6388e60daa5acc5a30a7d2d5e20e847c942324ac2448a1096ab4efc27a4b53814e0ff25a4c5ff08bd2d1e5648583809a160a5a2c14700592d0e23e862e967b1d4c3184b3984da019c13683119afe1a74188475b81821d6a32ac6551f192cb62c88656964f218495b4b1d8c0203320b3c01d02cd2c6e8ec824a962717fc8cb4b0383a6079408745038a060eaa57cc6d70485063e5648601031d2b8e1e585f695a709bc1398309117d2b26085810503d12a8e315836a95330d3c150911d00d62772544c06b049122d600e88b4946b21c458f4a318f0e101a013c041004d28a6311830b25c1288e3598506940b10142df49dd879609224e4c20506360b9c0f4444d889a046a4dcc5930c9e14fa45ac013116925ce1f786290a7d079e0f3896515f2122457d4971873615d20f3c1e70916121c581496787560ffc8eb495b83ee239a4a9c16f02da374249ac3ab12630e54415492f809e3592490d3ab1e55246e7218e4b079e391a48cc4470892110c85d49118ab23482315c62b0c4e14fa487c64d031612d22cec59d06d523a62918954850f0a1c15048e58b2e14fa0b3c02502cd23762fd85650375175e1ca8406881f103c29191488517175c3288d850515236e047937091b31a3c35085f0876700cc1d948d7a4ce04fa322c5c10c8a14fa46ac6730d2215d411448d38b2218d42e04347868e0eaa467c62f0c6923366a58d2e8ca70cc432981dc919722f434892e09193471403c87c2918f00640ec81d10e7e06e22ddc5710b75231635a91b30be1230e115804b0a0a0bb4460c5910a7d1b1631681650c021b1245fd33907550fa61f484f0917b1acc33848bb8ab2227245cc04f25a1077600c822503b922de12487550b7207a245ac01f0ed122ce0ec81d103790906120802c914b174c60888a4915306d40d781e88def042c45446db8db61bdc09d4695888e05ac60584b10ece002c34a48afa422101a456c505059922a602684f30b061b5a453c16703d12296202889a9147155c2e048a18aca22523e3cc970f8e1d7a44fc3fd080d1d0e2228743192d227658585bc91370144064489980a2359244bc24b0bee060496048958a8e33c2449c30926710c4635c917d06220f2c12548918c020322447c2b70059223632f86651ff9221e05781e89103007c215487f816600b243cc12902cd21de57b82ff15a521d62a98c8c90e7163423e486d8f361232435c58717c1219e2c49100909b193425a481b83121f960c2802c8f8f1f5428547c3844a17023cacd932719080615882008e4709f40c4924922391c262ab801a8dcf0fcc8eb46e5888a4f8236bc06f00d607a2369c25f02251a8e2a290fa84631514118469f864e07a20aed2db02ba10aa34dc55123e91a3622887c322e23092342cf51205e097c6fe467d86121b4a279c10b09e502f62a7821a80e302f40384647817a4a122b5c0bd0ad518f605e8fd28b2302f42c844ab817a12aa31dc0bd208518d605e90468c3702f48fd41c5817a07122edc0bd0bb5180605e93968bff02f42ff45f7817a437a283c0bd284d141605e86008a0702f439144f9817a4af2279c0bd0cf904ae05e812a88db02f431e4413817a4972205c0bd2345100e05e8646879702f48cf43a5817a3272004c0bd00110dae05e86a283d302f40f44295972e4f7a146ce291c3a0f6c6db4251817a17fc6d2420b814e100c68f41e792d212144b341e383c6079c51684891451079e2458a3483c724bc4988485126507563a9863483771514448861082f72774433415784d24652088c03d22ed02f61288375051a335c66e80bd0222356c37281e7180d044605e825106ea07541468cd70d1a141434d8109019606dc318845f105502f60f1817b08ce0a3466b8111180e02f46ad8be4822309440f1817b08ce04442058cdd19161d8c3e7836b02ae1b9c63e415784a2322c3b3871d23fe339c12881e319161d7c3ea87630f9e151c0bd846723ce1b2c43f8659122221e2088ccdd03c605ec236846704a20dd40dd88db19161d9c3b1875f0df61f3c3ea829506d609441ba81bb11b6) (q (ReplayFast.packedGroup 6 0x1d026a1c08f0c6935061eb8e6c98ab449c231819d0382269a528d3b710550bf617e8c548313062431b8a8e85fb0bf45288301127d34b6751853a994332843eb4bf197e240c2695ce771df240bc7eb9005033619846664bf19cf2401c77d8d2d1fb12af62168c26954b012c66c8abd189128c64a68aa5090e2a72437d02d1df63d3c4378fa683130ea4547831506160bec0c4829b074e2fc416282bf239a367c3c28bcd117a34ac6538d41146134ae024809700ca021c5434bf1951e0c5417d818917e234ac3c288bd1a8329c45458d399522199440849599a2251a44ac4d2d83361a32695cf4f1932401a693caa716ae47ba692c1d9223933fe7f68eeb08a23f7a503ca07141e0cdc5194b2b8cf2101a593cb2716552f367f78ffd1dda34ac7e64b27888a1104801450da92e1434224902a957b159c129886f0e8200ec71f4a319a4a29c20c4ca8f0c6e0e9c1d49407151e0a6c1858a31021a041c2df86b311c6023c1d2869d0c42329c55e92b7248e00940c4840a94632a3c1d383a9280e0a6c5e686b31b3e0e9455e8a31164d2af618a830b0b4a33fc1508f37157a34965298a8d12822b345224d23a3da48921d2c30b00ce16ec1d291a111c614849b54a3f947e401268fc29b286216fa641ce6d00723bba63ecf4116ca3fba5f8cf4119323fba5e6c29b0b7d2ca6117853e947f3e7c1298f4285ef005c8d340c59f3615cc06242a3885a2ca214dcbcd292210141ff82a3060a0ea463e84d305362f3474192e7074e218400c8a03147e30548768a3717e235ac0248a150b720bda5f8c25d18fe40125e6c40518fa0a8c4308bcd18fa134c53bc3a719050a6e1d483a717e21784a48829b1fda3f847ef8fe9088a29da5f8cc7d054610144308bf1179b1af45e6946a97e30e9c5f8831a9a1f0e2c3794bdb98fe2f6c7a34c85a01240741e88e7a98fb0a8c2f68405075221842f09407256e22d404b802f008e31f431b8d0f224e321481790051df24d6c7a64c8593a21c0c7cf8f4310de3bba4e8c5150ace274263ec4050bda218415192b7116a025c0239407059e10142f6886105464adc45a8097008e47b498a94070bde31f418d8d19059a0ca44ee47038a8e1c0c1be4bdb98fe0f4472649b5936a2f6c7b983d51ca12f6e1e683d11cb126d672a8f6f07b63e02151c2a30d7226d4a038bda936b0a8c35c89b517b530369fb825307ae3e9a4dac2a30c6e0a8c1d4830b1a1e0c544da4a778aca30324dad44f05f61ae400c849b10624f7417886310af61a4468d82c1029a0cb464289b5091229da68dc45f059a04c4421842a9a1f1ae403385bb0c61322e9978d871916151c020837d1a1e1d8c7338ca11cf5322e7ff90011f663fbc7e7900906ce163c6454d0f87a240746818fd085470a8c0248405003221841d3940725ce4b6455342a38546343c68acb1113f9343e63e83a706362a9c68a92e71a1d3456202886107520ffc1518aa718fa0c6c1d38d1f0bda25c41a4801907de496c687869124b22a3c0e690411b15343e24081cf24b1342e7f18e6907a23f7a151c06725ea31f48d082a30ae2077c683d13b154d31f61d38c7c99ff32647ff90051f3e39b42b28253279933f60e781b88e13006438448bb880a22ea279c10509e518ce12f863285eb0c2417a401b8032006a366c3dd0d992b360fa8acc8eff00643bf4cab8d1232aa46dc40511b51a36020868c8a57135c29547cda5da1f32666c451282126f601e93448dff18b437f424f8a66093a2e1c0190b851c8e4de8cb68c9f193c66640e981d21c8a679c4a308a6148c1e480250a4a10a2678c093011a00640164cef8b6e16d41e5c0190a7d08be11583ca841308241174ced806e4a42366c5890d99176e21e9310869f0d3c2ed4acd8b92448a007c545001d1c7e12c871e957b2af45668a0a99171514250c31f0941138626884e113a529de6458a7681e703cc0f44ceb808a144404b4c5b98b627f2673caa70c4a47ba48cc9191d912d6600c8b5899af117c23184e908552bc657884d9137528fe66b8a3e99c312dc25a845309ed1136360875d06f910de21b844d216d337622e838499af261c1818b0c8e6f4db439b4cd1896e114c42647718ee22c325a7c4e113c2136c4e94a09946e216c96c847f073a464a096c12d03d126f6025825516fd264600c80e0931f263c4de833b066a28224c7c99b131e2642270c4dd09c22d3a666c2b90659332e9af8616851b0f541464add969e2b7419b8afa8c1319343044cc9a7c6078a5acc61716b133166628db7079e36fa662c3dd07a238aa268d2c709a12706095863a89a71ae45ed44d1855a134426989ce8c3b135426b89c087df16dc35a861d04520fba65ec61706d532e6086810703d12eee35a822b009608445dd497392e60daa3f5c6b90fd529b655d833714d924f649e893e86a724fc4a5893d06a5321649f894b190a0d4a65ac75311c5324e6498a7a974b09145d2824299570844348862b07490f1605783c4993b0304061802c976b321449f4b2d83062cb249dc1630eb50bf618182fd12750d4e64d835294df0cd453742f185e2238c348861f0c3a2ed264dc95109aa250249ec951066e24f2649d3011569323619b8a68991726a419d8aa89913050c0a4802c990b254419d8916965b076c20b81811659320e18d8c7d982a2a9a63ac189057931ae0eb88790c36) (ReplayFast.packedGroup 6 0x1b14547829526aa083c8b787e512c647648fb83ab01ca22ec20e841908ea4edc76882b10b163a0c085875b031d1b1662d89fd120637ac03e894e849318dc12489fd052a45bc1d592d5154e0e541c38ab71206253c54a807d03e6260a124c4050c6e2a9c8f789fd0e460a54547916f07560ffca488c5b26aa3e6c4b182490836106457b858b1d051446929853e849345bc00c9149009e14842888249157e1b1423181b504090c061808ad095ab117c231847315a92c165b5917e95ef08ac025896300320eac2f785ed07361b54239859106d60fbc962865695eb05341674ad98226375255fc019029a053c10286c487d711ec1f5847c956b041c8314aa986d615ac3174aa5806e01fa153c1d9054d2a8e09482bc94ef364c95d84f094eb21b43b14a5598a246ba524cf83090128fe004935c946b41cc708825f1ebd28ce05292d88c2b4c6422e460f8c2a143c3074a318db60212508c14f168927762c089ee93a712244db85ad155126de9a88ab092c71de436a847b08fa15c47c147e5a8fa090c7cd824502c65092197c0e5262509f6196832f04fa1f9248ac9b712c62b6419c8b14921347543394337922a0cdc4844647808e06cc0d6864693a3188404786b328260daa0a9c15313a525d657b8abf161249b456c493d94ea204454d4487890e28d2438c93d09162ad46468a7a890f21c4592848712e926f659681b8934f2a8453a833b134d20ee5198a0f107628b24b1c9b7137d24b60d0819b1e39248615a82cc893b05dc24e491b83ae33f2253c463094e117a45ac18b096d22be23d8aa6886f33046018ce30d1a32ca031c063021210da096c04123e504a6094812c90ff10146a185be90df25c41144861a2d220aa41eceed1fde3ff43468fcc886f33ac031411b8876046c22784369073246c49083d707ba3c62419c599078520b660f85332935129e253842a8fd31fa4736883d20051fa63f483d907b639e23f4d02907ba39d21dec9bd1f5d041e08383bc8fa33d040898fee8eff154401e8c4e8ed3111c775459d9ace118a2ccc5990b391d4e9f784a320491a0e6418041007a38fa283c2fb0c6d0fde28389dc8537258c2448af4824b04949e14189925a287a034c8e30b7d018e1d4806280cb1a0c3e840638ea601a40318189020e1b241de92d5053618dc1d3840707ee2184a1881890ed2012404b8065142a218414d80cf0a462a9c1e49481106640b47d3825710b51da61a491ef22361da41448d110b422c1465592a1154d1da65538c1513fa5234588475380d2347c03143a5874e227a031c06300d20624364863718b5018ea03806285ef0d3455141398eaa21fa031c06300d218da031c06300d2062462d86c880c70a6c0c480690272165403185bf0b7a023c29084010c6e508417b4139874e342c997813904ba152410d87150faa15fc2b28c0b1ffd04e67268f4307a23d1a031c06905360e9c09c80630b2a16f4290863705ef48c468a4063853606242df8d0b059e018c62d413990c201a414d8139160a470c1674139874e2caa086c2b127b10246582895881174a34415406980d20c5408682c5009206240488107077a04e4045820322d61dfc17b4139858a0124430813886db51a46884139819e148ca4c91ee821b01a418383150312024408687ef25e647bc4fe842d027104360488189020e0ef403483a7062a0a6c1838861080e2a9c8f789fd07ea10b408692f3027328fc4578c7f1e9d043609c8787116a16ec9504107905a499473c409180d20a6c95283a700d20c5414d830710c20d241da85bf0d6e0d7c20381cf03a202442ca948707ea16f4324836b0a4219cc3178c1f08f902461fe869909022a9a034ca77031201a4048808b020e0b1415f8bcd280e2fc4086882d0f0a1dfc1de88bd05ef375c62a410794ee01a404580910312041c1d3840105ee0b043c28b75117a0db41828a49085a2c9c41884ef0c42128c23d436d877a0db452a882d088a401a17bc10d0efe1e148938c55117a375c52a410780d229dc17b8019053606240458091061616fc359810d020e10043c283a511c619cc34e8621001231ac508802d0fd24e142168bdb147e126a17bc29b14ee01a4166808b06160ed42df86b3011e041c31883a5154a0a943108a3110f2009463a8cb880d329dc17d8189053601dc43082f700920b1415f8a15012e2f34034875317e234ac6cf89d1116a1da2416c3cf1a811da689380cf17f2148c645949910711d4ea0382f785ee29dc0c4829b074e1da43a980470582470c04b87851b3e2dd43e68065117a021c4378289105a292652488af20123fbc4278fb294933d3c696903090df4cbc1de8d6b06da2954606844513fe27ec2d690068ea70e9c53b876903120bdc430830b05361d4c9798d1b10dd20e65248a7511fa2a7406b88389a370c2c17d8785224e22f41668c5514aa12e41448dd722ae4aec40882bd049e29d2457c3dd18fe39323a9c55d0032449c4578c5514aa1684a4c8c1f0ea611ec4184a55877a2f6c6a090068ed30e9c53b829b0ed216fc031c047012e018c0328d9f0f0a218435988e30ce61fa48d484e7080e521c1fe47698536062453b886105ee1da4518d1270b4a0c2c1da85bf256e238c3108d1b146229d452a8945159a29223b4cd9f0ed2011c2df86590d66367c1d28769160a00bc9978d87190a27448f38f43147e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x155c2de85951a424da45b883b50b7e227c5a181d90cda464466e41a5825e0c4c17d83b50b7e06942ac826304d234842e183ab080e0e5441583ab080e0e542d2846309da12e446843a5986a032c93582bc834b0b3409783130612093417d85bf0cb20ed42d28407034a165c1fd83ab04ce024c3c38d6526260a241d286990b8a10748978bbf011510763f88d4913c623c21fdd315080e2dc41da85bf07f20e5431782a31eaa20aa0d2d127034a032c5478d1b23de240443c841d08c506962df926b263206948f742a38b3e0daa0f2c4c304dd04be167812f280e0922097c5bf251e0b3c09785591a4216941d48407242209c41158b0512da261c47589570e5e2622097c5bf251e0b3c2ac85bd0b2a34849b482cb16e20a8c2039127074a088c00c81d903a2077c0f280eb0ca62244092812f0b5d0a8e2ac85bd0b2a34849b483b50756101c1ca83fb054631bc102911d04e22754175933b160a0acc0f484a712fd31be20383ab072a15642de85950b7e44bc72f81a510552d7e2ab920318a10e5e1d58397080e19ac324839505752d361d5840707f20e545544b218c6a118a2ebcf0d05110e5e63783ab072e175c3174adf8522194488e49df93be132c5af49d5880e0e941fe933904e116be56f89d515fe2d342d78b209b23464415e49db89ae47c21cfc4b90bd108f626b84bd13b501d61cf823d00e91c3e315870e9b1f0af4074824a9b07241c05d89b28e4b11543924d05875209ba598d39d16612afe1cd847a93c726fc55f89e2816705fc0594cdd857a4c6400b8cdc9687164c1d1889f03b2077c0f283310b224c645a14795869a0b942c844ef89ee13bc3ca8d0491a32ba45ad8acb0b9223449e34d7384b23b4a2b6c6d50cf215b236dc16b0db5359e1d18c14991b00641d18c8d080d356e6ad90269a3b44240c18d1c9ab737dc7a58913201d227e1d1889e80c33fc47ce8ff500c23f323f8cb330fe22bba6aacf4502263ffa6a9c31700c5224e2168892896f40140898f4c8317062c25b4d51a00a2d947a64d4987a2361c642819b23ce39b23c1c01918561e0a5b0c4451981025604a80628577116c6a4842a853f170c15d829e96632cc42658b609597255c9da8aca9a934ecc23147f183fa1fc236dc6db010535168fb93e2853f0a4414f4d419b162922696cf3718fe3e7a61ec14918792fd65fa8cd696c71a4c4b947d1a7c628da392c5ff16c50f467358fef07a23fca073c0e72109146e7f78ffd088a1f4210dc7251d963b6c78c851b04351c96089837d1d8a1c947664b93a422344433c415d8a5a397c0ae41459a960514697472f8d621cba578cf43200a097c6f74893859a1e5481244c391263e6a24ccb931bb1054e24c84c302a5187630e8af09a3f044c85386431c4134768ce91090a5a2132079c6d705ce03ca4afcffd1dda3fe47f78fcd0a8a257a68dce4d022639b268ac23304dd340e3418ffd1fde340c7e64cfd9b8637bc6f4868d1bf906e60ec81d1037133ae115804a99970fec1d5414b8f1628da0a2c14502962e1a641c291223931d67a5902704be37da637cc8b0755311636a84a908aa4fca442c16b248121be7b48c7f21011b4663a886f1ed23ce47b18dd918de1b44442486f988a21bc641456d9f36090c2b6806b07f932e68ec824299571b5468e91d68a7714ec8194c8d81d60ff22efc81112e903be2ef836a81d703ac0774c8b8b223b541b54c83843a044c38990811f564ea4709424f8582093a4ccc1290389265e4cb899898eb393c0898e8c86e31a241b848d191a21fc25fccbf908fd039e0738e9698d706cc0d681e88bbf08bc2ef46038cd6180c81d4b63a88e12945b184c695b72b6c4e6833916693156059858c989f154c98f8f929833313c60c4c51845219ca437c5190aa6152485f46938d2621ba263c5ff23390fb67178e071c2a378c0118e2887730fb41dc41538932054c2634c4f887e1104842443186361de4415432d9b264e3419643b9877242ec21890d49833427c222907e865b0cb4195860323b913862e487f089bb42e475d83d12199130e26384c309ba2762153c0190c9e0cac32882a6855b13841564c0d802651321cbc3ab072e101a605c0bb01f9221628c888497f31a4434c869d12e51e563ca931896574e341664883819605240d888908c7b06d40d7863c8b632cac2d8459f8b3e0ca444181c4896f193425b4b2d9fd62cb47ef4bf184e246325edc8111515240648080bb13552f36268904b16612dd67f58fdf1e7e222c7344511845219c2054c07103d202a401644138826144252fcfdf1cd20f6c7f341a18342273a52cc95114be2a02529ca7105fe294a523ca59129504068ad8a470201296653d82ff14b12dae7fe8ffb0cbe3fda302c60512b92d4e0508b52968b00646654337866e242a048c0b101212cb66f58e690d9a3eba4d9c9b3137d2cae7b5837a962b141416547258e4a45e243cc9a1017623da1e2d1911b260f1234fc8790d3d2c4634885748a270dec2898894961309c41244a4996422cbc2458976932b117c23a8ad492df26545078a2d18322042260c4c110212576164895d059d258660a8a48924f174c3e6441b8836117a186c30d124e25bc19a896095ef014c8ca4abf83f21fc24c1c41908e620ca4b1cd8313f51c8e2c886c58c5a0e8220ec4b91021092631b8249154e47bc4fe8c5b0e46) (ReplayFast.packedGroup 6 0x377c6f68dfd109e37a2392c3d9079e3c9a128ce231c3a0f5c6d9402f84a200bc1e846578b9e25c2017c5e10cae00bc1d3944f23de195c128802f04d2099c126840d885a11948ac840c8d8b40240898f50881b355425b8d2d081a2f72349c0cb036a2242145c5b70b6a3184145465784a2180e18b8aa688b717ac8d7402f805e09441e8c317008d0aee64d894a854707ec4ad402f84a20c5c1288019005e1ad42da85b70bda0a8c15d826f058a006423186730d2620aa15dc3ab0d6a20dc15d42a384a2006401786b50b6a16dc2f6866b057617841268aa705462d8a15dc3ab12ce4cec4b942a3998233643f88b7e805f47bc128830907fe17b42f783ab05762ebc2f080190e4a09bc295933b00e618ac017836b08e6116c22f821b829e053445a84f4805f09441d585e1057617bc2f683ff0e4a09bc26180730a5615ec00c86910b2600bc231845b08ea195a017c2510756178415d85ef0bda0ffc392826f175e0c24315852b049a0064017814d05821b1427a9469122a0f4463e402f885a1a441d58073267615ec5d78f0708be180c18e82cd1b1e0a8c016802f04351f1e08987c71ea1086e3919159043605ac4a74725861215ec5d7824d0ab20b143e182bf08be1bdc46485930e4a265423981910b22330467e8cd90fe31f1c67147258af62ebc554862f0742074c29b89bd122a32ea304c60920051c8e56c8dee8d8b08ac0258883009a14dc0ef8d65118518aea10859526620f1a304c1131e950aee189825184a20aec31588e30c420c2c03183ab0daa4bdc6cf86b30cb2182420383f30d8a35140f146c580c60b1415f918d232a1a0c00b81e3090e2c4c49142518c120aec18a80631b3e4bdc31586b311c61884185837109ce13b420382051996094422f82c51a8a126a315c5bf0c130aec35c80190c1216d45ce460985760c2c03183ff289e2ebc1d591050742004c8ca84a9a7c6126a150d21315120a820b0c6990f160be40b085d081bf035c06f88fa894b22b431788c088c30e5c23042bb808e12942db85b50bda17bc304801900c60c6c1d5834d051618ac17b852d073618d432482bb105512965d785ed0bde0ffc304806306360eac1a686c5094a0b0425487250e46508495883a102ca220c3e8cd8b151d195e50892af01d2195a391c31b00c6130c42987d08953018c3bc84a90fa1129630483ff0bde17b403183ab06361b1403184a508c64fcc2d746c5869a2ebc8ca855900261c8c2e044a5869a15ec5d786c527e60b349f182e50f2a0ac41b58657094a409422f87f08d8b0d348ca855900261b144694609808e018c1d5925b0bda17bc1a483070daa346430482c511a1182603183ab0daa17b42f780190c1216d42db8b6310562d247ab8aa88c13018c065857b0c1213dc4789195002a41146a04609932a118c304845e92470f449978c851b0e151447e819b19fa32fc12c8fa291fb36b412c8e6091eb27bc4f389eb13e249b44fb48f1975e239612288d1a7c627f2461d213049522de27d84ff0a022cea41dd2a910762cd244bc27304da0234447c22f049521e61d4827290b715cc1d5452b92ce09ba25dcc130976266a0bdc52b02f6272c4f084c913b1210698c823b253920ee95489e509ae2d9a304c4f5094a2aa20d4c0bb035112ee26b8a40891f13d45aa860887db123c25d430d989a0fb4186807d11e91fc650c8a0710751fae1cc847c8f0f25e4491428d851a36ca2cdc54917d615fa09cc1c121ce050c09c448f897a13545a5428b869a166a109c213051510d621a848e8f0744443c1452b8a562cc21e2c30507890bd600c82f48c5318a455f46038b26180a298c5310fd51cbe18480628def084c47246f1842222da0c7c10b031d194e5cf86f68b8b0d2c44b45c38c9a33422cdc6b517450a2e145859a868f058c1a34215842a230a178c01905e109f615c827c8b3f11fc415451b81b249ba265cba904e1129e89d827288573474292919c883b0b3402c888e8733075c0ef8c54872f06f40be8183085504be31781d90de1011e00c85bf16e204bc02386b716be0e640318396873316fc9478046818b132c4d54047808e018c20380c50492294418d40c5825e0fe4203841d008e018c57b8019029e051c075824907560a641ca8399005a1f4406280ad13911076203812f029a4d4c023806312690fee05d88fc808f093409785bf0cb2101c1fc80470ab20b0c90c93691a4201e42ca83fb019646f47fc8fef1ffa0f442a2844510810fee1118019029a050c075893107f90fe602a935310d24b2c0a385951919011e203824d025e2dc42df83b507f208141fd841d011a011c13687870582129c8e291bd0a35129e2cb9377248d011e023822b04ce092c02582c901e200248ea860a883b0fec1fc8205080e04bc00c83ab19960e541cc826f26724cec908861b015a284441543fb880e4edc55343f9825e0de60a691ee834b280450c8a2b145e28941bc8a0e825f0694097916f280e0e5e1d58407072a2a9a097c3971a42155c98a82cd034a04bc1da85bf080e107435b830700c60eac5a683f90b3d0e5e16681a5025e0ed42df8407094e0d2435b830707f6018c90883ab09860e5c2d7d3e310b5129e18d806327e64edc3e8441d859a0c6c9f982b10f0e491a0d2c1a50aae16f49b48595083a088c61383a3191a2d5c553441d834a04bc18482cd07f7)) (q (ReplayFast.packedGroup 6 0x93e1088235046e0a12074c2110a4a093c15e823501d200b21cbd127051312dc39190d10226190c7ff424f8a4214942e282bc824b003c7a4405984260b3418b830904de352c6978f8708020a2411a8237072e0e8c1d080590aba47bc56a8125049e20dc305439784220eac8f78ce71a4e0e0c6c7802c8513352c6978f870422130c1d591ef154e446c1c191bb090211f43c0868908a614440bd8d5a850b339c693853f1ea600b211ec9d322ad086e11e89de8427098c144821306120c5c18982bf0ab2236c65392b9009e083c1268405020a042c2df88c9076a086c14283a3076613b41f6839708b90ece07a8b1d019a059c23291bd1bda3fe477683b31fe10a1620283b50b7e042c08284e1163a03340b384771641086e2ac84050b7a16541da85bf11b6013c1078c27043644bc14281d7035e05f41b8843b8852167a142c0c1080a16fc56481030b1a0f2210dc671224e4fe2109c2bf044a0c4c18b83090512013c131820f049a0bec08282850436084c1d18401085a042c08280f51aee201421d83ed154d10ee0668b1d0146059c195878114c62d4448a881d0bbd0fb6060875b0b1a4e9a10dc105042610b407a821b10090a161448105057e0894027826307da084e0528285019a06041098ca70a710fb617d820f0512013c18b8313057e309c12682630ce2220421d885f0fe2040c9f7818315ba0fb40f2443b862e101418986bf192610ec26893ef03c9220633b91c50fe34d5c56487f10182163441547f189722d4440891888ce33c44338421b844e1fc410d948b0da1201632d8ffb1bda3fe477688c300660e8c0b590e91fe1178e202896a89c3030426ec463115216345fa4289880a0a242df84dd05120e8c2d28805041e05147c3826305f610148b58ae90bc60dc49fe88e30902329c0ce8acb16b613844df45e387463e1c202845308fa4b2c18483170791137614484050b7e2014231840505122014335866d09ce22ec1da8b7106d3100422f83ab0bc62202144c8051f0e0a2426e8368911b198c44690308f0f40a4330902a86d306741b4820f028a352c20087870626268c18b82bf122a0caca34830502f6405a3c3cff71dda37b40b5878689bb114c1d1847d0c050da62ad820f028a3e1c6a5826305f645ac8d9867709ce329c25c845308020e8c656847d09ba1a1c1b48ce914c6177c5a843699fea3fec7f88ff906d23ff22cec47d154d0a26402828908c514f69908a8085130c4c07a824d100a10b4131865b041e05146a588d9020e167429e828909ea32b48c891bc91b3083c0a28d4b14c60afc8cd946909e9233e128816b1071230e2a58543205d2306200933e910322041d04805862e47ba338c0f50cb513768d98670887720142784417932231aa1facc75087618221e4c3b516e2233a02ec05d0c9d0946662825086df1374758836e815f0fd405783c9082d214e77c8d731b8520f604d942e8fe33ee48178fd7200a40b477c8451109d1f1e0278b1c8e3f4e9c38f44ad815e0f1a1e4c4ad07911cbe53989a5066a299238fd37d14711b463f88dfa8d17520c5c590bf0a9642f232dcded1f3a01747f78ded29123fe220dc0790835193e5528037178118f69648fea8bc711cc64545cd8aa24cda1edc3db1d423afc1ec8eba87b7173485e83db21ad17361ef83dd217115d65bc8f4f0a863d32062caab018a2a2a295c5bf16e2314220dc64f0a7d10362df83b51a42364211ec23d07750a8e2f1865a83fb07f415140ad83fa02b40f9890a85f3401c8188fd90d1a3bea141d00702263d3a113d0091f663f3c427900684373e647d38fa9109e3e520f2cff7205640a47ea884f1f6d05868168d2b1ff105766fb9029200639d43668fb681e700642dc80f305f102b60fe82a312d102a646083ff0bc210b401780a9029a118c22f84ed09d202b4168834d06121cbc1d581610d121a1c345936f02ba3c1c20d816507360e740f29159029a118c276842d188a4f8c368863d051e12dc39187c70e3e3e7a0f2c309057e2f5c42981e5125e086c68141e59906089c5ac415d8756397c4b3815d26990586056872f075602a40a6845f005e0c241a68a170be247ac2b585cd1f36058415f855d253902b6054814d08be230401780ad0d121a1c34586b90636230c0f283a704ce09a42ba82cd024a4c6494e8cf105064aea0f2c02f118202b435c831b11861a1c054814d08c613a422f83ff00320eac2068f0708360e6c29f852b21c64aec13f82bf03c914ae18d84b905f64c6416682630446249c54785df1565103635c8aa68437041c6b040ad805e02a40a6846309d213b422f819111820ffc00c88d925ce17c41c488330b9a173c18d88c30e424a7420d8d85059a20f41348d611d5e14dc08340a9805e2314017801901520c2c184872f075602b416282c10aba053c0a383ab07fe27f49f1896723b23e6c6558b4514220a0464140ad8196118c4ca8dd7156902a601788f1058a157446082050196178400c92e707120c6c12680a9074e099c2068aa681530c6c1628a1711b2053c0a382c107fe14ac1d5826f073a2d142618a11190602b418280a9151e3a7c23a821a91e3117c23184f5083200bc9738389154d230e112911a918300bc46091b328d523061838313062a496c03183ab118235144fe48c1862a0b144ca8aa68da34f8c6b886d08ce319c458885108fe3) (ReplayFast.packedGroup 6 0x1f9c353899d0b5a1ef439e92d3134a03c44d786bb06c220bca0b891705f6267c52b82dd0c610d4e2c4827a866f1fcc306432784ce018a186c03525c50c26488916f080a00ba150c5591a420a2e202807980f200bc1d4804b051645bc66c8b7f1892159c319428b80f2078434e802f07461204301424f8bda0fba03cc061075200ba034c9090599018601783a300d2082c965889b01420ff406584070bde14dc00c80510eaa22642ab8c3500f2018414582a080c3082c965889b01420ff420388a50196496c0288899251202d417d918d057e2324126831704c6101c2f785e1085a155c96585a50032018446a8353049e0c240b58de91bfa328428543099dfa3bc446e8ee8849f093c6fc4061885a0dd425c80e509da13a40308d6107ca1df437785df015a0cdc56180fe85f33f5c6f4825f1e790a8616688ad057a104c8c88bae80d301a42f685ef00f2006401782a106260c1c18a925b22de0b341ff83a311a20be418642a1805e01a42f685ef00f20a8415f916f06120c5c1318327184e10b48b783a30aae234c5db835f123613b423e857b175e18ba1afcce700c22a9c8de89710dee2322150c02f0746155c03485ed0bde01e400c88ad06be0a2c18d944f0712187c37b82a116f612a2145c2cd0bda17bc9f987950516228a1afc5ed0bde0b341d183ff00320c2418b8d0505f20c9e0e0830d833a26ba17cc8ad0aae234c3488571094a33bc37b862b09de0e0c22987ea80d300bc20388690b2a0e8c33c8b71005e011c18b80690c422dec178d16f09510a36174824480f301e40f6c0cb029a0796944802e80f307940f685ed0bde0b141608019005e0ffc99988470aae4d4c0a6828d062a0c2c3c28b3d05e2165c2ca8079095e05ec54c830d11e90a3601783a3108e0a3492c81cf0b390a3618d823f8ef22a9a0f6c3f9005d079600c831707a200bc1ff9353108e01541d1855719ce2a9c3c0862908fa366437b8398834739346d6825f1ced05860f680bb034503be0b088cd003205840ff805b080a030c08280c103ca0c1c2dc8ac9115213e40c187550cee08fc35f828d057e45bc8a485230a4a45b4077878b08c220aa077c40505d21004077428da7e6234211fc23f211d07960b081ff00b60c6c8f087ef0d0e07940c08af919d223420f2c16100b60c6c3f780c1020a030c00c81ff03ca45bc8a48525051a22a42c68aa6851b478434480c1020a030c00c81ff02064194828818309ba10ea0f2c2cd02520af429688e482c3016c0b081e505a20c1c17c8d4b24c20a3415f82e111a10a3633b82cd22de2a3c200810717ae1d4c27393f905190be60f2830700b6058433b84b905f60be415f82e127c6452a17cd2c10216079402d82cd22de45240278521163a059446041e582c2016c8b5831a82c3016c193830706de1fbc5d2820322de0afc202835f0d0e07946a58ce913fa05845e8885311fa2b6c0cd82f921ee26b20f2d16f195e4524027840f0a4a033458e80a70146059c91b817b09ea118c214811b03c90c9e02d831b05a20dbc8b782bf08020e5c6a58327060a0cae0838a8e864f0cac48a8326872f016c18d810b009e033458e80a501460594173832b146e24545e8436f80b60dbc18387ef0406038c12188d086df0b3402d80f506364fcc158857527c6263c7a08ded27a23e72071c0e3102d0d1e0288d16864f3c44146c95f1fde0104776428584a2097c6b5424f82d63be202dc31700b5053e20c817a81cf1a247ac405b80b20064142805b028605245c3405b864e016416282c106120a14202805b270a30342df8b71011e09bc6a5824b2336348a02dc32700b20b141848285080a16fc04780e700b60f2422a826f1f0e130c23e405b880a16fc1b882c501ce023c5b8842d0612093407a826f0986092c547805b080218ac0a7915906de26d48928d1f02260a320a7c847115d039e20285bf011e2dc41da81470032053c070842d06260b14160824d01ea1c249128d4b23362a3c56791bd22b2093c4378f6501ce0004409853a837f07fc0df81430292105a193c059050a47bc2008f87058a09bc193867719a6116422a847f17510c9e162911b04de2a3c2008f8700320c4c20286bf064e1fa422a91d907562ea450884c31ea62fe2193c3a308ae1672142c059058a0a14137810b020a0c2420285830ca616fc5b888490bed0a1602c81050216002416282c106120064026826f0b06194c36b802d193a186c9c2911b050a0eac261922526be2b7a142c457074618a43128adf0495093e7f781130931084e5b2900682a747bc0ba883081d30ed415e40e588a60e1202cc21304de093c074808f059a0c2402c8405076a2dc4072824b0026007400f92b723aa0af469e8d4b06610396137840516e2100431583b5059a00640728235244a00946c782bd005a107419380c302162b2434f834710fe118c2f5815316560fd2012c025056e47b2127c213059a0c2402c84050aae21a42c984051a422dc41da826f1616092c009801f057a103469e8d4a81d3281402c40c594962a4c55580c524da29a202cc213049a03d402c83a3224e12dc39186c500f602140b5915502263b1a02cc213049a03d42ba839700b2042c0828213059a04a418b830904de01440748385049e0a1403792c1115213e430a42858422092c64e802d0a5a029405182bd108646440bd84f51ab5))) (q (q (ReplayFast.packedGroup 6 0xa6c660821702260934031832285370a6c1a6834900c64bdc18d824885370ea414d804b04560b14137429b875249c40254299880a1a8434785f10d2e1a3c0ed804d1eea032c3a88673096a05342bd91af054d0a3628a850f04c215fa0dfc8cd1a963e1c0df423980a23dd210dc21b1482132450f421b897a13120e6c059012a063e6a581858386086c00c8059080a022429585bd1a421adc2ca925324364eec0bec0e1237a3fda0a5c05b04e5016600c81c3012a10140e6814b0ab20b148c6852b0d1e01620a5c405076a2dc420087b7021604140e6916b0386086c1b88019012a05f418d834d04724f8c92f814b030a0b8c1598601031e030c64e871f073a0e8c66b418f82161004216809501ea4b0458e818f070634cc20c915907420a220a5c31b0582052a11cc31b069a43845a38a1a84371e143d441cd8c6e45ac00c81c30b4a02542028401020a042c5b883b50f6e086c2ac918d044607ac690852b045209c469e868f039a0b2c2c1814d243617dc768823916a203847fb423995d210145ad8acb0b92418c0ad85e8839b04a4551823905d618020e1c1c30c6e19b476184ed09ce12e41468095080a09f42ac88bb1a4207348de84011bda43944ba928315cd0a360e186370cda3b0c2768095080a3f7414685591a4207348de428d8386086e04a827c83870a64115804b0cd619b411784ed0972169404a840505f6016c14694171b3e288c88283f70daa09140f492c1038619e4574821b05350ba60b585da85370a6c53d428d8456012c6a182e90b760a3418d92c103850a6620283b509da196404a829906d209c20e6c34b232207340eb87c71a9514468608aa686d3025402d834d06962c0c98a8caf057a09bc16282f199c632ec64a8cb319b2300c2a2831f22290a6614c866d012a0da4a0b82f107550da604a829905ba45ac18d808f069a18d417283ab08b245bc166429986d20a6404a827086d30a6416e41e197f207844b9429987461964276866d0a220a64335856b080a025404485bd1a4210041da866d09ce19ac25c8b0b06d20b1416093e3238a23d2288d221012a016c18b824d085a03d41d18cc10226144416282bf19c63304025834b0aa214dc6188bab02d6017229bc743237a301a288cb7718e21d0c63d4369812a10141b441e98b2a21a2087c1e90662043c1b544f9842204a4175888700590a363488689045e0a32279c4ef0ce61702277c5930c891386228869a8887110c0cf813a89bb154c01a825b043912be2a4825f0cea1d1a254c54904be017c18644a582de021224cc54d0b610d0e1a1928888ff19944e7447789463442013c16b004d1186134805a8667190419c903e842b26e437b8215066510ee986831f0e521d2c19e441d880e100c1e341418282454a0a2c0190289056e25e929f02b508e601682390579105e79987251e3a0f4c78c440f9e060f3c77f440d8f5e0dfa1fdd2690cd10ef67f58e69077a3f7a1fcc26d00c50fd60908ac88777006449d9068865300ec01a8dac85df09340318294850f0fec542408981120a1a0cec19d01e10ade4ae82c9056e0ca4305429f890211f43448691096a18ea0d4c637008d02262ac809504fa06a404485be853703c454985fd1561086e408829b101e178a0bec05b19d609ba044c0950112155c2ac8523075605f410d829f0daa4cec1748d42853f156404a8557075605f49f1829f25ee274424d429f8ab202542ab83ab02fa234210dc3ab02fa45ac17d837111c60c6c10d93e3164e28844b78609146e4a4c4cb421ba2d60dc447183ab02fa0c6c1a68401011e476426193f31092508c27987d082fb016c99d826e81c3086c1dd40898112038414f82870352156429485bf0212030c060827d02fa160c1b888e305621a3c34b86728563042402d8bf3159105f62ac8287021209f40d485bf01c20a7c2ab852508c6329402c8103030605f41b8842911c610c2070c2870352155c2ac85290a4216fc2768089036e06bc08480c301823294564827d0b1a016c8708cc881130a1c0448d2f0a52050c0a480e1012a331a153c69d03c24bdc2cf410f85de2662044c28703fe14a40ec8089021d0a7e0d492968113022403142878aae00bc31b804703530a2c31b828706f20a1c2ac828b0b6e155c14f81a9054e13dc59342a78c6e2a7a0d4c40504fa04cc31b85290a4a14840a3806304da019c50882c91b1e0ac407891b50c6e03c44818a8f157606a4559429f851617bc1ad42878ab20a2c167427d84e609220c2c2cb059a01e48c6810900b502a620280a8804b15640129381050d009601280491612156415f82a1054d00962ac829f0b2e00942e985bc804b156414f8597232a1f340c2802523361f0a0f5c5590032463402783f907ea30242cb80a50c9609f40f580c884fb08d411b827d0a7d0fe6027855907f230442df840501910fe62e9937087eb013c2ac8849186a4e0464143d1836e28fa1e4c0d7115503c6078891686bf16d42db870e81e326bc41f835f135a26ac1e489b10d5207dc4c680f113420e5c3ab87c1104e268a078c35f135a26ac1e489b107a203c44d143d1a91e26ba1afc35f135e0f444d486b9080a11e41f6c0790be10f4624489aa879326ac24489af02ea26a21d9c5fb022e235a1cbc30306ad0dbe2e3883486bf367c4d742dd80c60922078c8ed09aa1aa40fd85090f7e) (ReplayFast.packedGroup 6 0xdb42d885c5184e330409545c5984e3bf42d2867727de19844278b231dc60f6476d45b1858a0afc774459f888a3bf22cec2bf06da10b42b882c51dfa147628e8ee886db16841b689548b2f09a40314571858a3bb22b5cdd11c1638ec3468e2285cf0b9c57c437386160dca28ec84f1dad0d0e20281c30b7d096e2b58eef0a46150422283430ab23bec12d87fb0eca325c61283771922370c34183d91de63bdc99383a71dea003c778425b8686156477d856b1dde111412d43438ad63bbc2228ec716d21d7c3ea851d1da60d0c3698dc28ad7156c76383a3075214ee77889131b850d0e1a18ec700860dd48938b690ece1c749a583271dd50d0e1ba8265012a449c1d38ef10686096ca038efa868715942a287f30ff61fd488f87650faa30942bc8343222d096e30786611dd904de01881370dea1b6412d808483b7047429c805f0a9e15ac29d8f2f03b60b04835456b8a72017c2a7856b1dfa076c16090748ad739dc2fc843310f514ee229870a8a730e8c808452b99e6114c1c28015002e20b21c9c54f0f221c747c9430d872614544a1411da0320f3c1eb81231d4204742a7830d1c920ea41d18ec11b7a3aa401a805f03b63a1c1608e7f0bf63a543308c4e861b085c1d483a31b7a3aa40b5805f03460c321a1c5e10685048e80c83cf200a40bc1d48123089204743f687190f9e183c3308e1708921fb438d86f902d6205436e803f00fe03d422487ed0e361be406581911c2e05ac09d41958a9e30843f64123832a3be402881228823014422b83850a4243842954195a0320f4c813411d823a40641e983cf21723e2c1d48e35184e10b42d28823032a3cc4019816b21b219dc2a58661082214a415f90528a53045c2fd9274882338d4798816b0c6e262a0cac3d3079e42e41d48e350746431c02f8c27085a115c86c90d30a9619842fc8467032a447c3c4838d075e104208ed019079e047480243f589da13ac9c6438b8322032a13ac1170bf61c9a098c11904ea306a08ec11d075237e208ed019079e0f5c1fa8051023a048e22c8007036e048c0a8411da0320f3c1eb83f500a204c46188ecf041e2edc1d18f2f1e4a119c08e8f09057e0e2c23d887308fa1a2434886990146029405081cf021d0e2e31b8f0f02de260208ec3a31e4a2edc7978467184e10b477e854b203204741c587f325f1124e312847b0ef221cc23e8b570d121a4405180a5039e131457141318a76156c09883a31ef504c61e783d707ea14ec2ad8f91089201dc29485250a8201441c385391f0a114c24985fb1eb604c4213938d0ad6359c42186211465124e03b8ddb09263e422b5cddb0ad631c42d28131084e4e346b3884301de2262249c4490ae2109c2329453092515c62248f5b0c22045c13a456b8c6e25fa29ccf91089214e229dc3cf07ae0fd41d1805101ca00cc29d90c5219205ac2a585da8a7701440728385085a408429cc119006605ac2338d0f02790fd672d90f9184e0ea45db9203074610b46de8eb71c923aa4760811908ce0e2c37991028247048c1fa8c2a8a6f10148c744cf880a2272214c4cf085114ce2a68844872f07d41cb452b800e220a0fec627276102b60fe80ac8a27359414cc4050531143e00c822b00961ad465e44f38a86144a209c019082513260ff875a898b006456f44b58a8a1832205c691081510a6311867c88170c5c6bf440381e2469447943f7849a018a1c1c55715c904ae216902501ef4c9c251853301ee10a4600812a86870f9c203429981123482145d28900b216fa12dc24d22dd0786130816f21d1076e0b7825b061901160228f7483ab08ac025911100d601bc454417d82fa19ac0e981db011a101401786b503aa09b4164822b045e012c67785051d0a174c9c941d583a60a2c22f8405005e05f433586b50b6a00642db81d505861b3c0f08aa6851705f427381d303b616d420285b7005e115416782cb04ca4a7432b8e5e83b70ffc202802f00320eac58484cb0bda15cc99d83ee82fb074c231814d0d6a417494781d30d6a16d420280190b6e00bc0ea86730c9205f20e9c1d30b6e16d435a801903b64ccc65a828b277619cca4886490c9605f20edc40500f216dc2da86b5003217b41d482710456012c0ed845d0cd62c5459441db8456012c2ff853f045e192c42082ca833b07040ce41d386860a6420280cb09da076c0e981bc868710140658343029a10145df80ca8687101402883831122032c276834320c90e0e20280cb041644bc2da85b709da30d435a81cf03620e0c29691bb0cb90e0e00c84f286d30bac4ff434b809a0322179d1d705e5064e1ac819306b50b4e16980ca86474ce45c842d3836e0b4c33b814d184e0c8a14fc02d00e216345f4829e86472c9c1758aa085a707ac2ac8143036206ac0db82c3058a0064003863706464ff41b8834b05a60bcc23680470142100c35a8b6308150d2e0db832306e201347ba81ab24364ff41628637231a050c0d88019000e1b5c01680a1008e053435a8bbb13824ce423d8c3c86470b1431b81ab009a3dd42ac8343029a06dc00c857b175e21348d783b9153d0bae5b5888d0f0d0b4e1628bf0854f14841128246853706dc33b415ba0c6056c2ef400799c6001c14d8b60800f0a6c4be8cc10532012c1538c492616338c2a88cb3197632542fd884f19be16fc1628659196e184c1698006854f)) (q (ReplayFast.packedGroup 6 0x1d7419c8d008053165c1628dcb057e11a4002800d022e00a47128e3300820df43ae87610e661e243ef82af18ce0c7c24b8de718c6344471640298b2e0b146e582bf08d20034002884f0c2644543fd831d0eca138470f8de1193e36cc4748416804f02a4203400d857e3f6c2cb8013000a068401490571c161514019815720721144404875d0ece1d8c87e86fb0dbe1f3c3cd816b004e440c6ae91e7102a01fc24a80990666003428b80f5125e09ec7df40298482068415f8fdb0b2e001408f80570ab6309c07283a3085a045470284691c02046460d84670051045608f8c27085a156c02b83a30342039415f8fdb048219840028033051604c467d8cf7207a05ac02f860f0fe61fec88f86f90dba4c241c78115027601fc23781990336146a098c2bf1fb604c4002428b8262413208fc2bf1f9e0afc7ed8005023e09020d0c1a104830afc7e641a1857e165c6f482bf1fb600147ea8663089e05ac30791df0885055e02b855b01ca151401982e9209d047e33091e68223315c67c40f78b0e026c8b0926928ed02fe7058e191bca17ec1d986130ed6443a04fc31f013e0d4a04cd03703363a0204bcccd076600cc6f74091822e00e40cd930d0e5604fa011c095012d004e03c8013000a0b14011918d280e23346d68ded033603c2011c07900460a6420280130ab2001415f826908c216f40258bb319822eac5c68b7d170a16142b383650aa21282011c405075203dc8b740138026026401740138026064404c82bf058a008c8c6843708c1008e0098077058a2332009c09900ee15642d282bf058a083c05f8023061200bc07a8405012216f42df8b71232a10042ca801322d62c2c1238ae902224184531872f16a2362c2e3839e82233c445e8865a819b173461240bfa31a0a8415f82c50196118406584050b7e1964178402380ee008a04cd16f00ee0442011c07916061182002c2bf058a3bf4002831700c602642ac918d061203347898e491e12373c772803102ae3ca4011858f1e5e15a4370875d017e3cc464b8f1f00ae0392066c005062e02648c68063058a3bf415f811f1b8a36a42fd81a1019a37220d0c005062e45ba08fc005062e02648c682c51dfa0afc08f8e410bf645bc77e86e51c85047e0ab811f0136001418b8099231a0b1477e916f0a8a01e407a8eef1b0e33b20abc0990ab2165458b8078823f0b1415f8005062e026408f8efd1e322f84781411f80ae4652040c05f010100160028098812347141d8841a800b02441628005005e300c230400581220014088c079080a03de230828b16050246048916f005d02462ac8005058a1014267919516e2004c123885313f90016134916f04d202441628efd057e03dc7858f151e421a2c2fd93eb25f245dc3f98005007a1ccc1578e4b221e0c7477388e9229103de0248156819b1114088409981220b1477d4091858a3bf42b8866106da024404c84450163152c30991e51019026616280cd1c7d02461b68337019a0b1477e85710cc20afc0488e431c8203dc71e83a307520c146138e451b520f9c216805f023e3922048c2c501220ea478f82c50b4a15c477e8661019a02441d48241057e3bfc1b68337096a1fcc87e8789261a3b6c2d080b1183e344478d90251c0502461628dc3013202440d04241838219dc48c892d08c6275a0d0c3370ae20b1477e82bf03423444a348ace8343198419e8edb07be10ec4278f1d032210b48e784a309e10246106836d019a0b1477e85710cc2152c2d280570ab603dc1d18c27085a184c3f987f50f9e1e243ea80911dba3b941b3873b0aca15e428f8ee10b5203940e0867703423b8a048c2c51dfa152c1b685710cc2309c21686130fe61e242ad8057066e0afc10780b11a222564048849718ce3bd420f8421048246da04cc36d066e0b1477e8571057e026477f86610a960e8c6138f01085a0d9c02f8f09023e15941f39199060a3b621b6c2c51dfa0afc2fd8ee8866f03341628efd0ae219842a585a5057e0cdc41c836d0a2e17ec2d98e411e063bfc3f1803d0eca47a21b6c2c50b4a033419b88391dfa15c4330854b06da184c3fd87f70eca1f7c2d985871c8e203478c436d858a0cdc77782c50b3d0cf677f85c51db50cde06682c51dfa15c433085b10bf60cdc2c38efd0a96309c21686130fee1f7c2d983d71c7d0cde1628ef281ef2af442740cd858a3bf42b882bf0a3a03dc02782c51dfa15c4330854b057e0db408e840f041a17ec19b80a5125e4c2c20b80cd080a1184291819112aa0c749b0833d13fe222455c87490b5215da19bc5fb0cc2152c2ce8edb1f8215a419b459d879e3bca1b6c36d01ee0b1477e85710cc2152c15f85df0b3a176ca3a85c50fc63bfc3b28c2f0b2e37122edced91dbe176c76d45df809e0afc20b93571522148c8cd89548bb717ec330854b18c64c743f045c58cc2152c2c494750fba15a687e87330ad116767848f291dca0c7c43345698bf631721b6c0f7058a3bf42b882bf06da14762ad8c27085a147420bc92f261611848a4436d8b4a19dc77e8661082e2a42095c04f243903de1628efd0b6217ec10682bf06da167461383ad0ae219842a582fb0b8a12e4095884f0c263b6c5fe87f306ca1ccc3c480f71dc23424a198c672606125c9199147226a1e941f985850e7a3b74388856922c904ae1628efd088a0b142b8859d057e) (ReplayFast.packedGroup 6 0x13ec1ff8a9286cb13f427d8aaa82f3140427f817886a70f3c1db4301860225da1a6c06305f609221a4c42508450cf6000855c86730c54a18433788122baa199d0dd07550c96316882a83cf079c19289f3080a2a743578945072e1d5c3e081f51536054c550882715090cbe12d8cc6864b025402d863723dd04a60ff8c891032025c094802c84eb04f4324825683cf0c94a4781e7080209d4579840515fa171c580896515f607dc2c08aec864b2bfc3f78ac683ab18842ee9169072a19e40af81d528810c7618b92e085cf09bc2618272800f001c1734309800e124a178c0071545043e003810e853f001c14f42ef800e13e20a5c007029506fe00381be85d3001c1e842b1800e0ac2166c00708390b2e00383ba849f001c1274061800e018202dc00700b503be00380ee857f001c34940f3800e03ca157c007098d0aae0038c3c8543001c635428b800e22a2143c007162909ee003898284ef001c3234129800e04a213ac00713a1096e00384c884b3001c2cc4257800e20ca12ac00707dd094e00389728483001c58e4231800e2b22107c0070dad083600388d2840f001c3784071800e01c20edc0070b21075600384aa838b001c31a41bb800e186a0d0c0070389067e00386008333001c2ff4157800e141209fc00708d900260038008827b001c1b5413ba55e10642594137800e06ac64481b100e104c61548133012d04b60788a6f0a7904ae7fd8e6b07ba3fba08fc1151521045e04485c0822b136420a41118c424aba066c0cd023a40b4088802f05dd0446066811d205a0ea414a80f7800e0ea403040cd9e9a033480280f7205a0ea4088811518ea0f7c11c8e76822b14ac8108195205d04467a680cd200a0ea46fc803501ee40b41d190111df21a1408890270a5614bc81081db08663f5c1c9873a82230334802805501ee40b41ef8f751ced03de00380cd200a0ea407b40cd849a018c00380cd205a03de0308294819b146405c824d07ba0f6473b902703aa029c29782071df2128c8108063110a37e205fc0bf1df102e61268063017102fe12d8efc81734f8c05f80b904c209547d240bfa7c637746fc8257017300049aa409fa6721de48eb4097859a00041654091850e03c203fc1231f1d012e2e98da6802721dc4bd4007802632dc0008ce319b231240038c030aa600fc0258253043e1c6461087cf199e1b2c98d8cb2800f31240038cd9178a00ec9f3804a8027336403f8cb30026300c98d8ccf0096095c2b38ce30bf210f40dd401385f6012c115834d06920b0c136801280ff012c1188ce2807315341fd8c3a80274c1c501400d80661b6a002c2611711000600280010122003419280390122004c330800d0bf600140669005000a003404880130a96309c2168001006600e4330807e802702440028001001a0c94009902c8123025c05f9009000a003408b800102d600cc613842d027a156c01c83a30122105c81790150dea1b643798733223e43f41c785ab1f7a0c7c2c4809f017102461d18005001a045c000816b0066309c216813d0de6447c01c820d00260b1473d8091205e40541b3805f071e1b041f3809b060a407205cc277099a0aaa048c11702d600cc613842d027a1bcc88f820d0336024409b8fc31f920d9c02f946f0d823f1405c8bb70cee3f1c0e0847e817f004c8184097800a0004006811700260b141ba809727d605ac34591b0812f15340008005001a045c0b58447236100e67fe8005001a000401c872d012e420204cc2590d4500e60028001001a004c01c83252141025e000800d064a001201ccc27085a152c0068005000200cc01c865f00ff05ac29440398746309c2168325213600e408b90892206355c39d4039976e425a000c00d0b2e004c00280011c7638642fd80391bca0c7c67c87330fe6357471c40398026165c0008e19000a0afc162807f0ad600e471c407f8322066c45c8dbe807300e400680130b2e000471d85fb1c3200142ad8bb7082e38c46df8c8723be357201cc0130b2e000470c8e3b001a001415f82c51c6e113c0cf86630ad6156c04b84171b7e01fc01c40978026165c71d8005057e02fc03fc5451c7100062cb80011bd900a61eb90fe800300342cb8013000a0b1401480990bf6152c33080cd00fe00046d9819b007210ec2278de11c4211dc12880f71c390006330854b0bf6309c5db842d0cee36c40e0884f0c2600e41d989cf0fe636ac6dd800107a6447c6db83a3060a36f45e48db480ff001404c800d0bf6198406680290b2e01fc0c8819f1172025c6138bb7085a213c6f140cd8082114406640979172378413a812b1c3901fe04c8661005200342cb80050d1a01fc6608097022a378418f8110822b013c2cb820f082e029449788b90a464d5c0da832f0a05025e330854b001a165c0028e21089e025a03fc59700260afc2ad8c27082e10b436840298b2e0afc234800d000a00a42ad8c27085a01fc04c854b109e184c3f987890072045420b8dde822b00340148c27085a165c6dc873b074636d201cc03903360eca04cc5971bf901fe0148c27085a165c15f8469000a003408b86611c66026415787390f1e01fa04cc661184e10b42ad8005001a045c2cb831f0672379c20b8dc1007204fc379878900ff1cec1d18e268053165c15f8469000a003408b8013058a1a2c6e580290cc23894020837d025a)))) (q (q (q (ReplayFast.packedGroup 6 0x26c00483a9184e0e8c1dd8099175a50ec5ca409981f205ac6b48c5f0132515c3a3400981360024229829f027e026c1d18ce528961e643fa879f0e3a1d1c3cd87d7287601646b18d6d18be1f24000828d1a2504fe04d800908a60a7ca1d813f00b2339427e84fb172a358c6b681090cbe0db46ac87830c1e064410587fa853f001404d8c33074635a407c83a9175903e627f84fb02d603e40bc4009801201dc04d8ce507460e32004c09b00120ea45d0400981363394a2187890fe60ea4004409989fe13ec248400999ca17e40028bad1aba2dca002c005085a0262002c00502160414004809b00a200641c2938705d2100429180c1035622dc1e3829e8133001404d8ce50a0213eca258797223e1e24a21809908ae0e7a002c09b07520014672813f061b1024219838c827f0e8c04d400581360ea4002911f074604fca2d8bac827f026c002911f01320e8c169805919ca05e46b68d6909fe13ec9948c5f22c61c6c3ce848d08822c3c6b1409981360ea427f8ba11b124c241d18d5e800b026c16983a90e2600145d094591b1100163e9871301360ea4028805919ca115c1c283a30a8204fc00291631b4235b412f8b88800b026c0288457070a15041d182d3026633942068c5f000a02645c48c53187e0934208413f975a2e54a1d8441161e2e9a04dcce5013604fca2e83b1027f04fc1f3809b00b23394186803707a20d9c1a983bf06fe36041e6837686ff01347ba435381360c3409f803707a20f9c1b3804d00b2366c1a98f751af10dde672855106fe1d8c3d8805909fa13ec1df84e30cc634d21b3c09b061a04fc01b8ce5076601646728c2d077e30da186c3e701360d9402c8ce509fa13ec5e98d4f1a8e197c18687ad06cd0c361b28bd319ca01646a7809b1a8e197c1f384fd09f60c341b3c38b09c90c3667280591a9e0d945e9813f07ce1ed43d9871d0ff60c34169840e861b339488f80591a9e026c6a3836d1a7e04fc28084fb182e0c3469d83f308c62cda186c50109fe017c186413f87ce026c1b2805919ca04fc5e98d4f1a8e2e3c1b3836d008a34fa1b6c3d328690d9e09f809b07f504fe672844507de0f9c00c809b00b20d9c6cd8ba706da30b41698c6d00860d4c6bc80a70a4e06ac0d88143027d0db604d8ce500820e9c6b1836d1b2d0d9e1db83e707de01646728377186e0b4c63b804306cd0dde672855107b20dda206cc3305a631ca1f7cce50aa2026c1b2805917de2f9c1ec844b06ef50fc3d8876306ed0f9e1f783e706ca02545b743ef87de103402c8d4f19ca026c6a3865f0c1e1fec3fe879d0e3a105c20a8d0c882f13fc27d816f0921105602c8d4f19ca0004207d16318b1103604d83ef07f7517467243bf8aa20efa1f7cce5088a00dc1b38ce487cf04245c043d199ca15441b2805917de2f9c1dfc3d9081a50fa1cfc401166d026e66183bf073e33941e8809b009a06dc587921d173635d401b92088137026c01b804116e5026e04d8ce487a333942228059170200dc1d98353241236321dfc39f02121d441db8ce5088a0e9c1ddcc1d287630ca1dbc3b719c90e7e1b28ce517a60e7c5dc83b7808211441b343b388a213fc27d9449192d0d4e1a9877510050e7e1b2839f17c60d945e78ce50872510c3c487f306ca01645f7854b16d90e7e1b2845507660e7c5ef43b386ca2f3c22a84fd09f6128c23b870b17860cb45e5831f15c10e7e1b2805917de13ec1e783b1163d0e3628084ff071a1dbc1cf83b71ad10e7e27f84fb26521234a1e8d5e871b13fc27d886c86cb0e7c02c8ce506ca353c1d183a91ada36845d893290a8a447c3e98b89049a097c8b78c7686cb0e7c672850109fe0ecc1dd8cc3075235a45d6805f071a1dbc3b6878d0f361ddc67a8d7d077e0d942168433088251946c48cf31b2d0d96a218d890a560d941ef8d96877f13fc27d8c3328ce50e21ddc3a31a990ece1cf83b30746330a1d9cce5073e140427f84fb076634ec1dd848d0f2e44843c48cf5288635646af852b06ca0f7c6b143bb99ca13ec21984411abe358c2958d5907ae2a2a1d9c54b0a0213fc27d93290aca1dcc3b7876d223e1c743cd87770fa6123467a857f085a11242198441049a0ecc1d48095182e351c13bc27723510ece12683ab22de47fc6328c6d0a5631a21b2c4ff09f60d945928419163d0ec62228ce4873f339401e809a80b301641cf409b888a0d9a02cc55700b2339428084fb0746026c1d8859503d217bc1ff8019167a2d0204dc3a30aae140427e84ff09f60ecc5ec8d6901360eec24687970f3244843fa9451077e328c28b8d290cb243aa1ddc42d08924d4c60e43b38752140427f83b326520ede1c6805f17590ece3b7876d223e1e6c3bb87d328a2336c2b285450aae13fc27d848d0af210b422485e126a634845ff43b189fe13ec6be8d5926521dbc3cd848d085a11249a98c22873f13ec1cf802f0c6e2aca1cfc50109f6101420085bf116e05d45a043978bde19b42df43938bda4da21b3c4ff09f60d9a1c7c551184a45dc3af851522250db6612910726510d9e53a8c2484171ecc272405980b21edc200820a80b3082c1b385bf06d6330c1058ce506ce16fc28084fd09f6100402c8b3f166e44bc228938718090dae02c928884170d9c2df80cb06ca44bc275820b1eea011466a8cc3009a013c5c08cdb27d21b4c62543678a02) (ReplayFast.packedGroup 6 0x19dc1b441c18ba6101435c83ed0c6d06f619d8666837751cc61d41b389ea285c67041ad83d2074c1c141a1861e51ba0c0cd67154d05ee126853123d6091405c4157849a018c18a824880e715cc0398206828707e40f9893e82730d3409c801705f6036c283814305ea055c138822b080a240c4a78abb14fe293453681f30d560d543a79143241e0ffc54a4157880a240c17a8077129e2aec53f8a4d14da07cc355829d06a9052676883a10ade0bca0a1c1390286285c9b74143830204e41a682fb26de209492185930476077209cc2fb01b6141c9e44137894e2a9a094c9cd139604a409b891d0912271c24589c50292212c31082fb11c604e44088142829318841c088e30b7e0cf20a1c9bb02771aeca0b4139897205ec09d84190c52193209bc637139904a6094949102520c544e6412982520ffc4e141298252273435c89cb123a12244e386211b3e102c09e4129880a23bc06c89cb13761ac44c985cb123903a614c9224807f00fc43a87410e3214543e78d5c81cf135451d4071880a03a2013c3a3080a01c41ff809b004e47ba038c07107fe0e8c1d3840500322c2442d91d923ae039c00a80a1014a029c909809f267211d476882bf04fa118c9c682a7121d039e1d3840501924b34124407187fe0e9c202801900e22c2407381372469039e8eb840505a60284052921304e61f92038c3a3013604a4202802f05a6157405481b1035601c40db8019026e0b0405280a7033e04e40a1882b0aba0e6c2f8868701ce2d620a1c475085504e600c85d108ea1b3a094c0a9270d026e04d84d281e705f42bd40ed88b219ba075c16b22e503a600b80ca8167175c083408b85ca0bb413540759bd63f9477584351fc101be00c861680db0a3c16b865080d70c7c5334069961a25b42448b06800b0014151404b800a49ba012c0050f95007e00f8b831e85007e021803f1ddd005e00b84ed02a5005e034804b059e19dc0258017004a01ac00f93fd0382013c04b808b0d6a30d40d0406ba4d64ae40e040178cee012c00b801f003241941af806c809719dc0358069003e0dc4025406d86e20c74023406b804a01a400b801f00321ad482e806b0be216dc923806d00a60b4c1ff83710ce6050c873906904ea08a4059813919e201d2036c6b50be209b41398bbb00ce1814447406b8bda247a025d2e1008d00960258017003219dc9fe806b044a07ac01290e7046e447411486730d6a3482035c069002e012c9fe8371252a19dc00f82cf0592050c8ea87a90ce61ad4023404b803e012c2768069002e01b403588c7054a08dc037891b01d21ad4462828719dd03a620381a919a6232c430406f802e007c03682250032012c03588c7054a08dc1148233046a447427581b305860a8464482ab0502094c29f86b501ce101c23a8b9280db007c02584ed09d601a400b8019059e5214036873f036606b434486b5253603b42039373037501b616782c90e7e05241508157054a44740378233056d01ae0278c3503d624bc14891b3223901a60368069038213b403591ee80db01b4034809700d6007c07484ed07ea011c669840726e620aa074c06b003e011c33b406d918a005c0be801f03c901a60348cad00d24d948f7406980d2007c017406b862e005a034c14d26a5005e16e8017029a054a00bc017118a007c03c4017803e01e404b801703820fd4276891b003e334c20384831061005e00f806b00d2005c028804d009e025c16791d5005e22f48fe831a80d301b403484ed05ba000417d806b003e47f425c80971aca0e944c28893127901a6036809705ba0004035801f0cee01a4045c513076a0e92034c6b5186a01a2036c2dd003e04a2035c01f003203a40ec81d103be07b4036806b057e06f2035c0a1036e32241b8806b0e6d01b60f680e9014207440ec801f003201b40db814305821cfc1b880eb01e501b6185800103da03a405081d103b2006404b8921037a0b9415984eb09da00b4036808a83db03a40ef81d103b247f4026804f012e4fcc0de82cf07ea0dcc276843081d30b7400f80e9025307b414d40e9803e025c171828b00f219da00fc40503fe082c06180c1020a007c00c80e9103e04a433b809706e20b3c1da82f10cfa4632094c20b0212016c10591fd003e03a400c81ff20a204a400090650182030c1b88a1b01722822094c0010d660c2c03440e9841600640ff801f20a2327404781050182030c08480f523fa06ac0a681370462083c16580e900020ac433b86b32512456405c82af07720a22074c20b003206ac0ff801f20a2327410781091611007e10580c101860064082828b0b7213b40db81af080a04a404b828d003e475414c8a7701d10a3610581b709da03040618019020a0a2c2dc858d035e04a404b801f23aa22f4415420b812a06fa0bcc26f027f000413840f98aca3e8204dc405013301e431b4045812a011202cc901151500262a3837c800b33941b2809b000a00245dc8059184e0ea45de8bed16de1d1c38d879d0892512a02cc365000a026c21683a317b250ec5f64009800a0d940048be3013633941d183a90619002604d845706ca001402c8bbd00120ea45b74059984e026a004c365000a2fb412f8365000a026c5f68ce500b22fbc2a583a317b22e2488c8178800b026c6728005001210b41d48c2707465154a33844917ee244c60e4009800a)) (q (ReplayFast.packedGroup 6 0x2adc9a78a9d0c4200ac31c82fb11c62ae455880d301a229f2069c865151900ae31088e315722ac401586870d76303c53e8aad097e141c408402b81e2034c55c80d514fa00ac52d82ff022a2ac2015c0d3157203c406a8a7d18821d5c3a68165156e00ac08880d680572adc0698ab901e2035453e8c410e9e1d143ab8705153a412401540d78ef20cdc55640d582762ada069c0f1156e034c19c8a7c81a71acc558848b153a08d431c8aad05f61302068c31902ae27ea015c0f11572137c53e81ef14d600ac0988c42814b13445a780f680975204547402f953a2a842d68a848023004400b8185005e13544fc402f802212e4073814d114e106422e4011897612e44cb86490f5227f2001c01101e227e425c800313da4a0c4088335120a27ac08682fc800700444fc800309ce4d1a001c0f113f227fc95587bf0dd61eec38087bd0e7a1aa401788f3002221644f784032496069c60581c70392035406b80d3000627ac9bf820128d227a4154892902d204d416d82d90c320822017c01101e227e40f8840513f600bc4ff87ef13ce17244ee402f89ce4d22008c0f113f207c425c89f709ea0044479840513f627bc43187c50eb200bc89f835c805f27b4408922b05f6316c17e89eb0c464e3a008c4f101ea03c44fb817713f207c425c89ef0806032c008867b0cfe1ac435689ed13fa27ec01787ff0f4e1eac375870701fa05840b58928805f05dc1d683af13e220bc4f4856d005e012c0aa8928805f034406b86c713cd00464fc89ef085a03d44fb817703e2215442c84b9221614243de87b90f761efc3c987a10ef61bac07f80fd24ee03440e480d501ae034c00189f113ce177401783ad0cf202941f28109023200443b38809242e0ffc4fd4109870e0422052c387075a12e40528109893e1a04238839513e902962d2813313de215442c811907fe01dc44f88cf068900be0f885090f761dec3dc87a102ee442c216849d07c20f8c08c854d089900b601781b10356083c00c8c89005a00bc0d881ab041e099c08482d3014202940cf8167277204849099339049614840a68332824302942039211072a4e4c0e9402f82420744084804d075200bc0168017074e3dd4169824d036e078c05080a503ca026c50b92e7154e2a3c69e8c1508f60d8c6ce931910e2044c11341e5809a04247ba840705220de20f1cd3702410746189802c82430424169826f00590426016810900b500b600c81ab036201340e881e5046204842c6802d041e02e40a681e28523367c1fe41e5869607460a680c1036e0de404d8407014e0794185856d01720742146c40501960a44000804f080a3dd414682d30bc2359409c8fdf1fc63ebc7f58eeb0082163c1e78498852310148c6824d00020a3416981391fbe3fa4775804119fe0e3c7f6428da2de0934000840505a60e8c1d480cb184e04e40c8842d05133bac7f08deb001b017c006425584aa09ca0ebc0010c6d00e61ee8038800f075c00342878a5a123a10ac21104290a069fe88d484fb0254460426b888a45da002c5e5000909560e08b38815f0964057425380b60c6a120c1d91205019603288de846b18843614207875218dc12083a9040e309c1d1863708ae08d41f59062846b0ea41038c2708b2115c1d1863700c2418c6b3847b067e470411a42078c6e081a11ad40d1669081e13982951441074e5a9840681ef2f3415640618752054c20280f700c2092207bc23502a600641d183a90aae03dc1398b09184e015c07981d3035a081c12982550612418a12ac7eb20c5094e1d480f7046a211c120cb0512ed03de0a9840501ed08d60a984050752018431b422580020b9a10dc017027216fa103cbaf0ded07762a381dc83d310140f440e9880a03a2094c017025107f61d48dea83f3003c73741ed8b164cd2004c70d001107ae04a8a1483bb169c945800883b302ec07841a983520764791804683b3005c00c866d0cd616dc2da817d05ee185c37f8e8503fa088c0ec41a9880a0d740cc863701124da40e181c5064a4f220ccc08b033219ac00c86370cda07742f683a9045e0954124817d105506660d485f3080a005c065866d0cb217b40cc80dd1fbe3fb43bf8e688353101400b80cb19de157c2f08fe91fbe3fb47348445007a1c0a0c7c45f1cbe025a0c5c0270755048e0918f34830f1acc1a84167833e4ee40b340e7843628740738a3c830b40d452084db145905ce8de8c1881d302241c9863701d2054c2df8173021602242de859501161f42085c095049210040858017161209f42659339009e05941204173812a0eac0a9c3a90b7e054c613817302a600040d4417386d6063a0a9c3a90b7e026403c836b1a9606140a94099875209f2045c1e901320a641a18089072e0ed42de84f10b2a364c0458173012e1e5415e9319030e0fa20b9c08b0132025402d8001080202241c98397041a0d0c0f49333181a0eac2dd8e090b5d022e04c829903d20d0c2788d93011216f42ca8393072e083400c83b516e216fc04a824903d630340b98223011505ce0b9818a81170924164808b12b907ae04c81e903d602242de859516e202541cb834301120e4c10683ab04fa025c0f68473084d07b6124822309e2006404483e92742062a0f5c3432666309c16740998132011a0f4c0170b7d027e8eb8473013d07761d48b0883b34ebc213809683a3) (ReplayFast.packedGroup 6 0x6c03c867700aa025403980a702b222f490e804d01dd01ce02d801b00f2334c0478055000e100465683c504ea1adc54791bd0255008665488011b5d006e16e809502f201cc0008637000e006c039805500b645ac200809500f6008445c83051a9649840838a63165e2bbc8318a4925064a4c070402180f6001c00d807300024b74200809500423b44265402180b64e7c108823b04520bd4111916b0802006c0478055056a0bb429f867d0cee168c25c83c101e22a3c01080c5237a4a0a03dc073044600041268007012a22fc02a805b22d6100400d808f0cb2001c04a88491a2e0c14083833f1fd237ac7ef87431fd901ce04a814a809f202c027806580023faa02dc01b080a01948ab805500b61fbc039405b880a01948ab801b00aa016c039cc931ff5016e202806522ae006c02d80951bf6001c803805501ea080c071824900020c1c7a7855527a2090c7d3406580b60154078806513fe01cc5408203155e2aea039c9510606204426b8a9080cb016c02a80f125561f143ac8c410f7e1f9c0328a7101e24aac3e28759188207c4202802b00e61602032c405005602541018aaf06b201e40008a8f13fa16b490585e680b74b3c202802b080201540328c9300b62ba453d88df0b8e2a4a032c05500b604cc03d8ae900ca020454884d70bd220442e48a5905ea293a040c05515d2016c099807b00ca20fc4f2406581e2136419d806480f72ba430e85e900e7171c2008a7280b71014015805501e201cc02d85ad09b2031c538405b88020154078840500e60b5402d8ae9000e02545278a91152e135c83d83f080e710148ab405b85ea01540038095080a03fc8ab805b005603c40828fdf00e6047c5384055880a015403d8081002e258c18b804a810301ec000807900aa06440038095037e3d3c6fd9007005a155434a8efa80f701ec00b8055012a462c50281030416030c0608081022a042415d9028821301ec8c58017140a082c06180c1022a025402a810303fe046c17e81090b0632241078270823703040618017140a02542dc82310b06254a08ac4050056005c02a80ff12c60414214810ba5862a3a082c10b14b1020606080c3020a10140158017036e0a2c2c685b914b2020407f810b8b5a294a040ca47002e281402a8191012a04244a38dfb1df612140404109812a254a081d37b10ad020607a8a3080f7462c0f484050056005c0038feb1fbe455c7ee80731a7229c2039c5ad07b220445404055812a0934124807300aa01ec06080c3020a001c231828b09d200642c6818e80f702540a2805580e60254466800100aa01cc03d8019020a030c060828b0b1a121a03dc0070206060c595811b150901ce04a807280ab025402a8073805a06fa02ac24d03fe001c04a8055020a030c06080b900e60eaa02ac00100f209340ff8007012a048495f8acf01de0c2c02a80b9069e32e202ac0951a95013e81682611bf5001e04a80f500360e8c003804f049a016c02a90731c22419c83b8545034202048368033006a3bac7af8457184d015604a804f0296309c2168007012a093400d80f5206240b46fd807b0949013e8b78055000e0e8c00d8095021202540858253140628d4027410b812a202c89f804e80ab001c200801b0c6e0004a47813300aa02544058a0b1256284c506801103ee203a02ac01b000e18dc000810b1ace0e8c09980951016045402a8130822b0b5c42e8acd1041042e00d8007021618dc000948f05f602544058401080a00ac0c48937114e00444088933022a289a085c01b195a042a098cf4f206240b401f8efa8217025412489fd000e006c04a80011015042660a880b146d021e04a916b04a5001e003808713fa021c08484050095042604a83a30212016c1ae937b1ace021c0a58271002e309c02b855b27921e040988bb701c23f9a084caa7010f001c31b8109093618dc0848007080a05d44b1400781720e8c085813b010e073c6cf8637049a0254108800702c6077c7c3832f068d04ee0858d67049a0e8c09d820301721fbc3f28245000e509209dcd67049a025412982488217042c553413593162d745b3410b82161e1400d88bc82172a1c202810a80ab0154043944102c6057c0ef8f8708ae096c0a84133880a00aa098c47d06123e1a093c14f014904861428119823a433a08ac1f506dd04466fd816b1df504360938a55232d042e11e85368213025402d4021948629c453c8a730042298207fc537128103f603c8d2902fa092207bc07d13dd03a60db82c6801b003477540e78602288206bc8511681035605682df159601a40ad8ac3052603fa069c4d703f611aa068d4050225022e5d78d29025a206c2094079803601e2027c63713f9006e0748a0522d6006c0e68a0480372814068804f053207a4045939f145210141da8b71012a016c00085a5011216f4200859500364d4c60682c1075609f43c58f9b051e05cc0f3401b812a016c20293f3033a006c424850d27c648fc0d240d1940a013c0f4808f080a2dc40e181c505ca18b404b9353181a09f2045c40516e2006450280890451013e04a82530f0a2814202808b0f51006e00d8cad003646cc04a801701a2016c0a5804f184e345c08583aa81a302540778248803702542029289075603a4082808901160e6c1ce82fb00b60ed400d916b27de005c12380b912dd00ae4a689b7129a))) (q (q (ReplayFast.packedGroup 6 0xeaa00cc3ff02764e6c055801d002a023402682570ab6309c0798bfb2266006407182ee80b30ea402c407b822a39b202cc83f00b202a48f7405987fe20fc03b808d00f603c402c8c79039e341a02cca8f149a2acc063805901be1ac407d405b849a014c2f086c900b5016653980cb14f629c406c924b150201160a78a7e801b003402c80530316011404d8087151d003602c800d004e0ea403f409d849a09a46a8405980b22a3ca278a8680b339dc02c83dd013a0e8c802409d80b20f7c813805907ba0474802800d0a560c5c553808d08f50166029902c801b03540508e7700b20274062824d032214e40918c27027210b40a6800d1c1d048e0628272813b028406a805302320f6c56b80c516120eac8ec814b013a4ce408d93c8818b014c06a807b0752048a02cc1d900b2036c24480c708f20312091d02d200a04741ee921f1ced035606a807b0c6e022c08a8e7681ab05440298df91cee00c48168207200a15341bd87610fbe17841ff86cd1f720c14299901881430a34045807b04e501fe05a8df9000201fa043c11d205901fe7fc83ab049a014c05080870db21c5406a807f006a086206ac08b24b603fc0bf80fd00e2358409883308143014c04d824d014205ac01980d481432a3c73b808b010e00b4091405587e60c1404e86e70ef247640a48047015e17840c5805504f609cc3f4815d05864fa4542405587e602bc2f083050dce1de435a80550272049c0ae405594be503402a409d87e61b9c3bc91d90292181c3168047013a1c2c04a84a3060a451c1e18523015e143c4ca8191027202820a9c07b011504a60fe8fde81cf0f5c41e408f829e2cbc126814f01ce023c03e8ad102aa04a4023814f103a054c0cd82211665054e0f981710dfa2ccc3de920082a30a34139414f8c6e238c03c8cd28297070418840f581ea34f2026c2590099048635c812081e7014c079414780a62e620a2d29b026504ee02985f08267014c8f5413180a6285a097c0011435006629280188243014c0bd411f88a221f208ac115151d011e08f8053008d047e03c86368237014c45841179ea239ec8188c8f11161c5480487d507462e2480a40f7928203dc05340d58b564042051c07907fe0eac8a080a3185206cc0574007800e035208ac0070481043e003827680b3001c02c40cd800e0332086c00705a5042600382cc815b001c05640df800e037a00cc019050d011e0038046820b001c44f4103800e360a080c01910e503fe003889a81fb001c44c40f5800e3592079c0190e4103be003890681d300642ec40e580321752064c0070191038e003820481b7001c47040cb800e23da063c0071205031600388fe8187001c47540c1800e239a057c007080d029e00388f88043153401040a5a1ea0872050ccff0779027e0038f74812b181ca2240938f7220a2048c1f300fa040454a8a4d14ba08b4374408f80a62312046c05325cd022e00380ca8113014c0a94087800e08e203dc637156618dc202890307fe18dc03d85110c6e036c03b93c9152a29fc040c1fb24f6456a03dc05303d62e5c57a91ee80df04b45da890d262d008e00a801d0045019e02985be80b739a47ef803d00b5014e1ff805280c315942b38fac80af456425b857d0fb21f6c3b2871d06fa087c7a1405380f25244037805700c2501c13280890bde014c00c828100cd01be02b8061280e022400c807900de16d465a9431033206a49e4406f80ae018403c949100cf045c2ca80890bda17bc1d4806700f218dc09c8049080a0a34a038053003202349e4808b182a39ac120906280cf0a3403c86371a162a3a030c0890bde17b402b840500f20184106869100ce51b40658d31036a06bc050810f01d1019e02b807905ba01bc044807905ba0fe412a807b1a5217b403380530032024c6938aa7190630541cc832280f701e400b817d01264f3a030c05700c60184037c07904da17bc2f685952846366408b86491776225a030c05700f20954136806107521f42030c09300ce08ac04483a90bde17b4202801900f202d4038946d01961edc61a857b022e2ebc64180db02721d540ed884d163618b410a80d480af01e4124806f00c2155c03c8273051a309c0eb817d035a17042f781db00ae39a47f183d500f63f9a02bc4050032155c03c8273184e05f45d784ef1a5206b407981d700ae0a3403080530272020407284f50fd6170c09788b4810320ec1208e7480f701e49998073960a253a037c3ab00a70ffc029807923ae0e9c584405380320e6c127839500f210140378073019613dc0528053059e15ec202807926a6524404089a7025a01ec1dc83050659020660c80911d2501ee4d3812d08b60ee2029c0a509ee1014065857b0032156461385c10b2a01ec9f783b900a6043203dc40500f202447499491134d01ce03985590b821654146806f184e01e423c821b1a162922039c07926c60b72037c06f072a15ec03c85ef0112045c1d382dd1612076c6948273013e014c0a384c480df0e9c2bd83950736006404480fd09de01bc03983a300f22c240c585ef037204f4909809e80e70e8c4ca405b9fc23fa44508fde80ab3f7c6f58feb085e3eba026c0af0959006e01b837c800f0154026805b003601e40038cad0655015602d801b00f232b402d801b00f219dc0438055161e08fa02ac01b00f20254077404d80b6) (ReplayFast.packedGroup 6 0x1dc4058212802300447a7902d004b0e8c489901280434be41618fd8802b40b477d8021200e00547a780131bf6111c369401580020052010c015000200840098f4f205a37ec25480228043004c088401580263bec6fd8feb02d2008400a80238746404a010c011128100568168efb002637ec7f58169006609840cb903080270ea477d9007088e3bec0208063049a004c7f58f171e9e09947d381dd2059004e031824d06ea165c1414011a00e001c0088efb1e9e4d6c8184011a062401c0038f4f192e1d9c38e84dd1fd600341908e78800f401c003810d020e1fa40059031192e1d7488f8011204611dc22a80951f763fec196806b1fb10046816800328de404c1f980ae80171114818400780263bec0b59007088e00dc008837d000e1d9c80986df205a002c041824d0172098436a8feb05a20b84371400ba00e111c0b5800b0962064405d808b1cf1004e77d816b200e111c01b807700220df4327805d0ece1d8c0058fa70dbe1e6c2588085205a093413091f7092a030c4178bd50181004686d9006800f0e1c03b83aa8007001c009802300061ae435e81810635000e098808d000e008c09e83a3004a27bc003801305f6008400a8053004e004480b925b000500962e7808d000e02e44b08d9f154d008e04d80230152004a011c053004200540838a4880430ffc0098023000e0bec0128021004f00448a540218026008418581208043001c0128013063627f4031802300420054029804f03460f740c08af0804b004c0038315060e046c06389fd0122253a011c00705f603dc0118315151d004e00380630025008e5458a71014e020454140218002001c12480070092033c2918023078d00763b48128802b0054003806280333d3c7a086611ea10056009808b002a00b400c8007013604ba00cc007013602e44fe4015a4b6022a009c249000f001c04d91ee800f004c003810d002a003413940158026001c00c800d805a022a003c007085a0054009800d049a178401383a9003e0064133804d00ad00660a98012802b0a34009400780260054003828d10f1001e009808b0032004c00a83ff004e0004009808d20ca1204459925b00a204c4137809f045648bc00982fb00a2026c05a813101fa03d49098006803300542298013003206d4028808d004e11ec0008167019100660098071004e028a00ac18b0027007400c8013002a014c2f083ff00420c1489b8263165a00541ff8021060a44dc119801d04c6004c0e08147023602340988053067e04e4037812a8043004c00a81c10236014c083802904660cfc00a811b003200740148263015a014c009810714e20d0409986a5001a09342f08deb1fbe3fac7348fe306ae00c4010889509e61d3c3ae85630ac24484012863f01cd00a600e8019027d007600c827305f6005400981c10236014c00e87e9097229fc4088ab2803b00540e08a8e8033004c00a81c102360e9c00c8269028a4f2402d4019802600540e08053151e006413380b3226d006600a811b0382004c1268053028a4f245ba4013802a00640a281330d4a07040a3811b00a6081c1ff83a910f209c400e80290072004c08180ef0ee226cc06c80d2805301540f6401d803221e4613842d07520e8c1268191027205341444019874600041d4800d0032150c00a828f049a17841ff8029003a01646d640299cde3d1464787130e2e43f43ef827900523ed4182900a80b3150c1268bdd0fb61c7400e87471c9900762a1824d17ba1f6c38e87d321fa159413c8c8f00d20c1479d4019801a014c2f08dfb202612bc7a74015801a093402985e100b2005400c801d0746404c0008f4f0a922f743ed871d0149007600e801500b2003402f856500ea08947374075801a159412685e1044a0134805826307ae21ac7a2405f801a150c00e8019002a0164046824d0bc215f41d187d30fb2447c36e80691b5a39bca37805f072239cc3fc84651c7e0e2422b882a80d309342a1857d0fb61c743ec86dd0fa6448488f8c8f00023d1c7a28dd501ce017c1c8946f092e1fe42328f491d8e115c1a4404d8ace03e200ec015000201641ff826f002a04c400e813b045e3a249cd401d803201641d183ff04de023435c91ef154e359c95081ec8033005402c8225075500561ff801500b209cc138808d0262003412680530bc235fc00c83ab0ab6081c613842d0a161f5c3e780390272007432c86b50a1e03b42f98b0521d6249473d80bb018500e67f58e6907ae3f8a00ec83b202e480c58280c3130e24944c58ac5249500660468d7f07fe005402c82710456014c1c383a3020e2c645608141241d005602c827304e2023409883ff2922006400b86b50212095c00a801d0156223c07182ef02924f0435a805306a1006601c80190d720ffc1d6805904e201346b3822b15960a5c06b404d80720164026827080730164139803900321ae4a4883ff04e24ce40f683ab00ab156c02a920300d10156182805500d32c144b68925131606f44c3405585861954096883b1fed00e600c86b907fe0164139827100724ce40f6813900a63fac734805b040e309c1ef84e91fcd00e60c8949107fe0c1402c8273001a014c2f081391fd639a47d78deb0a8600e40188fdf0376156c1d18d6707be3f9c0348bb72406204403a401980b209c4139949102620ffc09d939b003a223c00c804d80aa)) (q (ReplayFast.packedGroup 6 0x2acc55391ef102212e432f8abb004a00cc070400b808e007400d800900260434161801b0042002a00ec023045600a441f80c7279200742e488070e621bb44a780c7028605bc877400b80163f7c734802f1fb900460088d5306160c5c8fb80b8803b0bd40184005800a375200dc0051e7d00660028f50802700dc7754011862e009a006c313004d0016023801b0072001c0098005042e003400c81a3001e0042009c013004d006600e8005042e0be434285fb178e007c33080190652313a00fc005042e32645784013842e004c03c800700760034015801f049a001401683dd17ca3702016c02b049a30e405e402b807a007e015824d062e007c089402b8056003401d402b849a00d49d2802b00f2007401f818d005216b401682170e321f3c2a78079049a045c2fd84b4807f0c5c547403d800a00ac6f7403b849a0344002802b1bde0934015801d00763f3c89380ea807700ac7774039812e007600e8021042e0074002803b007a009c342807910162f1c33083150072031c55d800f011e253a01ec01d003200740108015003a0bec160819d0972003c5ed403b803a085c002827300570c5c0078a8e803b007400d82c10055007600e8005042e3454139826f00f20b0418b82370aba00ec98c845f204a2a7a01dc2b9079601b413f8d2524a5007600d82c1003a00ae893802a80730b8401c402b800a085c63f8af1004d0076002821715a5006e00d80050491006e10b801384e600161d4800507ee009c00985350626006c31b801d003f10b48f7401d822601ea009c0131aa647bc02380050026003419383f7085a044c736803b007e001a009c3f7004e01dc10b801d0c6e4f2406392a7028600c41e4802a800b00141fb8027074e0ea46a98267007a00a403c82170026007c2d6803f004a022a01fc3a9074e0fdc016804d0e8100f61fb802704ce2d9404e80610b3500b6802802d193100e605c8027808e009c0a789fc806f05ac00e4033808e470436140318052011c00380310b5a2912018ca4f029e2932017cfcb1fda17ec2228661016100b680283dd1ced005e014801705ba01e40858006804f009c0034015808a019c00a80068057031c9e4802905ea00bc526401b811600b48c54009928200a44a58047001200ac4a84009802e036c0048031003616b44a880f112921e8c49c894f008e061c35981d51061006e01880db011607640048047039603c44a4893909ae20a43dd877b07ca0f8c1ba83ad0cf20e541d3811904a2151c55388312806006c0c3875d0ece254439a871d190235bc3a3893f1cc635ac41786d504c618da018c0330b5a00c44a8403381b6076425e84970116011c75e84f50063053c4a7402f8b921cc4403822b004709b40018270803b00746f54005803a000c02380070aea0084893800518fe402480280231ddd001600f8ec7188e3d347a88f4302da4f2c61291e7023e14542fa87630cbe1c0c3cd80050126125200ec0770252007463f80031e7d007603b812906ea000c023842d003a111421f907701ba3d8483880770252043c587824d11163a2a001c0010c6e031c014804700ee001c5598003002e03c44ed8a8e804b005c0238007004a2cd2015c5ad000d000e001804a8053000c01540278006258a012c003290100461ee8af0801f003c0448006801f009400c800f1cf6009c0088e4d176e0e8c0fc8e728023006400883a91b59004612f803507464834737400f804a0064013854307ae00a4007825f0e8e1c6438a87cf0faa2e24008852b0746403480a85f90866142c2d690ea80230e8c805400f87ae0094007802f075214ac6f9400f801e0ea41d18df0801f00a410b8019004e150c2d2800f002100be1d48df480530f5c01080250032009c01480011ea204941d18f44805314ac5db8f46804f009408e852b204239dc29c80270ab60ea49018ef9016e37e2013ce771e9a033464787130f12009429c811d0a564084010902f032a10cc77c873b05823f5a012c019004e0e8c73780251cee0ea46d685650c663932013c02507be0e8c1d48d5a804b000401040198006008403c800d00a200641c280bf0002022c00b83a30752001c014802e80330e8c00480191b3e2d4c07f40198702008403c800107520e8c00680190012022c00b80510062114c01981348033001c00c8025004e14ea019c0e916a60402018c00307020024010808b001a0144459845d012e181c072809f020900a60148449205d00a622480291ea1009e0038019004a009c014cdfd202a05ac25440278cc22f1c01f4025a05e19847fc402384ba00fa010c0990c6e008c61380890752081c012802108ae01ca012c637075211640394023875204340394021800e00840118e731cee003c1d18e6e8047001c1ef901f204e0e8c007900e804339ec1ef902a802b000c6bd4011a05e045c1d486848013000c05740078012401c00383a91bf50026818800b1e9e010c0038dfb088a00447d38063049a40b42b38008802311140058f4f000e37ec193863d0225002e00a80071bf6043473c83a9200e00f4818800b0aa20042005c0071bf60ea40059006802330943b187cf0041001e81880110046001c8169007004a3fac1308015021a39e40188cb10a2a09aa012c011058a0052011c01100ca00448168015021a39e401890310a8a078401140119e9e40b401280111e9e) (q (ReplayFast.packedGroup 2 0xc0238aa723de00240c98b0508aa0baa006c1d7000b001c0078313001a018c002807d0011003e00382dd06b61a241ac81cf06c204da005d493000f001c00a800b04920bec007801701e22acc5ea8a8e801f001c005824900020014008800f01ed002e03180078016000400c800b062e01e417d8a7f000e) (ReplayFast.packedGroup 0 0x10016031a000c007001a001400094311576001c0028001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30382 : (runProg 6 (evenMask 217) (s30382,get4 s30382 0) p30382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6427 := (m.poolC false [24, 40] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h60 h76 h86 h88 h90 h94 h100 h102 h104 h108 h112 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R (R Z7523 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z787 79),Z5215,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6112,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2953 113),Z6809,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z4302 u22 22) u86 86),(R (R Z7694 u94 94) u116 116),(R Z164 u36 36)⟩,⟨Z1065,(R (R Z5372 u22 22) u86 86),Z1065,Z1065⟩,⟨(R Z2240 u108 108),(R (R Z6240 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3237 63),Z6969,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4795 u22 22) u86 86) u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1402,Z5737,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6436,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3452,Z7098,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5045 u60 60) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1752 100),(R (R Z5975 u24 24) u88 88),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2672 u36 36) u60 60),Z6623,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3682,Z7268,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4054 u76 76),(R (R (R Z7554 u24 24) u88 88) u116 116),(R u65 Z26 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5283 u60 60) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2116,Z6138,Z2116,Z2116⟩,⟨(R u127 Z3050 127),Z6844,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4538 u112 112),(R (R Z7730 u94 94) u116 116),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),(R (R Z5402 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2319,Z6314,Z2319,Z2319⟩,⟨(R u127 Z3261 127),(R Z6998 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4916 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1464,(R (R Z5800 u60 60) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2525 113),(R Z6490 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,Z7135,Z3500,Z3500⟩⟩,⟨⟨Z691,(R (R Z5077 u22 22) u86 86),Z691,Z691⟩,⟨Z1817,Z6007,Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z6703 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3733,(R (R Z7311 u24 24) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4116 u60 60) u76 76),(R Z7602 u116 116),(R u1 Z44 1)⟩,⟨Z962,(R Z5309 u112 112),Z962,Z962⟩,⟨(R u44 Z2148 44),Z6172,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3128 63),Z6888,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z275,(R Z4680 u112 112),(R Z7768 u122 122),Z275⟩,⟨(R u90 Z1317 90),(R (R Z5479 u60 60) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2352,(R (R Z6362 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3317,(R (R Z7035 u116 116) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R Z485 u26 26),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5833 u60 60) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6540,Z2541,Z2541⟩,⟨Z3579,(R (R (R Z7204 u24 24) u88 88) u94 94),Z3579,Z3579⟩⟩,⟨⟨(R Z722 u94 94),Z5147,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1917,Z6042,Z1917,Z1917⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6730 u122 122),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3762,Z7445,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4250,(R Z7649 u116 116),(R u1 Z104 1)⟩,⟨Z990,(R (R Z5352 u22 22) u86 86),Z990,Z990⟩,⟨(R Z2187 u122 122),Z6200,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3195,(R (R Z6918 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1369,(R Z5698 u112 112),Z1369,Z1369⟩,⟨Z2368,(R (R Z6396 u24 24) u88 88),Z2368,Z2368⟩,⟨Z3372,Z7076,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z555 79),(R Z5001 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1657 u88 88),(R Z5865 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2595 49),Z6580,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3635,(R Z7237 u122 122),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z752 79),(R Z5189 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1946 u40 40),Z6078,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2859,Z6783,Z2859,Z2859⟩,⟨Z3814,(R (R Z7503 u24 24) u88 88),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R (R (R Z7530 u24 24) u88 88) u122 122),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5257,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,Z6117,Z2083,Z2083⟩,⟨(R Z2961 u122 122),(R Z6815 u116 116),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z173,(R (R Z4311 u22 22) u86 86),(R (R Z7702 u94 94) u116 116),Z173⟩,⟨(R Z1072 u86 86),(R (R (R Z5385 u22 22) u86 86) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2249 44),Z6260,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3249 127),Z6980,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4845 u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1422 90),(R Z5745 u60 60),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2478 u40 40),(R Z6446 u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3460,(R Z7104 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5054 u60 60) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1783,Z5982,Z1783,Z1783⟩,⟨(R u49 Z2707 49),(R Z6663 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3697,(R Z7282 u122 122),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4070 u76 76),(R (R Z7562 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R Z913 u86 86),Z5292,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2134,Z6148,Z2134,Z2134⟩,⟨(R u127 Z3061 127),Z6859,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4608 u102 102) u112 112),Z7739,(R u65 Z232 65)⟩,⟨Z1235,(R (R Z5407 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2329,Z6328,Z2329,Z2329⟩,⟨(R u63 Z3267 63),(R Z7006 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1491,(R (R Z5807 u102 102) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2529 113),(R Z6498 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3522,(R Z7149 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z697,(R (R Z5082 u22 22) u86 86),Z697,Z697⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6016,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2756,Z6713,Z2756,Z2756⟩,⟨Z3739,(R (R (R Z7319 u24 24) u88 88) u122 122),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R Z7611 u122 122),(R u65 Z64 65)⟩,⟨Z967,(R (R Z5320 u22 22) u86 86),Z967,Z967⟩,⟨(R u44 Z2152 44),(R (R Z6178 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3153 127),(R Z6898 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4692,(R (R Z7795 u116 116) u122 122),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5497 u60 60),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2356,(R (R Z6368 u24 24) u88 88),Z2356,Z2356⟩,⟨Z3324,Z7040,Z3324,Z3324⟩⟩,⟨⟨(R u90 Z502 90),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5845 u60 60),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z6556,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3598,(R (R Z7209 u24 24) u88 88),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z735 15),(R Z5160 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1922 u102 102),Z6050,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),Z6738,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3767,(R (R Z7487 u116 116) u122 122),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4270 u22 22) u86 86),Z7665,(R u65 Z118 65)⟩,⟨Z1010,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1010,Z1010⟩,⟨(R u44 Z2192 44),Z6211,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3201,(R (R Z6947 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4747 u76 76) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1376,(R Z5704 u112 112),Z1376,Z1376⟩,⟨Z2381,Z6402,Z2381,Z2381⟩,⟨Z3392,(R (R Z7082 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z579,(R (R Z5008 u76 76) u112 112),Z579,Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5872 u60 60),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6591 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3642,(R (R Z7245 u94 94) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5195 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1989,Z6088,Z1989,Z1989⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6793 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3826,(R (R (R Z7509 u24 24) u88 88) u116 116),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R (R (R Z7536 u24 24) u88 88) u116 116),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5262,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2104,Z6122,Z2104,Z2104⟩,⟨(R (R Z2989 u26 26) u60 60),Z6827,(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4364 u60 60),(R (R Z7709 u94 94) u116 116),(R u100 Z180 100)⟩,⟨Z1141,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1141,Z1141⟩,⟨(R (R u44 Z2265 44) u60 60),Z6288,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u127 Z3253 127),(R Z6986 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z406,(R Z4892 u60 60),Z406,Z406⟩,⟨Z1429,(R Z5750 u60 60),Z1429,Z1429⟩,⟨(R u49 Z2512 49),Z6458,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3467,(R Z7118 u94 94),Z3467,Z3467⟩⟩,⟨⟨Z671,Z5062,Z671,Z671⟩,⟨(R Z1789 u36 36),Z5992,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6669 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3706,(R (R Z7291 u116 116) u122 122),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4092 u76 76),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u1 Z36 1)⟩,⟨Z941,(R Z5296 u60 60),Z941,Z941⟩,⟨(R u44 Z2138 44),(R Z6158 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6872,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4620 u102 102),(R Z7747 u122 122),(R u65 Z239 65)⟩,⟨(R u90 Z1262 90),(R (R (R Z5412 u22 22) u86 86) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2343,(R Z6348 u122 122),Z2343,Z2343⟩,⟨(R u63 Z3274 63),(R Z7013 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4931 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1497 u94 94),(R (R Z5813 u102 102) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2533 113),(R Z6520 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3542,(R Z7167 u116 116),Z3542,Z3542⟩⟩,⟨⟨Z708,(R (R Z5087 u22 22) u86 86),Z708,Z708⟩,⟨Z1874,Z6023,Z1874,Z1874⟩,⟨(R Z2776 u22 22),(R Z6720 u94 94),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3746,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4184 u60 60),(R Z7622 u122 122),(R u65 Z68 65)⟩,⟨Z973,(R (R Z5341 u22 22) u86 86),Z973,Z973⟩,⟨Z2156,Z6184,Z2156,Z2156⟩,⟨(R u127 Z3164 127),Z6907,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z300,(R (R Z4714 u60 60) u112 112),(R Z7817 u122 122),Z300⟩,⟨Z1341,(R (R Z5623 u60 60) u102 102),Z1341,Z1341⟩,⟨Z2360,(R (R Z6380 u24 24) u88 88),Z2360,Z2360⟩,⟨Z3328,Z7051,Z3328,Z3328⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1628 u24 24),(R Z5850 u60 60),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),Z6564,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3615,(R (R (R Z7214 u24 24) u88 88) u122 122),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z744 79),Z5173,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1931,(R Z6060 u94 94),Z1931,Z1931⟩,⟨(R u127 Z2840 127),Z6746,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3774,(R (R Z7493 u24 24) u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4282 u22 22) u86 86),(R Z7684 u122 122),(R u65 Z129 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R (R Z5364 u22 22) u86 86) u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2215,(R Z6222 u116 116),Z2215,Z2215⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z6951 u24 24) u88 88),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4766 u60 60),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R Z5724 u102 102),Z1388,Z1388⟩,⟨(R (R Z2396 u102 102) u112 112),Z6414,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3403,(R (R Z7086 u24 24) u88 88),Z3403,Z3403⟩⟩,⟨⟨Z586,(R (R Z5022 u76 76) u102 102),Z586,Z586⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5958,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6598 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3649,Z7251,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5200 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2002 u40 40),Z6096,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6797 u24 24) u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3832,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R (R (R Z7543 u24 24) u88 88) u116 116),(R u65 Z22 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5278 u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2110,Z6132,Z2110,Z2110⟩,⟨(R u63 Z3036 63),(R Z6837 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4492,(R (R Z7722 u94 94) u122 122),(R u1 Z200 1)⟩,⟨Z1155,(R (R Z5397 u22 22) u86 86),Z1155,Z1155⟩,⟨Z2300,Z6298,Z2300,Z2300⟩,⟨(R u127 Z3257 127),Z6992,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4909 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1438,(R (R Z5794 u60 60) u102 102),Z1438,Z1438⟩,⟨(R u49 Z2520 49),Z6470,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3493,Z7129,Z3493,Z3493⟩⟩,⟨⟨Z683,(R Z5069 u112 112),Z683,Z683⟩,⟨(R u100 Z1798 100),Z5998,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2738 113),Z6694,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3726,(R (R Z7307 u24 24) u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4104 u76 76),Z7595,(R u1 Z40 1)⟩,⟨Z951,Z5302,Z951,Z951⟩,⟨Z2144,Z6164,Z2144,Z2144⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6881 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z251,Z4652,(R Z7763 u116 116),Z251⟩,⟨(R u90 Z1268 90),(R (R Z5416 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2348,(R (R Z6356 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u127 Z3295 127),Z7025,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z481,(R (R (R Z4937 u22 22) u76 76) u86 86),Z481,Z481⟩,⟨Z1510,(R Z5821 u60 60),Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R (R Z6532 u94 94) u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3560,(R Z7177 u94 94),Z3560,Z3560⟩⟩,⟨⟨(R Z718 u94 94),Z5137,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1893,Z6031,Z1893,Z1893⟩,⟨(R Z2800 u102 102),Z6725,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3758,(R (R (R Z7408 u24 24) u88 88) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4191 u22 22) u86 86),(R (R Z7631 u116 116) u122 122),Z87⟩,⟨Z980,(R (R (R Z5348 u22 22) u86 86) u112 112),Z980,Z980⟩,⟨Z2180,Z6195,Z2180,Z2180⟩,⟨Z3177,Z6913,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z309 15),(R Z4724 u60 60),(R (R Z7850 u116 116) u122 122),(R u15 Z309 15)⟩,⟨Z1362,(R Z5661 u60 60),Z1362,Z1362⟩,⟨Z2364,(R (R (R Z6390 u24 24) u88 88) u116 116),Z2364,Z2364⟩,⟨Z3352,Z7069,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4989 u60 60) u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5858 u60 60) u112 112),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2574 113),Z6571,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3619,Z7223,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z748 79),(R Z5183 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1941,Z6067,Z1941,Z1941⟩,⟨(R u127 Z2849 127),(R Z6753 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3799,(R (R Z7499 u24 24) u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4292 u22 22) u86 86),(R Z7688 u94 94),Z152⟩,⟨(R Z1046 u22 22),(R (R Z5368 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2235,Z6228,Z2235,Z2235⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z6957 u24 24) u88 88),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨Z364,(R (R (R Z4790 u22 22) u86 86) u102 102),Z364,Z364⟩,⟨Z1393,Z5732,Z1393,Z1393⟩,⟨Z2401,Z6426,Z2401,Z2401⟩,⟨Z3418,(R (R (R Z7092 u24 24) u88 88) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5028 u76 76) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1734 u36 36),Z5964,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6615,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3668,Z7259,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5204 u22 22) u86 86) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2009 104),Z6104,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2920 49),(R (R (R Z6803 u24 24) u88 88) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3847,(R (R (R (R Z7519 u24 24) u88 88) u94 94) u116 116),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R (R Z7527 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),(R Z5245 u60 60),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2066 104),(R (R Z6114 u24 24) u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2955 113),Z6810,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z165 u36 36),(R (R Z4304 u22 22) u86 86),(R Z7695 u94 94),(R Z165 u36 36)⟩,⟨Z1069,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1069,Z1069⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨(R u63 Z3238 63),Z6972,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4797 u22 22) u60 60) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1411,(R Z5739 u112 112),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6438 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3455,Z7099,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5049 u60 60) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1753 100),(R (R Z5976 u24 24) u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z6628 u122 122),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3684,Z7270,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R (R Z7555 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u90 Z904 90),(R Z5284 u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2130,Z6139,Z2130,Z2130⟩,⟨(R u127 Z3051 127),Z6846,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4548 u60 60),Z7733,(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z5404 u22 22) u86 86) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2326,Z6315,Z2326,Z2326⟩,⟨(R u127 Z3263 127),Z6999,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4917 u76 76) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1465,(R Z5801 u102 102),Z1465,Z1465⟩,⟨(R u113 Z2526 113),(R Z6492 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3506,(R Z7136 u122 122),Z3506,Z3506⟩⟩,⟨⟨Z693,(R (R (R Z5079 u22 22) u86 86) u102 102),Z693,Z693⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6008,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2750,(R (R Z6706 u116 116) u122 122),Z2750,Z2750⟩,⟨Z3735,(R (R Z7314 u24 24) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4120 u76 76),(R Z7604 u122 122),(R u1 Z45 1)⟩,⟨Z964,(R (R Z5316 u22 22) u86 86),Z964,Z964⟩,⟨(R u44 Z2149 44),Z6174,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3140 63),Z6891,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z284,Z4684,Z7774,Z284⟩,⟨(R u90 Z1322 90),(R Z5484 u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2353,(R (R Z6363 u24 24) u88 88),Z2353,Z2353⟩,⟨Z3318,(R Z7036 u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z491 90),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5837 u60 60),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6545,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3582,(R (R Z7205 u24 24) u88 88),Z3582,Z3582⟩⟩,⟨⟨(R Z723 u94 94),(R Z5157 u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1918 u102 102),Z6043,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6734 u24 24) u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3763,(R Z7460 u122 122),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4254 u22 22) u86 86),Z7650,(R u65 Z115 65)⟩,⟨Z998,(R (R (R Z5354 u22 22) u86 86) u102 102),Z998,Z998⟩,⟨(R (R Z2188 u108 108) u122 122),Z6202,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3196,Z6930,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z331 79),(R Z4736 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1370,(R Z5700 u60 60),Z1370,Z1370⟩,⟨Z2369,(R (R (R Z6398 u24 24) u88 88) u122 122),Z2369,Z2369⟩,⟨Z3375,Z7078,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z556 79),(R Z5004 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1659,(R Z5868 u60 60),Z1659,Z1659⟩,⟨(R u49 Z2596 49),Z6587,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3637,(R Z7238 u94 94),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z753 79),(R Z5190 u60 60),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1948 u40 40),Z6079,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2860,Z6789,Z2860,Z2860⟩,⟨Z3816,(R (R Z7504 u24 24) u88 88),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R (R Z7531 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5259 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2086,Z6118,Z2086,Z2086⟩,⟨(R Z2986 u60 60),Z6816,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4312 u22 22) u86 86),(R (R Z7704 u94 94) u122 122),(R u100 Z174 100)⟩,⟨(R Z1074 u86 86),(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2255 44),Z6264,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3250 127),(R Z6981 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4855 u112 112),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1424 90),(R Z5747 u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2509 49),(R Z6448 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3462,Z7105,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5056 u60 60) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1786 u36 36),Z5984,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2712 49),Z6666,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3699,(R Z7287 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4078 u76 76),(R (R (R Z7563 u24 24) u88 88) u122 122),(R u65 Z32 65)⟩,⟨Z917,Z5293,Z917,Z917⟩,⟨Z2135,Z6154,Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z6861,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4612 u102 102),(R Z7740 u122 122),(R u65 Z233 65)⟩,⟨(R Z1256 u26 26),(R (R (R Z5408 u22 22) u86 86) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2338,Z6336,Z2338,Z2338⟩,⟨(R u63 Z3268 63),Z7007,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4926 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1494 u94 94),(R (R Z5809 u60 60) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2530 113),(R Z6500 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3524,Z7150,Z3524,Z3524⟩⟩,⟨⟨Z702,(R (R (R Z5084 u22 22) u86 86) u112 112),Z702,Z702⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6018 u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2761,Z6716,Z2761,Z2761⟩,⟨Z3741,(R Z7343 u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4154 u102 102),Z7619,(R u65 Z65 65)⟩,⟨Z969,(R (R (R Z5323 u22 22) u86 86) u112 112),Z969,Z969⟩,⟨Z2153,(R (R Z6179 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u127 Z3154 127),Z6899,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4696 u112 112),Z7806,(R (R Z297 u86 86) u102 102)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5504 u60 60) u112 112),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2357,(R (R Z6370 u24 24) u88 88),Z2357,Z2357⟩,⟨Z3325,Z7043,Z3325,Z3325⟩⟩,⟨⟨Z503,(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),Z503,Z503⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5846,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6558 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3602,(R (R Z7211 u24 24) u88 88),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5161 u102 102) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z6051,Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6742,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3769,(R (R Z7489 u24 24) u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4272 u22 22) u86 86),(R Z7675 u116 116),(R u65 Z126 65)⟩,⟨(R Z1017 u88 88),(R (R Z5360 u22 22) u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u44 Z2193 44),Z6212,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3211,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4749 u60 60) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,(R Z5707 u60 60),Z1381,Z1381⟩,⟨Z2384,Z6404,Z2384,Z2384⟩,⟨Z3395,(R (R Z7083 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u44 Z580 44),(R Z5009 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5930,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6594,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3644,(R Z7246 u94 94),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5196 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1990,(R Z6090 u116 116),Z1990,Z1990⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6794 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3829,(R (R Z7510 u24 24) u88 88),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R (R Z7537 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5264 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2105,Z6124,Z2105,Z2105⟩,⟨(R Z2990 u26 26),(R Z6829 u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u100 Z183 100),Z4426,(R Z7710 u94 94),(R u100 Z183 100)⟩,⟨Z1142,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1142,Z1142⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),(R Z6292 u122 122),(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u127 Z3254 127),(R Z6988 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4899 u60 60) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1431 90),Z5751,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2514 49),Z6459,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3488,(R (R Z7125 u94 94) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z677,(R Z5064 u102 102),Z677,Z677⟩,⟨Z1791,Z5994,Z1791,Z1791⟩,⟨(R u113 Z2731 113),(R Z6670 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3719,(R Z7292 u122 122),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4096 u76 76),(R Z7578 u94 94),(R u1 Z37 1)⟩,⟨Z948,Z5297,Z948,Z948⟩,⟨(R u44 Z2139 44),(R Z6159 u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6873 u122 122),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z244,Z4628,Z7755,Z244⟩,⟨(R u90 Z1264 90),(R (R (R (R Z5413 u22 22) u60 60) u86 86) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2344,(R (R Z6350 u24 24) u88 88),Z2344,Z2344⟩,⟨(R u127 Z3291 127),Z7014,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z459,(R (R Z4933 u76 76) u112 112),Z459,Z459⟩,⟨Z1499,(R (R Z5814 u60 60) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2534 113),(R (R Z6522 u94 94) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3553,Z7168,Z3553,Z3553⟩⟩,⟨⟨Z710,(R Z5125 u60 60),Z710,Z710⟩,⟨Z1879,(R Z6026 u122 122),Z1879,Z1879⟩,⟨(R Z2778 u22 22),Z6721,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3747,(R (R Z7401 u24 24) u88 88),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4186,(R Z7627 u116 116),(R u65 Z69 65)⟩,⟨Z974,(R (R (R Z5343 u22 22) u86 86) u102 102),Z974,Z974⟩,⟨Z2167,Z6187,Z2167,Z2167⟩,⟨(R u127 Z3165 127),Z6908,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4716 u60 60) u112 112),(R Z7837 u116 116),(R u15 Z302 15)⟩,⟨Z1343,(R Z5630 u60 60),Z1343,Z1343⟩,⟨Z2361,(R (R Z6386 u24 24) u88 88),Z2361,Z2361⟩,⟨Z3335,(R (R Z7054 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z512,(R Z4958 u76 76),Z512,Z512⟩,⟨Z1629,(R Z5853 u112 112),Z1629,Z1629⟩,⟨(R u49 Z2550 49),(R Z6566 u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3616,Z7218,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z745 79),(R Z5174 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1932,Z6063,Z1932,Z1932⟩,⟨(R u127 Z2841 127),(R Z6747 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3793,(R (R Z7495 u24 24) u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4284 u22 22) u86 86),(R Z7685 u116 116),(R u65 Z130 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R Z5365 u22 22) u86 86),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2229,(R Z6223 u116 116),Z2229,Z2229⟩,⟨(R (R Z3226 u94 94) u122 122),(R (R Z6953 u24 24) u88 88),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z349,(R (R Z4768 u22 22) u86 86),Z349,Z349⟩,⟨Z1389,Z5725,Z1389,Z1389⟩,⟨(R Z2397 u112 112),Z6416,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3412,(R (R Z7087 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨Z618,(R (R Z5023 u76 76) u102 102),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5959,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6600 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3651,Z7253,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5201 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2004 104),(R Z6100 u122 122),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2912,(R (R Z6798 u24 24) u88 88),Z2912,Z2912⟩,⟨Z3842,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4036 u112 112),(R (R Z7544 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5279 u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2112,Z6134,Z2112,Z2112⟩,⟨(R u63 Z3037 63),(R (R Z6838 u94 94) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4500 u112 112),(R (R Z7727 u94 94) u116 116),(R u1 Z201 1)⟩,⟨Z1168,(R (R (R Z5399 u22 22) u86 86) u112 112),Z1168,Z1168⟩,⟨Z2313,Z6302,Z2313,Z2313⟩,⟨(R u127 Z3258 127),Z6993,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4910 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1445 u76 76),(R Z5796 u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2521 49),Z6472,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3495,Z7131,Z3495,Z3495⟩⟩,⟨⟨Z688,Z5072,Z688,Z688⟩,⟨(R u100 Z1799 100),Z5999,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2739 113),Z6695,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3729,(R (R Z7308 u24 24) u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4108 u76 76) u112 112),Z7597,(R u1 Z41 1)⟩,⟨Z952,(R Z5303 u112 112),Z952,Z952⟩,⟨Z2145,(R Z6166 u122 122),Z2145,Z2145⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z6883 u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z262,(R Z4660 u112 112),(R Z7765 u122 122),Z262⟩,⟨Z1280,(R (R (R Z5417 u22 22) u60 60) u86 86),Z1280,Z1280⟩,⟨Z2349,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2349,Z2349⟩,⟨(R u127 Z3297 127),(R Z7031 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1516,(R Z5824 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2538 113),Z6535,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3561,(R (R Z7188 u24 24) u88 88),Z3561,Z3561⟩⟩,⟨⟨Z719,(R Z5139 u102 102),Z719,Z719⟩,⟨Z1894,Z6034,Z1894,Z1894⟩,⟨(R Z2801 u86 86),Z6727,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3759,(R (R Z7409 u24 24) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4192 u22 22) u86 86),(R Z7635 u94 94),Z88⟩,⟨Z984,(R (R Z5349 u22 22) u86 86),Z984,Z984⟩,⟨(R (R Z2183 u108 108) u122 122),Z6196,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3182,(R Z6914 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z315 15),(R Z4731 u60 60),(R (R Z7852 u116 116) u122 122),(R u15 Z315 15)⟩,⟨Z1364,(R (R Z5678 u60 60) u102 102),Z1364,Z1364⟩,⟨Z2365,(R (R (R Z6391 u24 24) u88 88) u116 116),Z2365,Z2365⟩,⟨Z3355,Z7072,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z531 15),(R Z4991 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5860 u60 60),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2577 113),Z6572,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3620,(R Z7224 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z749 79),(R Z5185 u60 60),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1942,Z6068,Z1942,Z1942⟩,⟨(R u127 Z2850 127),(R Z6761 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3800,(R (R (R Z7500 u24 24) u88 88) u122 122),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z153,(R (R Z4294 u22 22) u86 86),(R Z7689 u94 94),Z153⟩,⟨(R Z1048 u22 22),(R (R (R Z5369 u22 22) u86 86) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2236 u108 108),(R Z6230 u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3232 63),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4791 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1394,(R Z5734 u112 112),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6427,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,(R (R Z7093 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5034 u60 60) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1735 u36 36),Z5968,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2669 u60 60),Z6616,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3672,(R Z7262 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5205 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2010 104),Z6108,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2921 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3848,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R (R (R Z7528 u24 24) u88 88) u116 116),(R u1 Z5 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z5247,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z6115 u24 24) u88 88),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2956 113),Z6812,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z166 u36 36),(R (R (R Z4306 u22 22) u60 60) u86 86),(R (R Z7696 u94 94) u122 122),(R Z166 u36 36)⟩,⟨(R Z1070 u86 86),(R (R (R Z5383 u22 22) u86 86) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2243 44),Z6248,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3247 63),Z6974,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4798 u22 22) u86 86),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R Z1420 u26 26) u60 60),Z5740,(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6442,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3456,Z7101,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z656 79),(R Z5050 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1763 u102 102),Z5978,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2700,Z6660,Z2700,Z2700⟩,⟨Z3686,(R Z7280 u116 116),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4060 u22 22) u76 76) u86 86),(R (R (R Z7556 u24 24) u88 88) u122 122),(R u65 Z28 65)⟩,⟨(R u90 Z905 90),Z5285,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2131,Z6140,Z2131,Z2131⟩,⟨(R u127 Z3056 127),(R Z6847 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4550,Z7735,(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),(R (R Z5405 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2327,Z6318,Z2327,Z2327⟩,⟨Z3264,(R Z7000 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4919 u60 60) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,(R (R Z5803 u102 102) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2527 113),(R Z6496 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3517,(R Z7142 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z694,(R (R Z5080 u22 22) u86 86),Z694,Z694⟩,⟨(R u100 Z1848 100),Z6014,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2753,(R Z6710 u122 122),Z2753,Z2753⟩,⟨Z3737,(R (R (R Z7317 u24 24) u88 88) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4124,Z7608,(R u65 Z62 65)⟩,⟨Z965,(R (R (R Z5318 u22 22) u86 86) u102 102),Z965,Z965⟩,⟨(R u44 Z2150 44),Z6176,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3151 127),Z6892,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4686 u60 60),(R Z7784 u116 116),(R Z294 u86 86)⟩,⟨(R u90 Z1328 90),(R Z5486 u60 60),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2354,(R (R Z6364 u24 24) u88 88),Z2354,Z2354⟩,⟨Z3319,Z7038,Z3319,Z3319⟩⟩,⟨⟨Z492,(R (R (R Z4945 u22 22) u76 76) u86 86),Z492,Z492⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5841 u60 60),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6548,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3589,(R (R Z7206 u24 24) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z728 15),(R Z5158 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1919 u102 102),(R (R Z6046 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2806,Z6735,Z2806,Z2806⟩,⟨Z3764,(R Z7478 u122 122),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4262 u22 22) u86 86),(R Z7651 u122 122),(R u65 Z116 65)⟩,⟨Z999,(R (R Z5355 u22 22) u86 86),Z999,Z999⟩,⟨Z2189,Z6203,Z2189,Z2189⟩,⟨Z3197,(R (R Z6932 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z334 79),(R Z4738 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1371,Z5701,Z1371,Z1371⟩,⟨Z2371,(R (R (R Z6399 u24 24) u88 88) u122 122),Z2371,Z2371⟩,⟨Z3378,(R Z7079 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z557 79),(R Z5005 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5869 u60 60) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6588,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3639,(R Z7240 u94 94),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z754 79),(R Z5192 u60 60),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1950 u40 40),Z6080,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2870,Z6791,Z2870,Z2870⟩,⟨Z3817,(R (R Z7506 u24 24) u88 88),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R (R Z7533 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5260,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2095,Z6119,Z2095,Z2095⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z6817 u122 122),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u100 Z177 100),Z4348,(R Z7706 u94 94),(R u100 Z177 100)⟩,⟨Z1075,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1075,Z1075⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),Z6272,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u127 Z3251 127),(R Z6982 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4857 u60 60),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1425,(R (R Z5748 u60 60) u112 112),Z1425,Z1425⟩,⟨(R u49 Z2510 49),Z6455,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3464,(R Z7106 u122 122),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5057 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1787 u36 36),(R Z5986 u94 94),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2717 49),Z6667,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3703,Z7288,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4086 u76 76) u102 102),(R (R (R Z7564 u24 24) u88 88) u116 116),(R u65 Z34 65)⟩,⟨Z922,(R Z5294 u112 112),Z922,Z922⟩,⟨Z2136,Z6155,Z2136,Z2136⟩,⟨(R u127 Z3063 127),(R Z6862 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4616 u60 60) u102 102),Z7742,(R u65 Z237 65)⟩,⟨(R Z1259 u26 26),(R (R Z5409 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2341,Z6344,Z2341,Z2341⟩,⟨(R u63 Z3272 63),Z7010,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4928 u76 76) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1495 u94 94),(R Z5810 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2531 113),(R Z6504 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3525,Z7159,Z3525,Z3525⟩⟩,⟨⟨Z704,(R (R Z5085 u22 22) u86 86),Z704,Z704⟩,⟨Z1871,(R Z6019 u116 116),Z1871,Z1871⟩,⟨Z2767,(R (R Z6717 u24 24) u88 88),Z2767,Z2767⟩,⟨Z3742,Z7353,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4168,(R Z7620 u116 116),(R u65 Z66 65)⟩,⟨Z970,(R (R (R Z5325 u22 22) u60 60) u86 86),Z970,Z970⟩,⟨Z2154,(R (R Z6180 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u127 Z3162 127),(R (R Z6903 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4704 u60 60),(R Z7812 u116 116),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5599 u102 102),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2358,(R (R Z6372 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3326,Z7045,Z3326,Z3326⟩⟩,⟨⟨(R u90 Z504 90),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5848 u60 60) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6559 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3613,(R (R (R Z7212 u24 24) u88 88) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5163 u60 60) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1929,Z6052,Z1929,Z1929⟩,⟨(R u127 Z2834 127),Z6744,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3771,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4278 u22 22) u86 86) u102 102),Z7676,(R u65 Z127 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R (R Z5361 u22 22) u60 60) u86 86),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u44 Z2197 44),Z6219,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3217,(R (R Z6949 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4752 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,(R Z5718 u102 102),Z1382,Z1382⟩,⟨Z2393,(R Z6408 u94 94),Z2393,Z2393⟩,⟨Z3397,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5010 u60 60) u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5954,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z6595,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3645,Z7248,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5197 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1998 u40 40),(R Z6091 u116 116),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 Z2888 104),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3830,(R (R (R Z7511 u24 24) u88 88) u122 122),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3976 u76 76),(R (R (R Z7538 u24 24) u88 88) u122 122),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5266 u60 60),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,(R Z6128 u94 94),Z2107,Z2107⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z6835 u94 94),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4464 u60 60),(R (R Z7711 u94 94) u122 122),(R u100 Z186 100)⟩,⟨(R Z1153 u24 24),(R (R (R Z5395 u22 22) u60 60) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R Z6294 u24 24) u88 88),(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,⟨(R u127 Z3255 127),(R (R Z6989 u94 94) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4900 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1433 90),(R Z5752 u60 60),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2515 49),Z6460,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3489,(R Z7126 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z679,Z5066,Z679,Z679⟩,⟨(R u100 Z1796 100),Z5995,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2732 113),(R Z6672 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3724,(R (R Z7293 u24 24) u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4098 u76 76),(R Z7584 u94 94),(R u1 Z38 1)⟩,⟨Z949,(R Z5299 u112 112),Z949,Z949⟩,⟨(R u44 Z2140 44),Z6162,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6878 u116 116),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z247,(R Z4636 u112 112),Z7757,Z247⟩,⟨(R u90 Z1265 90),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2345,(R (R Z6352 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u127 Z3292 127),(R Z7015 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z460,(R (R Z4935 u60 60) u76 76),Z460,Z460⟩,⟨Z1503,(R (R Z5816 u60 60) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R Z6527 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3557,(R Z7170 u116 116),Z3557,Z3557⟩⟩,⟨⟨Z712,(R Z5134 u112 112),Z712,Z712⟩,⟨Z1885,(R Z6028 u122 122),Z1885,Z1885⟩,⟨Z2781,Z6722,Z2781,Z2781⟩,⟨Z3749,(R (R Z7402 u24 24) u88 88),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4189 u22 22) u86 86),(R Z7629 u122 122),(R u65 Z70 65)⟩,⟨Z978,(R (R Z5345 u22 22) u86 86),Z978,Z978⟩,⟨Z2169,Z6188,Z2169,Z2169⟩,⟨(R u127 Z3166 127),Z6909,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4718 u112 112),(R Z7839 u122 122),(R u15 Z305 15)⟩,⟨Z1355,(R (R Z5648 u60 60) u112 112),Z1355,Z1355⟩,⟨Z2362,(R (R Z6387 u24 24) u88 88),Z2362,Z2362⟩,⟨Z3341,Z7058,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z518 15),(R Z4960 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1630 u24 24),(R Z5855 u60 60),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2551 49),(R Z6568 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3617,Z7219,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z746 79),(R Z5176 u60 60),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1933,Z6064,Z1933,Z1933⟩,⟨(R u127 Z2846 127),(R (R Z6750 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3794,(R (R Z7497 u24 24) u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4286 u22 22) u86 86),(R (R Z7686 u116 116) u122 122),Z139⟩,⟨Z1037,(R (R Z5366 u22 22) u86 86),Z1037,Z1037⟩,⟨Z2230,Z6226,Z2230,Z2230⟩,⟨(R Z3227 u94 94),(R (R Z6955 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z353,(R (R Z4787 u22 22) u86 86),Z353,Z353⟩,⟨Z1390,Z5726,Z1390,Z1390⟩,⟨(R (R Z2398 u102 102) u112 112),Z6418,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3413,(R (R Z7089 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,Z5960,Z1712,Z1712⟩,⟨(R Z2645 u116 116),Z6607,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3661,Z7255,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5202 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2006 104),Z6102,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2914 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3843,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4044 u60 60),(R (R (R Z7545 u24 24) u88 88) u122 122),(R u65 Z24 65)⟩,⟨(R Z887 u22 22),(R Z5280 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2113,Z6135,Z2113,Z2113⟩,⟨(R u127 Z3045 127),Z6840,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4508 u60 60),(R Z7728 u94 94),(R u1 Z211 1)⟩,⟨Z1174,(R (R Z5400 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2317,(R Z6308 u94 94),Z2317,Z2317⟩,⟨(R u127 Z3259 127),Z6995,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4912 u76 76) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,(R Z5797 u102 102),Z1447,Z1447⟩,⟨(R u49 Z2522 49),Z6478,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3496,Z7133,Z3496,Z3496⟩⟩,⟨⟨Z689,(R (R Z5073 u22 22) u86 86),Z689,Z689⟩,⟨(R u100 Z1800 100),Z6000,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2743 113),Z6696,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3730,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4112 u76 76),Z7599,(R u1 Z42 1)⟩,⟨Z953,Z5306,Z953,Z953⟩,⟨Z2146,(R Z6168 u122 122),Z2146,Z2146⟩,⟨Z3124,Z6886,Z3124,Z3124⟩⟩,⟨⟨(R Z270 u22 22),(R Z4668 u60 60),(R Z7766 u116 116),(R Z270 u22 22)⟩,⟨Z1287,(R Z5455 u102 102),Z1287,Z1287⟩,⟨Z2350,(R (R (R Z6359 u24 24) u88 88) u94 94),Z2350,Z2350⟩,⟨(R u127 Z3299 127),Z7032,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5826 u60 60),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2539 113),Z6536,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3575,(R (R Z7202 u24 24) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R Z720 u94 94),(R Z5144 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1896,Z6035,Z1896,Z1896⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6728 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3760,(R (R (R Z7410 u24 24) u88 88) u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4202,Z7644,(R u1 Z91 1)⟩,⟨Z985,(R (R (R Z5350 u22 22) u60 60) u86 86),Z985,Z985⟩,⟨(R (R Z2185 u108 108) u122 122),Z6198,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3184,Z6915,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z318 15),(R Z4732 u60 60),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1366,(R Z5689 u112 112),Z1366,Z1366⟩,⟨Z2366,(R (R (R Z6392 u24 24) u88 88) u116 116),Z2366,Z2366⟩,⟨Z3357,Z7073,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z550 79),(R Z4996 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1655 u94 94),(R Z5862 u60 60),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2593 u116 116) u122 122),Z6578,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3632,(R Z7226 u122 122),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z750 79),Z5186,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1943,Z6070,Z1943,Z1943⟩,⟨(R u127 Z2852 127),(R (R Z6765 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3810,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4298 u22 22) u86 86) u112 112),(R Z7691 u94 94),Z158⟩,⟨Z1063,(R (R Z5370 u22 22) u86 86),Z1063,Z1063⟩,⟨(R Z2237 u108 108),(R Z6232 u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3234 63),Z6961,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4792 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1399,Z5735,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6428,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3434,(R (R (R Z7094 u24 24) u88 88) u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z645 79),(R Z5036 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1736 u36 36),Z5970,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2670 u36 36),(R Z6619 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3679,(R Z7264 u122 122),Z3679,Z3679⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5206 u22 22) u60 60) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2029,Z6110,Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3849,(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R (R Z7529 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5251,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z6116 u24 24) u88 88),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u113 Z2958 113),Z6814,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z167 u36 36),(R (R Z4310 u22 22) u86 86),(R Z7697 u94 94),(R Z167 u36 36)⟩,⟨(R Z1071 u86 86),(R (R (R Z5384 u22 22) u86 86) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2246 44),Z6256,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3248 127),(R Z6979 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4836 u60 60),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1421 90),(R Z5741 u60 60),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6444,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3458,Z7103,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5052 u60 60) u76 76) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,Z5980,Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R Z6662 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3688,Z7281,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4064 u76 76),(R (R (R Z7561 u24 24) u88 88) u116 116),(R u65 Z29 65)⟩,⟨(R u90 Z910 90),(R Z5288 u112 112),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2133,Z6146,Z2133,Z2133⟩,⟨(R u127 Z3057 127),(R Z6855 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4600 u102 102),Z7737,(R u65 Z227 65)⟩,⟨Z1181,(R (R (R Z5406 u22 22) u60 60) u86 86),Z1181,Z1181⟩,⟨Z2328,Z6326,Z2328,Z2328⟩,⟨(R u63 Z3266 63),Z7001,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4920 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1490,(R (R Z5805 u60 60) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R Z6497 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3521,Z7148,Z3521,Z3521⟩⟩,⟨⟨Z695,(R (R Z5081 u22 22) u86 86),Z695,Z695⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6015,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2755,(R Z6712 u122 122),Z2755,Z2755⟩,⟨Z3738,(R (R Z7318 u24 24) u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4126 u22 22) u86 86),(R Z7609 u116 116),(R u65 Z63 65)⟩,⟨Z966,(R (R Z5319 u22 22) u86 86),Z966,Z966⟩,⟨(R u44 Z2151 44),(R (R Z6177 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3152 127),Z6893,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4688 u60 60),(R Z7791 u116 116),(R Z295 u102 102)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5492 u60 60),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2355,(R (R Z6366 u24 24) u88 88),Z2355,Z2355⟩,⟨Z3320,(R (R Z7039 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u90 Z495 90),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5843 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6555,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3595,(R (R Z7207 u24 24) u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z732 15),(R Z5159 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),(R (R Z6048 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6737 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3765,(R Z7485 u122 122),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4266 u22 22) u86 86),Z7658,(R u65 Z117 65)⟩,⟨Z1004,(R (R Z5356 u22 22) u86 86),Z1004,Z1004⟩,⟨(R u44 Z2191 44),Z6210,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3200,(R (R Z6946 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z335 79),(R Z4740 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1375,(R (R Z5703 u60 60) u112 112),Z1375,Z1375⟩,⟨Z2380,(R (R (R Z6400 u24 24) u88 88) u122 122),Z2380,Z2380⟩,⟨Z3380,Z7080,Z3380,Z3380⟩⟩,⟨⟨(R Z562 u76 76),(R Z5006 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5871 u60 60) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6590 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3641,(R Z7244 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5193 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,Z6087,Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6792 u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3823,(R (R Z7508 u24 24) u88 88),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R (R Z7535 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5261,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2096,Z6120,Z2096,Z2096⟩,⟨(R (R Z2988 u26 26) u60 60),(R Z6826 u116 116),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨Z179,(R Z4356 u112 112),(R Z7708 u94 94),Z179⟩,⟨Z1129,(R (R (R (R Z5388 u22 22) u60 60) u86 86) u102 102),Z1129,Z1129⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6280,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3252 127),(R Z6983 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4883,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1427,(R Z5749 u112 112),Z1427,Z1427⟩,⟨(R u49 Z2511 49),Z6456,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3465,(R Z7115 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z669,Z5061,Z669,Z669⟩,⟨(R Z1788 u36 36),Z5991,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),Z6668,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3704,(R Z7290 u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4088 u76 76) u102 102),(R (R (R (R Z7565 u24 24) u88 88) u116 116) u122 122),Z35⟩,⟨Z940,Z5295,Z940,Z940⟩,⟨(R u44 Z2137 44),Z6156,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3068,Z6870,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z238 65),(R Z4618 u102 102),(R Z7745 u116 116),(R u65 Z238 65)⟩,⟨(R Z1260 u26 26),(R (R (R Z5410 u22 22) u60 60) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2342,(R Z6346 u122 122),Z2342,Z2342⟩,⟨(R u63 Z3273 63),Z7012,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4930 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1496 u94 94),(R (R (R Z5812 u60 60) u102 102) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6512 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3536,(R Z7160 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z706,(R (R (R Z5086 u22 22) u60 60) u86 86),Z706,Z706⟩,⟨Z1873,Z6022,Z1873,Z1873⟩,⟨Z2774,Z6719,Z2774,Z2774⟩,⟨Z3745,(R (R Z7399 u24 24) u88 88),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4176 u112 112),Z7621,(R u65 Z67 65)⟩,⟨Z972,(R (R Z5326 u22 22) u86 86),Z972,Z972⟩,⟨Z2155,Z6182,Z2155,Z2155⟩,⟨(R u127 Z3163 127),(R Z6906 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4706,(R Z7815 u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5606 u60 60),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2359,(R (R Z6378 u24 24) u88 88),Z2359,Z2359⟩,⟨Z3327,(R Z7050 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u90 Z505 90),(R (R (R (R Z4950 u22 22) u60 60) u76 76) u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5849 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),Z6563,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3614,(R (R Z7213 u24 24) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z743 79),(R Z5164 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1930,(R Z6059 u94 94),Z1930,Z1930⟩,⟨(R u127 Z2837 127),(R Z6745 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3773,(R (R Z7491 u24 24) u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z7677 u122 122),(R u65 Z128 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5362 u22 22) u86 86),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u44 Z2198 44),Z6220,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3224 u122 122),(R (R Z6950 u24 24) u88 88),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4759 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1383,(R (R Z5723 u60 60) u102 102),Z1383,Z1383⟩,⟨(R (R Z2395 u102 102) u112 112),Z6412,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3399,(R (R Z7085 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u44 Z585 44),(R Z5011 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5955,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6596,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3647,Z7249,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5199 u22 22) u86 86) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2001 u40 40),Z6095,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2899 104),(R (R Z6796 u24 24) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3831,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3986 u22 22) u86 86),(R (R Z7542 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z864,Z5267,Z864,Z864⟩,⟨Z2108,Z6131,Z2108,Z2108⟩,⟨Z3018,(R (R Z6836 u94 94) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z188 u76 76),Z4466,(R (R Z7720 u94 94) u116 116),(R Z188 u76 76)⟩,⟨(R Z1154 u24 24),(R (R Z5396 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2295,(R (R Z6296 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3256 127),(R (R Z6991 u94 94) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1435 90),(R Z5789 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2518 49),Z6462,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3491,(R (R Z7127 u94 94) u122 122),Z3491,Z3491⟩⟩,⟨⟨Z682,Z5068,Z682,Z682⟩,⟨(R u100 Z1797 100),Z5996,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2733 113),(R Z6691 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3725,(R Z7296 u94 94),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4100 u76 76),(R Z7586 u94 94),(R u1 Z39 1)⟩,⟨Z950,(R Z5301 u60 60),Z950,Z950⟩,⟨Z2143,Z6163,Z2143,Z2143⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6879,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z249,(R Z4644 u60 60),(R Z7758 u122 122),Z249⟩,⟨(R u90 Z1267 90),(R (R (R Z5415 u22 22) u60 60) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2347,(R (R Z6354 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3294 127),(R Z7024 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4936 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1504,(R Z5819 u112 112),Z1504,Z1504⟩,⟨(R u113 Z2536 113),(R Z6528 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3559,(R (R Z7174 u24 24) u88 88),Z3559,Z3559⟩⟩,⟨⟨Z715,(R Z5136 u60 60),Z715,Z715⟩,⟨Z1892,Z6030,Z1892,Z1892⟩,⟨Z2790,Z6723,Z2790,Z2790⟩,⟨Z3756,(R (R Z7407 u24 24) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4190 u22 22) u86 86),(R Z7630 u116 116),(R u65 Z71 65)⟩,⟨Z979,(R (R Z5346 u22 22) u86 86),Z979,Z979⟩,⟨Z2171,Z6194,Z2171,Z2171⟩,⟨Z3175,Z6911,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z308 15),(R Z4720 u112 112),(R Z7849 u116 116),(R u15 Z308 15)⟩,⟨Z1356,(R Z5659 u112 112),Z1356,Z1356⟩,⟨Z2363,(R (R Z6388 u24 24) u88 88),Z2363,Z2363⟩,⟨Z3351,(R (R Z7068 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4964 u60 60) u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1631 u24 24),Z5856,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2573 113),Z6570,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3618,Z7221,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z747 79),Z5177,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1934,Z6066,Z1934,Z1934⟩,⟨(R u127 Z2847 127),Z6751,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3797,(R (R (R Z7498 u24 24) u88 88) u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4290 u22 22) u86 86),(R Z7687 u122 122),Z141⟩,⟨(R Z1045 u22 22),(R (R Z5367 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2231,Z6227,Z2231,Z2231⟩,⟨(R (R Z3228 u94 94) u122 122),(R (R (R Z6956 u24 24) u88 88) u116 116),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨Z354,(R (R Z4788 u22 22) u86 86),Z354,Z354⟩,⟨Z1392,(R Z5730 u60 60),Z1392,Z1392⟩,⟨(R (R Z2400 u102 102) u112 112),Z6425,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3417,(R (R Z7091 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5027 u60 60) u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1733 u36 36),Z5962,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2654,Z6608,Z2654,Z2654⟩,⟨Z3665,Z7257,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5203 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2007 104),Z6103,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2917 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3845,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4052 u76 76),(R (R Z7553 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R Z888 u26 26),(R (R Z5281 u102 102) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2115,Z6136,Z2115,Z2115⟩,⟨(R u127 Z3049 127),Z6842,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4530,(R (R Z7729 u94 94) u122 122),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),(R (R (R Z5401 u22 22) u60 60) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2318,Z6312,Z2318,Z2318⟩,⟨(R u127 Z3260 127),Z6997,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z429,(R Z4913 u76 76),Z429,Z429⟩,⟨Z1452,(R (R Z5798 u102 102) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2524 49),(R Z6482 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z7134 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z690,(R (R Z5075 u22 22) u86 86),Z690,Z690⟩,⟨(R u100 Z1801 100),Z6006,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2744 113),(R Z6700 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3732,(R (R Z7310 u24 24) u88 88),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4114 u60 60) u76 76),Z7601,(R u1 Z43 1)⟩,⟨Z960,(R (R Z5308 u60 60) u112 112),Z960,Z960⟩,⟨(R u44 Z2147 44),Z6171,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3127 63),(R (R Z6887 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z272 u22 22),Z4676,(R (R Z7767 u116 116) u122 122),(R Z272 u22 22)⟩,⟨(R u90 Z1316 90),(R Z5462 u60 60),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2351,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2351,Z2351⟩,⟨(R Z3316 u112 112),(R Z7034 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4941 u22 22) u76 76) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1553,(R Z5828 u112 112),Z1553,Z1553⟩,⟨(R u113 Z2540 113),Z6539,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3578,(R (R Z7203 u24 24) u88 88),Z3578,Z3578⟩⟩,⟨⟨(R Z721 u94 94),(R Z5146 u60 60),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1897,Z6040,Z1897,Z1897⟩,⟨(R (R Z2803 u86 86) u102 102),Z6729,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3761,Z7421,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4248 u60 60),Z7646,(R u1 Z92 1)⟩,⟨Z986,(R (R Z5351 u22 22) u86 86),Z986,Z986⟩,⟨(R (R Z2186 u108 108) u122 122),Z6199,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3194,(R Z6916 u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z320 15),(R Z4733 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1367,(R Z5691 u60 60),Z1367,Z1367⟩,⟨Z2367,(R (R Z6394 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3359,Z7074,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5000 u60 60) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5864 u60 60) u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2594,Z6579,Z2594,Z2594⟩,⟨Z3633,Z7236,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5188 u60 60) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1944,Z6071,Z1944,Z1944⟩,⟨Z2855,(R (R Z6779 u24 24) u88 88),Z2855,Z2855⟩,⟨Z3813,(R (R Z7502 u24 24) u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4300 u22 22) u86 86) u112 112),(R Z7693 u94 94),(R Z163 u36 36)⟩,⟨Z1064,(R (R (R Z5371 u22 22) u60 60) u86 86),Z1064,Z1064⟩,⟨(R Z2238 u108 108),(R (R Z6238 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3236 63),(R Z6968 u116 116),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4793 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1400,(R Z5736 u60 60),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6434,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3451,Z7097,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5040 u60 60) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1737,(R (R Z5974 u24 24) u88 88),Z1737,Z1737⟩,⟨(R (R Z2671 u36 36) u60 60),Z6622,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3680,Z7266,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5207 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6111,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u113 Z2952 113),(R Z6807 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3854,(R (R Z7522 u24 24) u88 88),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30382 ok30382)
