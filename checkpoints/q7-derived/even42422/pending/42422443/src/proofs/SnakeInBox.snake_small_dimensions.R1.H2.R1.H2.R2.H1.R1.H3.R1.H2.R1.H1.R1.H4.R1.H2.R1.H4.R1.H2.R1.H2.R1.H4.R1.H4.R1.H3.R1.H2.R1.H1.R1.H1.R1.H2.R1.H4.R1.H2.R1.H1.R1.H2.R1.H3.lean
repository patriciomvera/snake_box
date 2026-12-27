import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s28522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369915805720) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 9298023796645367906344) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995625029) (lf 1004400584578973734) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950943288) (lf 846767993437601828) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1155085) (lf 954842291477086224) (lf 1155085) (lf 1155085)) (node (lf 26941189333009) (lf 119859653066816) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241869853) (lf 101161445654584) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 909818389160558630) (lf 2105583) (lf 2105583))) (node (node (lf 10182981046451145187332) (lf 819747494782369816) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 33539064487979) (lf 9150666041026793046100) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274567) (lf 990907379560972370) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 101159767932984) (lf 3260709) (lf 3260709))) (node (node (lf 8117288054694580748428) (lf 756690505747988508) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 1004396185324437524) (lf 1728707) (lf 1728707)) (node (lf 13577380161132188991536) (lf 8707709956493916209164) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3178841))) (node (node (node (lf 1335435) (lf 89620667432988) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 9298275998224501112872) (lf 57727649128485) (lf 57727649128485)) (node (lf 134704470319253) (lf 1098983323579875366) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599019) (lf 6979715108) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154255887) (lf 7822203192758487072784) (lf 3154255887) (lf 3154255887)) (node (lf 11289920815357025861650) (lf 14362083414) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 139103053717661) (lf 12818366532) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067569) (lf 97861098684464) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159239) (lf 1135002771930857496) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 12818571332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315742763) (lf 129755190755432) (lf 7315742763) (lf 7315742763)) (node (lf 3211569) (lf 9003074058645175894072) (lf 3211569) (lf 3211569))) (node (node (lf 1564827) (lf 138548935098396) (lf 1564827) (lf 1564827)) (node (lf 1053962173196812426) (lf 945837291984273428) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880275) (lf 81370840072212) (lf 16577880275) (lf 16577880275)) (lf 3539297))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (node (lf 15772115115) (lf 9298023799943902789678) (lf 15772115115) (lf 15772115115)) (node (lf 5839167513) (lf 4563918896) (lf 5839167513) (lf 5839167513)) (node (lf 114852675792889672658288700) (lf 103361072824356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1225005488064806924) (lf 138548129792016) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 101717107957927) (lf 9298023804341949300790) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 129749620613188) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 1098981670956531760) (lf 3162371) (lf 3162371))) (node (node (lf 12550627475) (lf 1116992771199516696) (lf 12550627475) (lf 12550627475)) (node (lf 12953559197) (lf 860288693293219852) (lf 12953559197) (lf 12953559197)) (node (lf 8389533805) (lf 846753699786424332) (lf 8389533805) (lf 8389533805)) (node (lf 3350935) (lf 990902974870536260) (lf 3350935) (lf 3350935))) (node (node (lf 4362346513) (lf 1116978477548699676) (lf 4362346513) (lf 4362346513)) (node (lf 12322920488879339945998) (lf 122606955348004) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028083) (lf 828743699994705940) (lf 139104933028083) (lf 139104933028083)) (lf 3482023))) (node (node (node (lf 1138699) (lf 105564055797824) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 116560447045686) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510733439131) (lf 129757338239024) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345131228) (lf 765703200681836582) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161191059) (lf 1080943082923098128) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 1135012667535917120) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990819) (lf 129757338239046) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 1062964968028782640) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186389) (lf 117654187327512) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288241712) (lf 990868890211549196) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16175194347) (lf 990868890009862156) (lf 16175194347) (lf 16175194347)) (node (lf 3260743) (lf 1062960569982451786) (lf 3260743) (lf 3260743))) (node (node (lf 10773348921001831055364) (lf 117659019165736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410953392339) (lf 122609103093796) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130803) (lf 1098959680724041748) (lf 16712130803) (lf 16712130803)) (lf 3473789)))) (node (node (node (node (lf 155655) (lf 105564055535640) (lf 155655) (lf 155655)) (node (lf 8486322024707362447522) (lf 9150539916047970631720) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6241820741) (lf 122606687125542) (lf 6241820741) (lf 6241820741)) (node (lf 1153058410315284664) (lf 91266444738596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1946296333) (lf 1116971880478343184) (lf 1946296333) (lf 1946296333)) (node (lf 62125695688721) (lf 138551351017536) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332555767837) (lf 1004418177973239864) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 1098969576328708134) (lf 2056431) (lf 2056431))) (node (node (lf 954848892909928580) (lf 92365419511832) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 67623924949035) (lf 1080981565830070358) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911015) (lf 122609640210514) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 101162049634360) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615890572) (lf 7822203199355556839452) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736550504384708614) (lf 1004400583371014164) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990771) (lf 1062926485121695756) (lf 1990771) (lf 1990771)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 864783498371137576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 116559910174766) (lf 12416524455) (lf 12416524455)) (node (lf 134154714497172) (lf 105014769516586) (lf 134154714497172) (lf 134154714497172)) (node (lf 16846315707) (lf 97861098684452) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956871) (lf 9150368766067990708240) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620322978) (lf 14630518874) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138553297895580) (lf 111057050353732) (lf 138553297895580) (lf 138553297895580)) (node (lf 8658034785) (lf 846777889042399280) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214797333) (lf 13825064984) (lf 2214797333) (lf 2214797333)) (node (lf 68723839311931) (lf 666609717040283660) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906726091) (lf 134155384815720) (lf 15906726091) (lf 15906726091)) (node (lf 3195187) (lf 103361072889916) (lf 3195187) (lf 3195187))) (node (node (lf 1826967) (lf 7822257242551085383708) (lf 1826967) (lf 1826967)) (node (lf 5033730061) (lf 1004423673115541524) (lf 5033730061) (lf 5033730061)) (node (lf 16309182643) (lf 747678906701889556) (lf 16309182643) (lf 16309182643)) (lf 3342691))) (node (node (node (lf 1237127) (lf 14631067738) (lf 1237127) (lf 1237127)) (node (lf 12684976269) (lf 8855392014166615818286) (lf 12684976269) (lf 12684976269)) (node (lf 8120967253) (lf 12818366512) (lf 8120967253) (lf 8120967253)) (node (lf 139105067245757) (lf 115454224400420) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 9731956877) (lf 7896071233846752313360) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669463) (lf 9298113878533520130106) (lf 135802102669463) (lf 135802102669463)) (node (lf 106994141370981130044981282) (lf 134155384815684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 120952453627952) (lf 3285391) (lf 3285391))) (node (node (lf 14698373275) (lf 105559559241752) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898730652) (lf 76972189843468) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16980484331) (lf 990868890009763852) (lf 16980484331) (lf 16980484331)) (node (lf 3473729) (lf 115455700910148) (lf 3473729) (lf 3473729))) (node (node (lf 12953329821) (lf 95668786282536) (lf 12953329821) (lf 12953329821)) (node (lf 1071978770998050958) (lf 105015306240036) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028053) (lf 9002839851673342902292) (lf 139104933028053) (lf 139104933028053)) (lf 3178869))) (node (node (node (lf 2885902347) (lf 963886879429279828) (lf 2885902347) (lf 2885902347)) (node (lf 91276186993368266130636814) (lf 136351656640566) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 138003407855819) (lf 97862910771250) (lf 138003407855819) (lf 138003407855819)) (node (lf 9335178535360133824700) (lf 91264163119142) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14161240211) (lf 756690501989793816) (lf 14161240211) (lf 14161240211)) (node (lf 66524279021593) (lf 954876377143345230) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852597349) (lf 990902981514461258) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 1098999263142838320) (lf 3424537) (lf 3424537))) (node (node (lf 121508719730843) (lf 119853210615832) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557171361) (lf 122604942589964) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943823) (lf 801717706465624076) (lf 16040943823) (lf 16040943823)) (node (lf 3195211) (lf 1098999263142936668) (lf 3195211) (lf 3195211))) (node (node (lf 30239724216359) (lf 136350717116456) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410819158163) (lf 120959097602084) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880279) (lf 9002920916466635718676) (lf 16577880279) (lf 16577880279)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 10939531288) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 9150548923247225389096) (lf 1384489) (lf 1384489)) (node (lf 5704818709) (lf 945860936248999974) (lf 5704818709) (lf 5704818709)) (node (lf 140754200461496) (lf 97859890708516) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10537246859) (lf 92368640737296) (lf 10537246859) (lf 10537246859)) (node (lf 62126769446929) (lf 136353267253326) (lf 62126769446929) (lf 62126769446929)) (node (lf 8389369941) (lf 1098983324787834936) (lf 8389369941) (lf 8389369941)) (node (lf 2023647) (lf 93465468076074) (lf 2023647) (lf 2023647))) (node (node (lf 116558702747780) (lf 11677319192) (lf 116558702747780) (lf 116558702747780)) (node (lf 103916399648939) (lf 9298276023513268551766) (lf 103916399648939) (lf 103916399648939)) (node (lf 13282196226605860044900) (lf 1098993765584724050) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 8707773031077955321912) (lf 3162411) (lf 3162411))) (node (node (lf 86441664369572614215221262) (lf 102265050841116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7181295691) (lf 81370236354580) (lf 7181295691) (lf 7181295691)) (node (lf 7986896947) (lf 8707854071681992327180) (lf 7986896947) (lf 7986896947)) (lf 3342685))) (node (node (node (lf 4630618117) (lf 11677319203) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 131953073193006) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839151175) (lf 122606955577386) (lf 5839151175) (lf 5839151175)) (node (lf 9298289549712696230074) (lf 101159767834660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706443) (lf 105562780467216) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 16107044960) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 122609640030276) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 945857082320945200) (lf 8657838145) (lf 8657838145))) (node (node (lf 3959660571) (lf 786456) (lf 3959660571) (lf 3959660571)) (node (lf 1423205656064114716) (lf 122604942032908) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16846250187) (lf 666609715228344332) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 945859282820808764) (lf 3326259) (lf 3326259))) (node (node (lf 1318945) (lf 927827291588378652) (lf 1318945) (lf 1318945)) (node (lf 7315628101) (lf 1062954525352886292) (lf 7315628101) (lf 7315628101)) (node (lf 68727329415253) (lf 846758097833033748) (lf 68727329415253) (lf 68727329415253)) (lf 3260777))) (node (node (node (lf 11342585991) (lf 16643981347) (lf 11342585991) (lf 11342585991)) (node (lf 12617859212) (lf 1080959575597514798) (lf 12617859212) (lf 12617859212)) (node (lf 1549304248956272724) (lf 122609103093808) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 141304224719069) (lf 134148203773988) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319057) (lf 9298023783451228373008) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651826838) (lf 9150539929242110165056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876131) (lf 122609640030278) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 111055641034800) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 113256140750872) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 122604942311436) (lf 516151) (lf 516151)) (node (lf 16980484325) (lf 6789149493632830849036) (lf 16980484325) (lf 16980484325)) (node (lf 3178821) (lf 1098999263142838340) (lf 3178821) (lf 3178821))) (node (node (lf 319523) (lf 783718700582027304) (lf 319523) (lf 319523)) (node (lf 1974417) (lf 105015977410596) (lf 1974417) (lf 1974417)) (node (lf 1135043461982863572) (lf 8707709960891962720276) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3252619))) (node (node (node (lf 11476770955) (lf 119857706958938) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 117660227125306) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675162) (lf 990896933328093234) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 1062940778772693030) (lf 1007735) (lf 1007735))) (node (node (lf 15944596496403) (lf 954848888546885656) (lf 15944596496403) (lf 15944596496403)) (node (lf 136902151184553) (lf 963886874932985940) (lf 136902151184553) (lf 136902151184553)) (node (lf 7315693637) (lf 111057654505546) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 846774591044419634) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638221) (lf 136347495694360) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595545760) (lf 1098983321835044876) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040714415) (lf 7748461250260765179916) (lf 16040714415) (lf 16040714415)) (lf 3359055)) (node (node (lf 88859811084653856798556166) (lf 819747497601056808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929188018558074372242) (lf 14966128676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 990873288862040084) (lf 16577650871) (lf 16577650871)) (lf 837759150552727568)))) (node (node (node (node (lf 1204359) (lf 837759151358033948) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 1080956277062631464) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327672045589) (lf 105014501376038) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 4698013732) (lf 8389615675) (lf 8389615675))) (node (node (lf 702640716170477700) (lf 8855193839290336739344) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284424723) (lf 131955623329876) (lf 32439284424723) (lf 32439284424723)) (node (lf 105181121531399715726983196) (lf 122608163536956) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1827007) (lf 909820588183814186) (lf 1827007) (lf 1827007))) (node (node (lf 5838675991) (lf 963865983540641816) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 1135039055815114848) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282196226605860044840) (lf 122610311299164) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309867) (lf 990893080071340088) (lf 3309867) (lf 3309867))) (node (node (lf 1564833) (lf 119857237147676) (lf 1564833) (lf 1564833)) (node (lf 129207314768011) (lf 909832138022010900) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577896691) (lf 828743699055018004) (lf 16577896691) (lf 16577896691)) (lf 3440993))) (node (node (node (lf 1155205) (lf 12214255651) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 7896071250339426730030) (lf 12550791339) (lf 12550791339)) (node (lf 1108007568553951382) (lf 105015708942384) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366077) (lf 1062950674377408548) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7600842263877932630150) (lf 119856431841296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 138554572243056) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827023) (lf 12818645060) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 1098979471933243440) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361555) (lf 864791188308672536) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472891) (lf 105012756086796) (lf 139101174472891) (lf 139101174472891)) (node (lf 1941613) (lf 747674506507878412) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 111055641034820) (lf 3506491) (lf 3506491))) (node (node (lf 6509830173) (lf 963856088607408156) (lf 6509830173) (lf 6509830173)) (node (lf 1495254456089526340) (lf 1099000914557960212) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 112434676557187077582389332) (lf 81370840170516) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3285391))) (node (node (node (lf 1187973) (lf 16912769148) (lf 1187973) (lf 1187973)) (node (lf 129754989936780) (lf 9298239972726016966702) (lf 129754989936780) (lf 129754989936780)) (node (lf 104576584825608357357961242) (lf 122610311200816) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527069) (lf 1062960569982205988) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5570453523) (lf 963849491537641488) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 9298122889031309770816) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892515) (lf 6980100166) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 111057654333488) (lf 3408145) (lf 3408145))) (node (node (lf 85837127537679366701088780) (lf 116554675683352) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 945860934504169484) (lf 1564855) (lf 1564855)) (node (lf 7584211047) (lf 76970377740300) (lf 7584211047) (lf 7584211047)) (node (lf 3342661) (lf 990902974870536262) (lf 3342661) (lf 3342661))) (node (node (lf 1400995) (lf 102265856147496) (lf 1400995) (lf 1400995)) (node (lf 102157552558725185994768402) (lf 12818366500) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 945837291111743508) (lf 2023543) (lf 2023543)) (lf 3187075))) (node (node (node (lf 11476885643) (lf 756683904919994384) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260750) (lf 138550948364346) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510321755) (lf 1062954527366152242) (lf 6510321755) (lf 6510321755)) (node (lf 909407) (lf 828753597881057318) (lf 909407) (lf 909407))) (node (node (lf 83418980732527781374738436) (lf 1116978477548142616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136351858475176) (lf 981901273442500692) (lf 136351858475176) (lf 136351858475176)) (node (lf 6778560549) (lf 1062972121162809418) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 8707773027779420438578) (lf 3522847) (lf 3522847))) (node (node (lf 121506572181645) (lf 92369446043676) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 81370236092436) (lf 581699) (lf 581699)) (node (lf 13577380161132323242088) (lf 9002839847275296391180) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162451)) (node (node (lf 127005338443943) (lf 7896071247040891846696) (lf 127005338443943) (lf 127005338443943)) (node (lf 6241820755) (lf 134148203995172) (lf 6241820755) (lf 6241820755)) (node (lf 66528306077753) (lf 1098959680724336660) (lf 66528306077753) (lf 66528306077753)) (lf 963859940119330832))))) (node (node (node (node (node (lf 90117) (lf 95668450738200) (lf 90117) (lf 90117)) (node (lf 127005338427527) (lf 7896161319033439420456) (lf 127005338427527) (lf 127005338427527)) (node (lf 64327135158341) (lf 860288695038050342) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 91264028819492) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944059559947) (lf 963849490866044944) (lf 15944059559947) (lf 15944059559947)) (node (lf 62125695688745) (lf 12885688384) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725718605853) (lf 122607895085112) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 91266444984358) (lf 2105567) (lf 2105567))) (node (node (lf 117108525670547) (lf 864783491727163416) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064487963) (lf 981902372954128470) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047274535) (lf 990907373118521426) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 909828284765208632) (lf 3309861) (lf 3309861))) (node (node (lf 8117414157133615939732) (lf 9150341751067296202780) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953940565910645915652) (lf 105013292957716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194349) (lf 909804095509397516) (lf 16175194349) (lf 16175194349)) (lf 3277145))) (node (node (node (lf 1597579) (lf 1134996726765027356) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 100067235512366) (lf 57728185999397) (lf 57728185999397)) (node (lf 134705007206549) (lf 1099000915765919782) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599003) (lf 129749620228132) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301739535) (lf 7895990169053459496976) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 131955757547606) (lf 102816619585683) (lf 102816619585683)) (node (lf 138553297944788) (lf 6375915588) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658067553) (lf 97861232902192) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642887) (lf 12214255640) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 14966128703) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181262891) (lf 129749620686943) (lf 7181262891) (lf 7181262891)) (node (lf 3244337) (lf 103358791188540) (lf 3244337) (lf 3244337))) (node (node (lf 1826971) (lf 7084369465202851627036) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 1004418175557320724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 1098959680723779604) (lf 16577880243) (lf 16577880243)) (lf 3162467))) (node (node (node (lf 4764852231) (lf 14228414548) (lf 4764852231) (lf 4764852231)) (node (lf 15771984011) (lf 927837187193028654) (lf 15771984011) (lf 15771984011)) (node (lf 8120967255) (lf 12818350128) (lf 8120967255) (lf 8120967255)) (node (lf 114852675792889672121417788) (lf 1098981670956531748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10035244966473436872716) (lf 7822239221555506102288) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 101717107957911) (lf 981884780768084022) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 129757338239044) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 4698177584) (lf 3187075) (lf 3187075))) (node (node (lf 14698111123) (lf 1135007169977434136) (lf 14698111123) (lf 14698111123)) (node (lf 16980123837) (lf 1004403881369075724) (lf 16980123837) (lf 16980123837)) (node (lf 13429788193594314408036) (lf 76970377641996) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375425) (lf 111057654333508) (lf 3375425) (lf 3375425))) (node (node (lf 6509830161) (lf 1134992876326617116) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339913230) (lf 12818186276) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641320661) (lf 7748461254658811691028) (lf 136905641320661) (lf 136905641320661)) (lf 3506545))) (node (node (node (lf 2885787659) (lf 1080969474624847936) (lf 2885787659) (lf 2885787659)) (node (lf 61026184060967) (lf 117659958689846) (lf 61026184060967) (lf 61026184060967)) (node (lf 138003542139083) (lf 134153237332016) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345131196) (lf 801731996492890150) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013723795) (lf 1116971880478933008) (lf 12013723795) (lf 12013723795)) (node (lf 35737953443865) (lf 9150666030031676768320) (lf 35737953443865) (lf 35737953443865)) (node (lf 8929278100447367282850) (lf 134153237332038) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 1098993765584617520) (lf 3277077) (lf 3277077))) (node (node (lf 121506572230805) (lf 1080981565829988376) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 1004423672578670604) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194343) (lf 76972793659404) (lf 16175194343) (lf 16175194343)) (node (lf 3293511) (lf 9003002015344788996178) (lf 3293511) (lf 3293511))) (node (node (lf 10773348921001831055364) (lf 119858042454056) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605092925651) (lf 115461539381284) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130791) (lf 8117477200926966628372) (lf 16712130791) (lf 16712130791)) (lf 3506557)))) (node (node (node (node (lf 155659) (lf 116559171977240) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 9298113868637915480104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7852499029) (lf 122606687141926) (lf 7852499029) (lf 7852499029)) (node (lf 1153058410315284664) (lf 1062940778772611108) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9887580933094851559428) (lf 85771570872336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416572945) (lf 117661569302606) (lf 35737416572945) (lf 35737416572945)) (node (lf 8389402717) (lf 105015709335608) (lf 8389402717) (lf 8389402717)) (node (lf 2056415) (lf 909818391173873702) (lf 2056415) (lf 2056415))) (node (node (lf 116558702747794) (lf 1080956277062172696) (lf 116558702747794) (lf 116558702747794)) (node (lf 94905178124558541550665754) (lf 1117010363385905238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781927) (lf 1062964973599031378) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 1062950674377506872) (lf 3326247) (lf 3326247))) (node (node (lf 270351) (lf 783712103512260636) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 860290892853379092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986913395) (lf 8117477196528920117260) (lf 7986913395) (lf 7986913395)) (lf 3490139))) (node (node (node (lf 1089541) (lf 963862690173468712) (lf 1089541) (lf 1089541)) (node (lf 12349415590) (lf 117659421818926) (lf 12349415590) (lf 12349415590)) (node (lf 1098999269653364884) (lf 93464864260138) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846250203) (lf 909824986230177828) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745239183) (lf 9297942718657935556624) (lf 11745239183) (lf 11745239183)) (node (lf 1089971177395601554) (lf 131956025983066) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826911) (lf 122609103093828) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 101159633616944) (lf 8658034753) (lf 8658034753))) (node (node (lf 3825410069) (lf 14227767320) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860061) (lf 1004384090159480844) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726059) (lf 1099008064269221996) (lf 15906726059) (lf 15906726059)) (node (lf 3227955) (lf 1062952873400762428) (lf 3227955) (lf 3227955))) (node (node (lf 1564815) (lf 7822284264148849655836) (lf 1564815) (lf 1564815)) (node (lf 7315628107) (lf 105013293416468) (lf 7315628107) (lf 7315628107)) (node (lf 9224480056519836713138) (lf 765693305077186580) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178857))) (node (node (node (lf 1368199) (lf 1335392) (lf 1368199) (lf 1368199)) (node (lf 15906349227) (lf 963865984212058158) (lf 15906349227) (lf 15906349227)) (node (lf 6510256153) (lf 6375915568) (lf 6510256153) (lf 6510256153)) (node (lf 139105067180253) (lf 120952453627940) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1187983) (lf 864770299735310352) (lf 1187983) (lf 1187983)) (node (lf 135801968418983) (lf 7896161332227578953792) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 122609103093830) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 6979878960) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 1080969471201902616) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 122604942295052) (lf 1564735) (lf 1564735)) (node (lf 139104396091621) (lf 76972793561100) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506497) (lf 1098993765584617540) (lf 3506497) (lf 3506497))) (node (node (lf 12953329809) (lf 7084333443002902364200) (lf 12953329809) (lf 12953329809)) (node (lf 1974479) (lf 122607492284452) (lf 1974479) (lf 1974479)) (node (lf 136905641205973) (lf 846758098370002964) (lf 136905641205973) (lf 136905641205973)) (lf 3277173))) (node (node (node (lf 5033517067) (lf 116559172075604) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122169894) (lf 138550679928886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 138003407855771) (lf 105015306403890) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872510601273245884) (lf 909818389160394790) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14161436819) (lf 783712100156669976) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719529) (lf 963883576398102606) (lf 106115288719529) (lf 106115288719529)) (node (lf 7047258181) (lf 990902975072010314) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 129749620686896) (lf 3375389) (lf 3375389))) (node (node (lf 88521223348365) (lf 1117012562409111576) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197728441) (lf 1062954524816015372) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943791) (lf 8707664920497642422284) (lf 16040943791) (lf 16040943791)) (node (lf 3244363) (lf 1099008059235991656) (lf 3244363) (lf 3244363))) (node (node (lf 30239724199943) (lf 138549740404776) (lf 30239724199943) (lf 30239724199943)) (node (lf 133605361344659) (lf 122610311200804) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 8117513229723985657876) (lf 16577880247) (lf 16577880247)) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 136350381572120) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 9298122875837170237480) (lf 26940786663461) (lf 26940786663461)) (node (lf 7852433429) (lf 1004418176765280294) (lf 7852433429) (lf 7852433429)) (node (lf 2056315) (lf 101158828245028) (lf 2056315) (lf 2056315))) (node (node (lf 86321394720901) (lf 7084306408210998558736) (lf 86321394720901) (lf 86321394720901)) (node (lf 11215908654132681310224) (lf 117661971955796) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241820701) (lf 105015977476156) (lf 6241820701) (lf 6241820701)) (node (lf 2023615) (lf 828755794488393770) (lf 2023615) (lf 2023615))) (node (node (lf 1677910035) (lf 864786790262095896) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648923) (lf 1117012562409160794) (lf 103916399648923) (lf 103916399648923)) (node (lf 108807751488355205487820840) (lf 1099000918718709842) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195179) (lf 8117513249515194957880) (lf 3195179) (lf 3195179))) (node (node (lf 1319067) (lf 105563585773596) (lf 1319067) (lf 1319067)) (node (lf 7181393995) (lf 122605479165972) (lf 7181393995) (lf 7181393995)) (node (lf 8255332403) (lf 1062926485121990668) (lf 8255332403) (lf 8255332403)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 11678277678) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380318601250) (lf 136351119769646) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7986667591) (lf 945860936517435434) (lf 7986667591) (lf 7986667591)) (node (lf 2072701) (lf 909828284765110308) (lf 2072701) (lf 2072701))) (node (node (lf 11745222791) (lf 113259361976336) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 16643981408) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 120959097602116) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 990893079265738800) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107144219) (lf 16107044888) (lf 6107144219) (lf 6107144219)) (node (lf 1423205656265465884) (lf 860278797688422412) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16846250155) (lf 7453151215494289850380) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 990895279094595644) (lf 3424567) (lf 3424567))) (node (node (lf 2214830105) (lf 954848889352650780) (lf 2214830105) (lf 2214830105)) (node (lf 6241689613) (lf 1062930883168428052) (lf 6241689613) (lf 6241689613)) (node (lf 68727597867109) (lf 81368424251412) (lf 68727597867109) (lf 68727597867109)) (lf 3309929))) (node (node (node (lf 1187975) (lf 16644333688) (lf 1187975) (lf 1187975)) (node (lf 15839232170) (lf 1116988373153349678) (lf 15839232170) (lf 15839232170)) (node (lf 1549291054145634328) (lf 115461539381296) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304224719037) (lf 945866977925742628) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1204243) (lf 7896161305839299887120) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 963875879816708160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 120959097602118) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 6979895344) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 1117005965339246616) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 909832137485139980) (lf 516143) (lf 516143)) (node (lf 1135039063399416036) (lf 747674510937079820) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195205) (lf 129749620686916) (lf 3195205) (lf 3195205))) (node (node (lf 352291) (lf 8855220874082240544808) (lf 352291) (lf 352291)) (node (lf 16107815056) (lf 12818350116) (lf 16107815056) (lf 16107815056)) (node (lf 1117027414004498644) (lf 9002857866071852417044) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 3408249))) (node (node (node (lf 13624254603) (lf 136350381572192) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 12483035194) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029609626) (lf 105015306682418) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 1098969576328527910) (lf 1007727) (lf 1007727))) (node (node (lf 15944596496389) (lf 963856087935844376) (lf 15944596496389) (lf 15944596496389)) (node (lf 105565532897448) (lf 8855401042256591503444) (lf 105565532897448) (lf 105565532897448)) (node (lf 7315693605) (lf 122609103339594) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 945853783786160178) (lf 3359007) (lf 3359007))) (node (node (lf 121506840682637) (lf 138546787385368) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231151776) (lf 1098955282677751820) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8855513644349823500462) (lf 8117396131735627300876) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408207)) (node (node (lf 88859811120682653817520134) (lf 9150404808059149271080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206032956583854226) (lf 129755190755364) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9150697582724241866934) (lf 8707854076080038838292) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 864780748316999696)))) (node (node (node (node (lf 1335431) (lf 864780749122306076) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 1116985074618466344) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327135043605) (lf 91266445205542) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255332411) (lf 111055640854564) (lf 8255332411) (lf 8255332411))) (node (node (lf 1171471) (lf 9150341744470226436112) (lf 1171471) (lf 1171471)) (node (lf 63225878470707) (lf 136353669906516) (lf 63225878470707) (lf 63225878470707)) (node (lf 139103053766869) (lf 990896933999181884) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445859000902036996286) (lf 93465468239914) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 95663954444312) (lf 5838921751) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 1135043453861691488) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13282196226605860028456) (lf 1062970465587028060) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326251) (lf 8707854095871248138296) (lf 3326251) (lf 3326251))) (node (node (lf 1826977) (lf 10469769244) (lf 1826977) (lf 1826977)) (node (lf 1053962173398212802) (lf 909808494965243924) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846332147) (lf 846758097832935444) (lf 16846332147) (lf 16846332147)) (lf 3473761))) (node (node (node (lf 1220741) (lf 12214362166) (lf 1220741) (lf 1220741)) (node (lf 11745452171) (lf 864786792409727022) (lf 11745452171) (lf 11745452171)) (node (lf 135254830145686) (lf 101161445556272) (lf 135254830145686) (lf 135254830145686)) (node (lf 68727329235005) (lf 1098979471933243428) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1187857) (lf 9664462864) (lf 1187857) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 138555109113976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12987084341976450695200) (lf 6980100164) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018049) (lf 103358656905264) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361547) (lf 954863182198259736) (lf 10537361547) (lf 10537361547)) (node (lf 12685107357) (lf 122604942131212) (lf 12685107357) (lf 12685107357)) (node (lf 7584194667) (lf 76969035464716) (lf 7584194667) (lf 7584194667)) (node (lf 3522875) (lf 120952453644356) (lf 3522875) (lf 3522875))) (node (node (lf 2214797329) (lf 981870487116922908) (lf 2214797329) (lf 2214797329)) (node (lf 1495254456089526284) (lf 105014500835364) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 13724936103172250681444) (lf 1062930883168043028) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3375473))) (node (node (node (lf 1384581) (lf 954863187500105782) (lf 1384581) (lf 1384581)) (node (lf 15839232140) (lf 102266795671606) (lf 15839232140) (lf 15839232140)) (node (lf 104576584825608357357895706) (lf 12818645040) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664527037) (lf 1062970465587003428) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10134659219) (lf 8855401004873196158992) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 9298140903429819285568) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 14966128710) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 1062960569982206000) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280084) (lf 1080980466318344216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 945832893937762316) (lf 1564847) (lf 1564847)) (node (lf 7584211023) (lf 76970511958028) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 1062970465587003462) (lf 3162439) (lf 3162439))) (node (node (lf 1466531) (lf 105564391079976) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 6375915556) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 990873288056537108) (lf 8121147447) (lf 8121147447)) (lf 3219847))) (node (node (node (lf 13624369291) (lf 783705503086870544) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664227982) (lf 113262583201856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057755) (lf 1062947375842844722) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 8707691956389057855526) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182981046451145187346) (lf 1134992876326060056) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1116998273120780456) (lf 1080980466318442580) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16443613413) (lf 1098989372571549770) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 1062947375842918450) (lf 3178789) (lf 3178789))) (node (node (lf 121508719730837) (lf 7822176177757792567324) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 122605478903828) (lf 614467) (lf 614467)) (node (lf 13577312605488510992432) (lf 846753700323491852) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3195219)) (node (node (lf 100616656707719) (lf 864783493874843688) (lf 100616656707719) (lf 100616656707719)) (node (lf 5704933445) (lf 134155384815652) (lf 5704933445) (lf 5704933445)) (node (lf 8121131065) (lf 9003074038853966594068) (lf 8121131065) (lf 8121131065)) (lf 981874338628845584))))) (node (node (node (node (node (lf 155653) (lf 548888) (lf 155653) (lf 155653)) (node (lf 127005875298439) (lf 954855486422417448) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734814781461) (lf 105014501081126) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283577) (lf 909818389160312868) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944059559941) (lf 79171279847440) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737416622097) (lf 131954281152576) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510321749) (lf 105015709057080) (lf 6510321749) (lf 6510321749)) (node (lf 2105535) (lf 1062940778772856870) (lf 2105535) (lf 2105535))) (node (node (lf 117108525670533) (lf 954855485616750616) (lf 117108525670533) (lf 117108525670533)) (node (lf 67624059232307) (lf 8855419057754612645974) (lf 67624059232307) (lf 67624059232307)) (node (lf 7986798663) (lf 115461539561554) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 945857082321043512) (lf 3326245) (lf 3326245))) (node (node (lf 8117414157133615939724) (lf 9297915703657241051164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504854511682) (lf 122605479002132) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 17248952557) (lf 990868890010025996) (lf 17248952557) (lf 17248952557)) (lf 3359067))) (node (node (node (lf 1335443) (lf 783718705078321192) (lf 1335443) (lf 1335443)) (node (lf 57728186064937) (lf 102266258800686) (lf 57728186064937) (lf 57728186064937)) (node (lf 134155184283858) (lf 105014769352746) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980598971) (lf 134148203610148) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301985295) (lf 783705506442493968) (lf 5301985295) (lf 5301985295)) (node (lf 133603213598867) (lf 136353804124246) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510666338460) (lf 14965850180) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658067521) (lf 97863514603568) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 12482723864) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 12818645087) (lf 1548349) (lf 1548349)) (node (lf 16040960235) (lf 129757338239080) (lf 16040960235) (lf 16040960235)) (node (lf 3326257) (lf 909830483788464188) (lf 3326257) (lf 3326257))) (node (node (lf 1237135) (lf 7822239228152575868956) (lf 1237135) (lf 1237135)) (node (lf 6241738821) (lf 990896931314827284) (lf 6241738821) (lf 6241738821)) (node (lf 16846315731) (lf 747678905225494548) (lf 16846315731) (lf 16846315731)) (lf 3195235))) (node (node (node (lf 4765048839) (lf 14227767363) (lf 4765048839) (lf 4765048839)) (node (lf 129204361715851) (lf 7896161322331974303790) (lf 129204361715851) (lf 129204361715851)) (node (lf 6510272537) (lf 6375899184) (lf 6510272537) (lf 6510272537)) (node (lf 139105067245805) (lf 4698177572) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1225005489071464462) (lf 9150404794865009737744) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 101717107859607) (lf 8043645209526441345082) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 134153237332036) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 111055641018416) (lf 3219847) (lf 3219847))) (node (node (lf 12550627467) (lf 954868679756480536) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 860290892316508172) (lf 139101174472861) (lf 139101174472861)) (node (lf 139104396091627) (lf 909804095509135372) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408193) (lf 1062960569982206020) (lf 3408193) (lf 3408193))) (node (node (lf 6510092321) (lf 9298239962830412316700) (lf 6510092321) (lf 6510092321)) (node (lf 16040714443) (lf 6375735332) (lf 16040714443) (lf 16040714443)) (node (lf 139104664576213) (lf 828743702276407316) (lf 139104664576213) (lf 139104664576213)) (lf 3539313))) (node (node (node (lf 5033271307) (lf 1135012670153392192) (lf 5033271307) (lf 5033271307)) (node (lf 25841409253391) (lf 12214599734) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733373595) (lf 134155384815664) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345000124) (lf 828753594659766310) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161207443) (lf 9150666003643397701648) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 9298239982621621616704) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876069) (lf 134155384815686) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 120953259130928) (lf 3293461) (lf 3293461))) (node (node (lf 103914386186381) (lf 1117010363385823256) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288176160) (lf 105012756545548) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16175194319) (lf 1062926485121531916) (lf 16175194319) (lf 16175194319)) (node (lf 3342663) (lf 1098993765584797778) (lf 3342663) (lf 3342663))) (node (node (lf 1315106069256880132) (lf 11275075624) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 118211795902611) (lf 115455096930340) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130775) (lf 909808495569223700) (lf 16712130775) (lf 16712130775)) (lf 3539325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117658683621400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 963862685677174824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241820693) (lf 909832139229970470) (lf 6241820693) (lf 6241820693)) (node (lf 136905708437688) (lf 1098969576328445988) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86321394720907) (lf 702640713149677584) (lf 86321394720907) (lf 86321394720907)) (node (lf 62126769446953) (lf 119860592590926) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510321693) (lf 101162049855544) (lf 6510321693) (lf 6510321693)) (node (lf 2056383) (lf 1062940778773151782) (lf 2056383) (lf 2056383))) (node (node (lf 116558232961156) (lf 1116985074618007576) (lf 116558232961156) (lf 116558232961156)) (node (lf 94905178124558541550600218) (lf 1135024762163822678) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135255904018598) (lf 1062964968028889170) (lf 135255904018598) (lf 135255904018598)) (node (lf 3375401) (lf 1098979471933341752) (lf 3375401) (lf 3375401))) (node (node (lf 221199) (lf 9297942725255005323292) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 1004406080929234964) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 909804097522712588) (lf 7852679251) (lf 7852679251)) (lf 3539291))) (node (node (node (lf 1409392645) (lf 92369916264488) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 119858445107246) (lf 1400875) (lf 1400875)) (node (lf 134155184283796) (lf 122606955561002) (lf 134155184283796) (lf 134155184283796)) (node (lf 16846250171) (lf 846777889042399268) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892722831) (lf 100065222246416) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376418857106) (lf 136354072559706) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 794719) (lf 115461539381316) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 101159767834672) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330428900450345598996) (lf 14362001432) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723839311901) (lf 105012755988492) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943819) (lf 1099008059235991647) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 1098981670956597308) (lf 3277107) (lf 3277107))) (node (node (lf 1826959) (lf 864776896805077020) (lf 1826959) (lf 1826959)) (node (lf 6241738765) (lf 81370840555540) (lf 6241738765) (lf 6241738765)) (node (lf 2007157) (lf 8707628896098669903892) (lf 2007157) (lf 2007157)) (lf 3211625))) (node (node (node (lf 11208351879) (lf 1597536) (lf 11208351879) (lf 11208351879)) (node (lf 15906201741) (lf 8855401021365870575662) (lf 15906201741) (lf 15906201741)) (node (lf 8120868889) (lf 14965850160) (lf 8120868889) (lf 8120868889)) (node (lf 139105067180221) (lf 6979878948) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1187981) (lf 8855301925681393827856) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925158) (lf 954868680561950784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 115461539381318) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 129749620391984) (lf 3326211) (lf 3326211))) (node (node (lf 33537051025421) (lf 1116998268757737496) (lf 33537051025421) (lf 33537051025421)) (node (lf 532543) (lf 105012756267020) (lf 532543) (lf 532543)) (node (lf 16175177957) (lf 1062926485121433612) (lf 16175177957) (lf 16175177957)) (node (lf 3522881) (lf 120953259130948) (lf 3522881) (lf 3522881))) (node (node (lf 105563922071696) (lf 7822203205952626606120) (lf 105563922071696) (lf 105563922071696)) (node (lf 1695889) (lf 105015708942372) (lf 1695889) (lf 1695889)) (node (lf 139104664461525) (lf 846758098504220692) (lf 139104664461525) (lf 139104664461525)) (lf 3309941))) (node (node (node (lf 9597722763) (lf 117658683703382) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 105565599039546) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956933029675210) (lf 122607492448306) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 990883183661023270) (lf 1056879) (lf 1056879))) (node (node (lf 7748434236364146507923) (lf 10469212184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 981897974907617358) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047258149) (lf 1004423676739420234) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 134148204068912) (lf 3391773) (lf 3391773))) (node (node (lf 103914654638229) (lf 1135026961187029016) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305118368) (lf 1062926485121916940) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911055) (lf 828739301813977100) (lf 16040911055) (lf 16040911055)) (lf 3391821)) (node (node (lf 56628540203047) (lf 7084369471799921393704) (lf 56628540203047) (lf 56628540203047)) (node (lf 8929206034056162730178) (lf 12818645028) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 945837292588253204) (lf 16577781975) (lf 16577781975)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 136352529055768) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 981877084186689576) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327672045637) (lf 990896932522786854) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615731) (lf 103358119936036) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537279629) (lf 7822176171160722800656) (lf 10537279629) (lf 10537279629)) (node (lf 11216124835161333678120) (lf 119860995244116) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 68725718556701) (lf 103360468910140) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 8707691958588081111082) (lf 1958111) (lf 1958111))) (node (node (lf 1677910023) (lf 927837185984806936) (lf 1677910023) (lf 1677910023)) (node (lf 138001394393267) (lf 1135026961187078234) (lf 138001394393267) (lf 138001394393267)) (node (lf 13282160193960349040680) (lf 120959097700444) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244331) (lf 8707809059874974351416) (lf 3244331) (lf 3244331))) (node (node (lf 1319063) (lf 116558702215196) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 81370236370964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 747678904554389524) (lf 7718199347) (lf 7718199347)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 11677491246) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 138550143057966) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135254830145746) (lf 105014769811498) (lf 135254830145746) (lf 135254830145746)) (node (lf 70926889558125) (lf 990893079265738788) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892706439) (lf 116557896908816) (lf 13892706439) (lf 13892706439)) (node (lf 65424767508531) (lf 16912449632) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827035) (lf 120952655151172) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 101162049536048) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959644171) (lf 16643981336) (lf 3959644171) (lf 3959644171)) (node (lf 12953559227) (lf 1004393985764278284) (lf 12953559227) (lf 12953559227)) (node (lf 15772246187) (lf 8707529812508821061644) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 1062952873401057340) (lf 3506487) (lf 3506487))) (node (node (lf 2214830097) (lf 8855392004271011168284) (lf 2214830097) (lf 2214830097)) (node (lf 7315431437) (lf 1062972117538930708) (lf 7315431437) (lf 7315431437)) (node (lf 68727597867093) (lf 909808493555744788) (lf 68727597867093) (lf 68727597867093)) (lf 3342697))) (node (node (node (lf 1384583) (lf 16643981379) (lf 1384583) (lf 1384583)) (node (lf 15839084684) (lf 1135002771931267118) (lf 15839084684) (lf 15839084684)) (node (lf 1794139) (lf 122609640030256) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 990902974870536228) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3422724115) (lf 954842292282884112) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 8855401031261475225664) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 120952655151174) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 945866977925742640) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569877) (lf 1135020364117164056) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581247) (lf 909804096918732812) (lf 1581247) (lf 1581247)) (node (lf 1957999) (lf 6789167508031340363788) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 134148204068932) (lf 3260741) (lf 3260741))) (node (node (lf 417827) (lf 9150368779262130241576) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 6375899172) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 81368558632980) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 3449251))) (node (node (node (lf 11476787339) (lf 138549404860512) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 131953878499386) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956382669815962) (lf 97863514972210) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 828753595465138214) (lf 1007711) (lf 1007711))) (node (node (lf 46731190542357) (lf 981870486713761816) (lf 46731190542357) (lf 46731190542357)) (node (lf 1116998273120780456) (lf 9150548947436481200212) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7852564549) (lf 1062960575552520266) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 97863514751026) (lf 3473695) (lf 3473695))) (node (node (lf 121508719763613) (lf 1117024657037197336) (lf 121508719763613) (lf 121508719763613)) (node (lf 1153027620231119008) (lf 1099000914021089292) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1974385) (lf 828739304229896204) (lf 1974385) (lf 1974385)) (lf 3490127)) (node (node (lf 100617059377319) (lf 9150422822457658785832) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206034056095482002) (lf 129749620613156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 9003001981259928535060) (lf 2039929) (lf 2039929)) (lf 927831143100301328)))) (node (node (node (node (lf 1597575) (lf 927831143905607708) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 1134999473396383784) (lf 57728185999399) (lf 57728185999399)) (node (lf 134705007206611) (lf 122606687420454) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255135803) (lf 115454224236580) (lf 8255135803) (lf 8255135803))) (node (node (lf 1140973579) (lf 95667175669776) (lf 1140973579) (lf 1140973579)) (node (lf 11289668611578869858322) (lf 138552693194836) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733455517) (lf 990895278490615868) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105473) (lf 1062942977796112426) (lf 2105473) (lf 2105473))) (node (node (lf 12282159251) (lf 1080959575597105176) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 9298276037806919712880) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925227) (lf 1062972122370768988) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 9003002001051137835064) (lf 3359023) (lf 3359023))) (node (node (lf 1269911) (lf 131951865233436) (lf 1269911) (lf 1269911)) (node (lf 981897982089117834) (lf 1004413777510744084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662547) (lf 81368424153108) (lf 16443662547) (lf 16443662547)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 12483584058) (lf 10000375941) (lf 10000375941)) (node (lf 15772016811) (lf 8855301942174068244526) (lf 15772016811) (lf 15772016811)) (node (lf 6510272597) (lf 122607894986800) (lf 6510272597) (lf 6510272597)) (node (lf 114852675792889672658419804) (lf 103358656905252) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10035244966473436872716) (lf 131951059927056) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 93696104730989123407855638) (lf 7822284278442500816950) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843877) (lf 14966128708) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 990895278289027120) (lf 17248952513) (lf 17248952513))) (node (node (lf 12550643867) (lf 963870381587218456) (lf 12550643867) (lf 12550643867)) (node (lf 16980091067) (lf 860285394758287372) (lf 16980091067) (lf 16980091067)) (node (lf 8389501035) (lf 801717702841630732) (lf 8389501035) (lf 8389501035)) (node (lf 3178813) (lf 6979895364) (lf 3178813) (lf 3178813))) (node (node (lf 4362346521) (lf 9298140883638609985564) (lf 4362346521) (lf 4362346521)) (node (lf 1495254456089477132) (lf 122606686879780) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 13724918087124272316500) (lf 1098959680723877908) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3408241))) (node (node (node (lf 1384593) (lf 864793393975787578) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 6980100144) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 129749620686884) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10403094675) (lf 9150548910053085855760) (lf 10403094675) (lf 10403094675)) (node (lf 31339772715033) (lf 1080969471202164800) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925283) (lf 129755190755398) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 1098989367538040880) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280076) (lf 1117009263874179096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 1004418175020449804) (lf 1581121) (lf 1581121)) (node (lf 7584210991) (lf 909804095509233676) (lf 7584210991) (lf 7584210991)) (node (lf 3211591) (lf 990902975675990090) (lf 3211591) (lf 3211591))) (node (node (lf 1315073083908046852) (lf 113260972589096) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 102158438020455122562727954) (lf 14965850148) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986798647) (lf 81370840334356) (lf 7986798647) (lf 7986798647)) (lf 3391869))) (node (node (node (lf 13624500363) (lf 9663873040) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 116561118134336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555816989) (lf 1098983324385181746) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 846767993974652966) (lf 2105595) (lf 2105595))) (node (node (lf 10182981044251920580612) (lf 783718697226534936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136352328261800) (lf 1117009263874277460) (lf 136352328261800) (lf 136352328261800)) (node (lf 16376496357) (lf 1098989367538212938) (lf 16376496357) (lf 16376496357)) (node (lf 3195173) (lf 846777891995222072) (lf 3195173) (lf 3195173))) (node (node (lf 121508719730829) (lf 7895963154052764991516) (lf 121508719730829) (lf 121508719730829)) (node (lf 680003) (lf 860278798225293332) (lf 680003) (lf 680003)) (node (lf 13577380161132323242032) (lf 7453331359479384997900) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3277139)) (node (node (lf 127005875314855) (lf 8855301938875533361192) (lf 127005875314855) (lf 127005875314855)) (node (lf 7852433491) (lf 105014500917286) (lf 7852433491) (lf 7852433491)) (node (lf 8658034793) (lf 91262686642212) (lf 8658034793) (lf 8658034793)) (lf 89619862126608))))) (node (node (node (node (node (lf 90119) (lf 1597464) (lf 90119) (lf 90119)) (node (lf 6715398561535624495238) (lf 8855392010868080934952) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327135158293) (lf 91265841004582) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754200477940) (lf 990883183660941348) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1140957189) (lf 1080943082922508304) (lf 1140957189) (lf 1140957189)) (node (lf 62126769446959) (lf 136352327729216) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725987057749) (lf 122607895101496) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 909818389160575014) (lf 2056439) (lf 2056439))) (node (node (lf 85771907383428) (lf 963862685005709336) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 9150566962934502342742) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 115455701016658) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 990893079265837112) (lf 3162407) (lf 3162407))) (node (node (lf 8117414155484147122316) (lf 95667980976156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027664488512300269574) (lf 860285395295158292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140753663541484) (lf 76972793823244) (lf 140753663541484) (lf 140753663541484)) (lf 3391835))) (node (node (node (lf 1597587) (lf 11275624488) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145828) (lf 105564793733166) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 120960574963860) (lf 860288695306485802) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846315739) (lf 846774590507466788) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956875) (lf 8855220860888101011472) (lf 9731956875) (lf 9731956875)) (node (lf 837769598262853778) (lf 138552827412566) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138553297944732) (lf 111063492804676) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034801) (lf 1062947375842476080) (lf 8658034801) (lf 8658034801))) (node (node (lf 963870385950048390) (lf 12885426200) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738222026781) (lf 860268902083624972) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846266603) (lf 134153237332072) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 945859281344299068) (lf 3162419) (lf 3162419))) (node (node (lf 1564823) (lf 9297978754052024352796) (lf 1564823) (lf 1564823)) (node (lf 7315480645) (lf 990873288258060308) (lf 7315480645) (lf 7315480645)) (node (lf 16846315699) (lf 747678906567671828) (lf 16846315699) (lf 16846315699)) (lf 3309923))) (node (node (node (lf 1171591) (lf 14362894422) (lf 1171591) (lf 1171591)) (node (lf 8633913991695749628042) (lf 954858784957300782) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8120885273) (lf 14965833776) (lf 8120885273) (lf 8120885273)) (node (lf 139105067245789) (lf 111055641018404) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1225005489071464460) (lf 7822284257551779889168) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 135802102669479) (lf 864793389479493690) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 134148203995204) (lf 942187) (lf 942187)) (node (lf 3260675) (lf 115454224400432) (lf 3260675) (lf 3260675))) (node (node (lf 14698111115) (lf 963875879145439256) (lf 14698111115) (lf 14698111115)) (node (lf 16980091037) (lf 105012756250636) (lf 16980091037) (lf 16980091037)) (node (lf 16175177963) (lf 945832893064970252) (lf 16175177963) (lf 16175177963)) (node (lf 3440961) (lf 990907372917112900) (lf 3440961) (lf 3440961))) (node (node (lf 10805813393) (lf 9298275991627431346204) (lf 10805813393) (lf 10805813393)) (node (lf 13893197967) (lf 14965669924) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028069) (lf 8707691946493453205524) (lf 139104933028069) (lf 139104933028069)) (lf 3424627))) (node (node (node (lf 2885804043) (lf 1135020366734786638) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 131953610063926) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003542139035) (lf 105015306387506) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513899808129212) (lf 91264028901414) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12013756563) (lf 9298239956233342550032) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 9298276011418640646208) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315726437) (lf 1004418179181199434) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 1062970465587003440) (lf 3326229) (lf 3326229))) (node (node (lf 121506572230797) (lf 1135024762163740696) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268019740704) (lf 76972794044428) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175194287) (lf 1098955282677366796) (lf 16175194287) (lf 16175194287)) (node (lf 3162443) (lf 1062970465587101788) (lf 3162443) (lf 3162443))) (node (node (lf 1368103) (lf 131952670539816) (lf 1368103) (lf 1368103)) (node (lf 133605361361107) (lf 122609640030244) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130743) (lf 8707773011286746021908) (lf 16712130743) (lf 16712130743)) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 117660831105048) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 8855401018067335692328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7852433477) (lf 1004413778718703654) (lf 7852433477) (lf 7852433477)) (node (lf 140754200477880) (lf 93463052107812) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 9731940491) (lf 6420223621556246741008) (lf 9731940491) (lf 9731940491)) (node (lf 62125695639569) (lf 13825212494) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725987057693) (lf 1062954527768805432) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 93463052156970) (lf 2023663) (lf 2023663))) (node (node (lf 954848892909928580) (lf 1134999473395925016) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124557991190806554) (lf 9150666042126304673878) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66528037642281) (lf 1098993770618060882) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424553) (lf 8117477220718175928376) (lf 3424553) (lf 3424553))) (node (node (lf 188431) (lf 100066027552796) (lf 188431) (lf 188431)) (node (lf 6107553867) (lf 105013293121556) (lf 6107553867) (lf 6107553867)) (node (lf 7852679219) (lf 8707773006888699510796) (lf 7852679219) (lf 7852679219)) (lf 3178845))) (node (node (node (lf 2483134469) (lf 1080956280485314600) (lf 2483134469) (lf 2483134469)) (node (lf 32438747488267) (lf 11677728814) (lf 32438747488267) (lf 32438747488267)) (node (lf 1761367) (lf 105014769532970) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 101159633616932) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222795) (lf 102264245534736) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 138553095848026) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778331) (lf 115455096930372) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 909828284765110320) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 14630469656) (lf 1269787) (lf 1269787)) (node (lf 1423205656265465914) (lf 76972189581324) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16040943787) (lf 666609713886167052) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 8707773033276978577468) (lf 3309875) (lf 3309875))) (node (node (lf 8191210140627507527822) (lf 9298023790048298139676) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315480589) (lf 122605479460884) (lf 7315480589) (lf 7315480589)) (node (lf 66528306159701) (lf 828743699055116308) (lf 66528306159701) (lf 66528306159701)) (lf 3228009))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (node (lf 15906349197) (lf 9150548926545760272430) (lf 15906349197) (lf 15906349197)) (node (lf 8120967193) (lf 111063492804656) (lf 8120967193) (lf 8120967193)) (node (lf 141304224719085) (lf 129749620391972) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805715085) (lf 9150449830861283524624) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 8855392024062220468288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 115455096930374) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 134148203774000) (lf 3350935) (lf 3350935))) (node (node (lf 33537319477269) (lf 1135012667535654936) (lf 33537319477269) (lf 33537319477269)) (node (lf 516155) (lf 76972189859852) (lf 516155) (lf 516155)) (node (lf 16980517101) (lf 747674507178983436) (lf 16980517101) (lf 16980517101)) (node (lf 3547567) (lf 1062970465587003460) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 7895990182247599030312) (lf 303139) (lf 303139)) (node (lf 16174932113) (lf 101161445556260) (lf 16174932113) (lf 16174932113)) (node (lf 1135043461982863588) (lf 846758100785922068) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3342709))) (node (node (node (lf 10403029131) (lf 1117010366271782998) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 116560715481146) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8191345281055680184474) (lf 945860937054306354) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 91266444820518) (lf 1056863) (lf 1056863))) (node (node (lf 1220629) (lf 927827290380009496) (lf 1220629) (lf 1220629)) (node (lf 136901614297257) (lf 8043744303011894837332) (lf 136901614297257) (lf 136901614297257)) (node (lf 7852630117) (lf 111063493050442) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 1099008059235991600) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682645) (lf 131948912312344) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231151800) (lf 1062972117002059788) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911023) (lf 7453313345080875483148) (lf 16040911023) (lf 16040911023)) (lf 3457357)) (node (node (lf 88859811120685952419553314) (lf 7822239234749645635624) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8043744303020015894674) (lf 6980100132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 9002956945263654748180) (lf 16577781943) (lf 16577781943)) (lf 10939924496)))) (node (node (node (node (lf 1138823) (lf 10940022812) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 9298140890235679752232) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132995510293) (lf 1004423674323501094) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 4563796004) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537246853) (lf 756683908678221840) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 14227865684) (lf 1466419) (lf 1466419)) (node (lf 8389369885) (lf 105015977492540) (lf 8389369885) (lf 8389369885)) (node (lf 1958079) (lf 93463186538538) (lf 1958079) (lf 1958079))) (node (node (lf 3691192343) (lf 954858784151683096) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393243) (lf 1117024657037197408) (lf 138001394393243) (lf 138001394393243)) (node (lf 13282196222757368004648) (lf 120953259155548) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260715) (lf 9002956965054864048184) (lf 3260715) (lf 3260715))) (node (node (lf 1319055) (lf 117658213859356) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 122605479182356) (lf 129207314800843) (lf 129207314800843)) (node (lf 111830139851395719213236274) (lf 81367081975828) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 864786790463569966) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 7822284274044454305838) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 122060220809366) (lf 105015306240048) (lf 122060220809366) (lf 122060220809366)) (node (lf 68727329366109) (lf 101162049536036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892968591) (lf 117657408552976) (lf 13892968591) (lf 13892968591)) (node (lf 30239992635415) (lf 136355548954736) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827031) (lf 122610311200836) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 1062950674377408560) (lf 17249050817) (lf 17249050817))) (node (node (lf 6107389979) (lf 16912449560) (lf 6107389979) (lf 6107389979)) (node (lf 106115557187741) (lf 860280996711710732) (lf 106115557187741) (lf 106115557187741)) (node (lf 9224444023324234301610) (lf 9002677717688710758412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359035) (lf 1098981670956892220) (lf 3359035) (lf 3359035))) (node (node (lf 4362346525) (lf 9298113862040845713436) (lf 4362346525) (lf 4362346525)) (node (lf 7315628045) (lf 1098983322371915796) (lf 7315628045) (lf 7315628045)) (node (lf 68727329300565) (lf 990873288056373268) (lf 68727329300565) (lf 68727329300565)) (lf 3244397))) (node (node (node (lf 11342585989) (lf 16644595832) (lf 11342585989) (lf 11342585989)) (node (lf 129754989936780) (lf 9150666020136072118318) (lf 129754989936780) (lf 129754989936780)) (node (lf 51133398278219) (lf 120959097602096) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653501) (lf 111057654333476) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5570207763) (lf 8855391997673941401616) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558569) (lf 9150548936441364922432) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892547) (lf 122610311200838) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 990902974870536240) (lf 3375377) (lf 3375377))) (node (node (lf 51131384569869) (lf 963886874261880856) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 1004413776973873164) (lf 1564859) (lf 1564859)) (node (lf 7584211051) (lf 828739301008605196) (lf 7584211051) (lf 7584211051)) (node (lf 3293509) (lf 1099008059235991620) (lf 3293509) (lf 3293509))) (node (node (lf 1368227) (lf 100066832859176) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222141603906) (lf 14965833764) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982748884) (lf 909808493555908628) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 3539321))) (node (node (node (lf 13624270987) (lf 702640708586242064) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 136351925076026) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810525) (lf 122607492726834) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 828753595599355942) (lf 974959) (lf 974959))) (node (node (lf 10182728842672787832836) (lf 85768349646872) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136352328261814) (lf 9298122900026426048596) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852564517) (lf 1062960569982378058) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 1062947375842623538) (lf 3490079) (lf 3490079))) (node (node (lf 103914386137229) (lf 1135043453861691416) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 105013292859412) (lf 565315) (lf 565315)) (node (lf 62129722695729) (lf 8707691942095406694412) (lf 62129722695729) (lf 62129722695729)) (lf 3539279)) (node (node (lf 96218610196615) (lf 7822284270745919422504) (lf 96218610196615) (lf 96218610196615)) (node (lf 1744981) (lf 134153237332004) (lf 1744981) (lf 1744981)) (node (lf 8121131113) (lf 1062930883168501780) (lf 8121131113) (lf 8121131113)) (lf 954852740864573456)))) (node (node (node (node (lf 1204363) (lf 981874339434151964) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 9150666016837537234984) (lf 31339370061861) (lf 31339370061861)) (node (lf 121510330785941) (lf 1062972118746890278) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599027) (lf 120952453464100) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140973575) (lf 7084333429808762830864) (lf 1140973575) (lf 1140973575)) (node (lf 11289920813158002606098) (lf 119861129461846) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 139103053766813) (lf 105015977771068) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 828760191729549360) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642899) (lf 1116988373152940056) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 12818571300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315742795) (lf 1098999263142862940) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 1062950674377801784) (lf 3506479) (lf 3506479))) (node (node (lf 1269903) (lf 136349911810076) (lf 1269903) (lf 1269903)) (node (lf 1053955576127045770) (lf 945860935041040404) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662515) (lf 909808493555646484) (lf 16443662515) (lf 16443662515)) (lf 3514795))) (node (node (node (lf 1105927) (lf 12886237248) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 9150449847353957941294) (lf 12550758539) (lf 12550758539)) (node (lf 8120885333) (lf 105015977410608) (lf 8120885333) (lf 8120885333)) (node (lf 114852675792889672658419772) (lf 909830483788398628) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1224996691971784716) (lf 136349106503696) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93696104730989123407757334) (lf 9150449851752004452406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876645) (lf 129755190755396) (lf 876645) (lf 876645)) (node (lf 1157563659344281792) (lf 103361072824368) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14698127515) (lf 100062001020952) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 1004400582834143244) (lf 139100906021021) (lf 139100906021021)) (node (lf 68727060930661) (lf 828739301008506892) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277117) (lf 129749620408388) (lf 3277117) (lf 3277117))) (node (node (lf 6509830169) (lf 1080949679992864796) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 105014769303588) (lf 1695823) (lf 1695823)) (node (lf 13724936101522781798484) (lf 828743699860488212) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3457393))) (node (node (node (lf 92368641507460) (lf 927847087293972544) (lf 92368641507460) (lf 92368641507460)) (node (lf 26941189349415) (lf 113261912113206) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003542139091) (lf 129755190755376) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104127525053) (lf 765703199339659302) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013707411) (lf 981863890047156240) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 1116998268757999680) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990851) (lf 129749620613190) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 990907372917112880) (lf 3522833) (lf 3522833))) (node (node (lf 86322065875085) (lf 1135023662652096536) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222010417) (lf 990896930777956364) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449731119) (lf 945832893065068556) (lf 7449731119) (lf 7449731119)) (node (lf 3227975) (lf 8707854105766852788298) (lf 3227975) (lf 3227975))) (node (node (lf 1315106069458231330) (lf 116559507521576) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 102158438020456222074355730) (lf 111063492804644) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 1062930883168206868) (lf 7986667575) (lf 7986667575)) (lf 3416479))) (node (node (node (lf 7453250302387237781643) (lf 864770297587499024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622121) (lf 117660629778496) (lf 35737416622121) (lf 35737416622121)) (node (lf 8389369947) (lf 105015709040696) (lf 8389369947) (lf 8389369947)) (node (lf 2105591) (lf 91264163282982) (lf 2105591) (lf 2105591))) (node (node (lf 10182981046450943836164) (lf 11274616856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 1135023662652194900) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 1099000918181838922) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 9002857885863061717048) (lf 3227941) (lf 3227941))) (node (node (lf 6936696433977169445004) (lf 8043537106642709839900) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663171) (lf 860280997248581652) (lf 1663171) (lf 1663171)) (node (lf 13577380161132323209264) (lf 846753702739410956) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3293523)) (node (node (lf 100617059360903) (lf 9150449844055423057960) (lf 100617059360903) (lf 100617059360903)) (node (lf 5704933397) (lf 122606686961702) (lf 5704933397) (lf 5704933397)) (node (lf 8121032761) (lf 828753594659684388) (lf 8121032761) (lf 8121032761)) (lf 1134996725959720976))))))
set_option maxRecDepth 524288 in
private def p28522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38d40e48ab3091e267a716c93505f242045de90709b2b27a47168aba8e4f13542e7470d9576365471d907f06aa0dbc83f893513d20be415882c10e4e420c134c355065629dc80b88bf06e6064c83c831b146608b41a98281014209a438682268e4f390c6cd8e2701aa0a7c39387d90f9216f407a9082a0ff27a4716ca8705fa38b41968329133e29dc842907e8e1f1f543875085812a22fc1458e129c77420471d5083a0de267a840d01720c138ee4f48a8705fa38ec716863b065a0ca471a899f14ee05e483fce1304a209fc11c8a328e671f54399507d9f560a7a83dc5670b0d41e611c831aa0ef04f40bf50758b7a0e0c839d02d0f99383606a89f29c0f0a3c1408ab71f6628ca6cacdff1c1a0be46ca8abb1c0218ec7038bbd1bfe24d417e906f0216107c838cfbb1f8f2a942228ab28e1b40043864d959576380431d8e070c72382c5dd8d9505fa41bc4cf8151065634e453b8373049a064c7e384a6a0df07247c8506d8dca1f322a2c5450a96138a835c0b3015e00a21c1c37707053de60a28f78a0d30ff4209840f1bb10fc61c083f0a0cf06dc193815b8262056a832c41b080e3d22831c14713db029c0d7496183721e840ad86f18e9e1bc249cc625063910fe2268449087e2582480c5630ac2138a16fc2df1272240c16d890092730b9c17089ec85bf0ba416f82e512714186025803b00bd417e6f083ff1e9527ce1bb803501fa40a41c143f18b520fc24a0c9f3128141761c08428a0b704ec048817ea0b31ad42a78662a0af12dc82585ed08753b8e7678dbd080a3b8a1f8c0eb07e141561bf853509c50c7e1ab831e957f148403184c9046a1ea438dc7410e3527ce55f82e305b227ca55fc9ff05ba2afa4a0c941121a0b5c4a6505381c20fca828d0472095413e01d8109209b006402f504b80960832824c4b5096e0fb2823c50b0a121a6a14fc1d5053d41161448a3ea0870e0407083f0a083189418f4fe38d6a3f8a81fc6b706e11d9e1c083f08e3b1d9c38e503d814209ba190c357064140ee1ab8625064109ee1ad827aa0730d540e4836c9b2313ac28b4d8f84ee362e2b7856b09c536260e98063046d36166c58d891b0a0e9c6c84d899b16363c1d28d889b1f0eac6c5cd8f1b160ec46c15037a06e40e452e82e714d140e616c82e1150d40de49a892305b6249a81ac6870cfa183a819c6a10c813d3e1d683a91e9d40c60e9806b046d40be2e8859d084d40b63c987568dcb1e4c372502b89f6196c2e750298eb21b9e3a086e6a04f134c26a8630a04b1adc33350238386028436dc79b0f821b6c06250218aba0d4c14480a104d91ef63ee87df0f79407e1a2901d8d6e3e4280dc6a506c5406625686ad0975405e0e58f908cd70254048866b009a00a280ac7110df5404e2c7841301aa03f414f8f570dc140467fd86b30d35403e0358234a01b08ec11e83a09eaf1f64393489f85060a3444f4e519ca213dc2798f569ca3393c2778e50a017138c2e08552a01303ac1fa42bd86a20af27f3c34d1fcd401e21e844512bd4016039839ca00712dc7ca8029027206ba800c7e90e393ffe25684bb02b23ff63cb86ed8fbe1bb27fdc6210c3e138a7fcc52d0ae5082e0eb820a9fef01cc1cf437586aa1aec17683749feb14c41cf839b0042189c2714ff386aa0dd27f8c18d01853fbe311849f0ccd3fb603983a09fd712b40e28fe709761d2c3cec79f0f393fa61a186629fcf07141b34fe586ae18b47f1c5610d353f862d480eb055506262cc84e30bc6174a0c3c187032606227efc41b1fbb035407f41e389da078a7edc507008a0e227ecc03d020d3f5e06680989fab00f47e9c177020d18460e786fb03c51836308867f0c193f4636187509f9f08840f04fcd8c6e10642df4fcb839e00bc0f24fc9839e07923dbc7d10f6d3f1e31783209f8b18e42df4fc38be204941674fc18b4e18bc1564fbf880e035c07f4fbd89ee07927ddc5f1024a10e27dcc0ff1f6f1c04371c7b90dc53ed60cb819504f61a3c1684fb38ace09ea088c62308e1042e088801302153ebe1bf8fae9f633eb40834faf8a6a01f41cf4fad81ba036c0d74fab8e4e1f643e44f8586b609e27b9c4b90ae20f22335c15f02d602440d780db1ee519a6334867d0cd53dce0eb80990052057c0b58f728e17076c7c246cf8d9e1c2a3b1c7930ec51d9e3f487ba8eb71f643b346c38d861d6a7d4c5f70a2d3e9e3ad87d90f551dbe3e0876e8e231f6438847ad87563b223bec5210a3e3a62364c6c90ef91d7628b86c58d8a1eb2396c6c90e591ca6362875c8e131c243ed872884eb0d6c13a4fa58e121f6c38947078fb21c1a7d1c72b0e2b1f4438a4fa18a06145a7cfc1bf1f3b12b425d8f9b818e3e663cd8f978f821b6a7cac11f024600a27c9c121023a00a27c8c35506e53e3e311813f08e13e36050828501890d961a683649f17037c15545d78d0a1a0411d82788ba3175c26785d09f13112c224843d12c93e1e1fc84091e093e1606f859f05553e0e0ca819d03093e067c08f0707523c3a7c0c3ad07663c0a7bfcf7f1e220ed47814f7f875e0ea47854f25876a3c927bec6850d06058c0b781ae803b075c00e84d7041d3dee0cb819f030907860e781e09ef31a1433e823f06413dde342867d027a0c7a7bac04d1ee7013c0d74f71850e0a444544f6f807a043a6f5c3fb081237aa7b6c1c506c5) (q (ReplayFast.packedGroup 6 0x40b437b50518e361be2700c93513d20b8c700503d9d6e3aac1da8d56a0371e943ca5013827e2ab27ffc2691ffe07247f9500f808e01240d74f9b9f3640c2806c1910cf5402e061857d0dbe1f127ffc9e9157609a44cf8757126a3f8e5598e13091e0b7470f8a69089611140958a9b154a3f8c6cb4ff5802e017a7f5c4f520e93f8e20f8fba8eaf0d541928ff30362065c0e58ab3117e1a8c2478757045a0cd453b81310c323f8a134c26905f9390e05180c484d30d041344e278be23eec1f182d301d60ab26d0ce1709ea38924f6c0af04e90dce2b3827684d30be449a899f1c4e09a41b9810b153603d46cb437383662aec55986a3091e11145528fbb06e60f8430b8aac84d324d413481e7157627a410d8e4313da2a6c07a8da093db24d40d982f906d20d544f48325066a29dc098861913da22fc1478281156e28cc2b38277156608b4351848f1fc712ec1868fdf8e761e824f6ce2713d916de07585a9055909a616a8269068216da703c00f0032043a2dbc99f157624d470385d102162a6c2db80f51b4527b683889ed15660f8c1b84e079576267c49a82f91c4e06cc19a8a770c32381a7e7c79d09753f3632084ef0c8519ae01e866a8c2313d43084abf83a62afa7e2c4fb201509e60eb82789b1f0d6c6c74fbd83ae41427dac1d520253e360dc8ffe9edb075c82b4f4fa0d2417a4a0c4ef1f99227e27b8fc4869b0d347f547ed86ae41e23f5c4b520c51fa61d78f4e8fcf18847f147df86a640f216fc2df12811f76147889e8fb70d3480d47d98a46403a3eac37f20191f460cc8fb48f9700cc7de47c789ee3f220f1c1cf03c51f061bf8ff48f3f00d47ef479389da3f3a14ec1d5053907760e781dc86cf0d341b3426d86a609b2119c1d3046508de0e98236846b074c11a439586f60e523c5c1c11f1912ee25684ba870b0de41c2438986f20e2215fc351057d07ce0e881f283df07440f741f183a207c2137c35304dd0aee1a882ba84d70d4c13541df839e077a150c1d505411d3e1a68f6c86c70d341b14361869a0d821edc37d07b50e1e1bc838687170de41c543d786fa0f5a1efc37d07bd0f661be83d888b712bc22d43c189660f02379c74f0de51d363a7874c8e771d3c39d46df8e9e1b7a0c8c79f03211bbe3cf86ee8eeb1e7c3ba47418f3e1e2a36ec79f0db900363a0800c8e4b1d0439247058e821c1236ac7410da91cc63a087308d971e4c36546d38f261b4a3bfc7930efd1efe3e087be8b2f1f542cb47b98fbe1f723c3c7df0f0d1db63ef876c8f4b1fa43d246cd8fd21b323c2c7e90f091dc63f487708e6f1fa439b47a98f721f2a3c1c7b90f051cfe3dc873e8ed71f443b547238fa21c8a368c7d10da11c863ed87208f471f643d146c18fb21b023bcc7d90ef119ee3f6867a8f4f1fac33d47a58fce19ea2cbc7c70b2d13263d284c88f471e8c26446f98f52132237bc7a70991064637b81908deb1bd40c846f38df20642366c6f303210036366800c8d971b2c00646c78d8e0032360c6c1001907960e784ef03c90c3e1a7830e86170d3c185430d869e0c3222cc4af08b10f0e25983c287bb0df41ee4deb882237aa49cc3571271044625a8110a07f0d5481f504b83ae412a829c1d920a941061ab9040a0930e048295031838640627f3c6b11fcd407e2919030a00b0dfc80250098b5240227f6c37f1fd93f060ed8fc09fef0dfc7fb4fdb86f23f6a7d9c35b1f653e3e24f8f8e84ef0d6c13b427d86b609f21e4c4b9079111b625a846c87470dfc1d1439d86fe0e721cdc37f07353e2e0ed8f8a859b0d6416642d186b20b42169c35905a50fb61c083ec86470d5c191431d86ae0c7218dc357063508360eb820c8413075c104420f83ae083a153c1db054d0aae0ed82aa87eb0e041fa43ef87020fba103c1d7040d10ee25b843a887312dc21c42cf86b20b3a2ebc0af0bad0abe0ed82ae8553076c15442ad83b60ab2123c1d9048d0e7e1bf839e87430dfc1d043f387020fca21ac4b7086910de25b843686df0d541b7436d86aa0db223ac4b508e911c625a847088df12d42374473896a11ca7f0c38120913f1e0e4901e9f7712dc7dd4fc383b63f8230ac3591f8516c61a089350c2a267c55d85d11536042c07a85b11b4527b6429805320e227b45598445154a17c409283e51f8d185671382f9133e06cc55d86151c0f2acc351848f06e20dce2568fbb07c20f54556813308b21e143f4908084d309a4703837306aa27a47f981970396384c45f8281051e1d5c5198ab7049641ea4f6c05913d90dce7038269126a41fc1b98a9a93db2acc42b885320e2111455283e5024a00a40a289eca0ff24d417c833520fd42063ca84baa0ff389c1aa8853156641fc8388445154a0f942f8812507c63f1a83fce27058e0b14559844508762a92374c7d50dd13f1e15682d29c8724d4713803b05f20d0408380e120e1389e25b8fc684f3081c106850904f1381e54389e905fa38063868e129b2b0384087475785020a3c5198ab70ace09e2386c28d05162adc1e888be816709d405980ab00bd0dce2258ab286e3111455242699b2a0d541b7870d06e236542e889e915760be43ab908306aa09a41609017117e0dcc6fe81971c0d1d5e15883f71c02366c1608e2701aa0a7c39787930eae38f471dc035070538b6814838286e3174455d8423084236541aa8e2d06e2) (ReplayFast.packedGroup 6 0x42c40ae8a77025e04cc11c8aad0c5e0c822ecc1b50d6212ec3cd8f970a8a28cc7e780c3064e026c2a5c7e514ed1516050828501850dc64cf88bf04d2215c42983550d7a3e441b78935032e066c16a82eb14d21bd451985671f66079c0fc907b0a72176455d854b0a8a3fec34d85e906e1176608b848d011206d435190d50f321e5c399876d0f720f2c15f83bb15221764338838f0d36190c556862f065629da37ac6bd126a09a41b782eb14d2045c1a88f9103260224050908d1576153c37a813302622ab453b8623208240ec7e184751f5e0f142c346f5895a06d437a8f97017d42360508a69022e0d4425681b504d243543ca87710d9a0f2c099813115222ab453b855f078218bc1c690be9f1b267c559848d117e02240da8ab707a640c43cd8f971f1a2a1c14890af01860c9c04d80a114ee28cc2b887e49f1b423455d848d20621e6439984b90d5a0224134885710a60d5435b8f9106de24d40cb82d505d629a408b90d7051228cc2b8827b0fca079c0fc8a77057e04c42ec8f8d0d3603d47fd8a9b0aa2173427e50d7891a02240da8f9aa11b1234818879b0f7e3e5c3cb86ed0f2a1cdc80086ad0112150486b8289146602dc2b887e514ee0cac84650d7836a3fc4061857d0656026c050855514ee1f9451950d5891e1a8c25d50d3847219f43408321033e1f92868c79b1f2e0a3c05080c4822304447e19040a0470a2481150cf847243363f286890641423624781310c32423482f80810a7209a412b822d204228cc11c8a77219704c4186c619061942fe23a8fc3063d09a685f83d104d1430e35290c186ca190c3f1c7b90e8909a63f188bf1566430c8608a87068e2aec19d8a770c3242fc1428a330d62070c1348325091612ec3cb87a10f721d34864c6430e9e14e416a90c78ace161c33f9037218b07d416881a51f65430e86290c3157543161a387e2a187430454381c3064a122c7e750bf8fc60d1c55d8ab3156e0c9424590c1150e071485790bf117d43061a087e2a17f2a1c0e286ad04d20c9442b88531f9e12ec14387a114661d3402b87daa0bf1ab482f9030a17b063485250bb8e0a1d62833d0010dad1f8e559899f0fc60cf41a18a87091a1ac453b81b7064a12ec3cb87a10dda1d34833874f025624d222dc61d071e116a85cc23d0a6d015e055805705aa40dc0fa827504f608ec34790b79f260b421e1c0a5078542ae31784748fc71f8c55b83d1215542d62a684e2a16711d423983e1095142ae3f18ab7133e2aec559848f0d4606e41348325117e42cc5438349011212ec85487a114661d342b382390fb642ac13b50b3891e1a8c0dc8325066a29dc25d90b18262123c0dc87970dda02240ae47e3933e2aec3f18ab2a15f0a447e750ad9eae1e8c14f85dd0ab21e923f1c48f0d4606e413483250a8212ec3cb879b0f421ee43df874d0c8619cc30c857d14ee0cd454387e30fb60a4451988bf047202ac13a90ab83ea40da844c55b211142a614280a12149429e01e8098a14b0d9438680c2a13b18a40a082a506451f8e2ae82870fc5418e05587e584723e123f1d09b0de31f142be46bf8a821a8424b81330c2e0e3c32187e308b5160632183cf8de21f92134c3cf213a1afc1e786b504d22acc4f48325037212342c08a870d623f3c25d821f0f421d343a7458186860f3e5598581150e071455d86a30d7e27a4192848b09763f3c3cb87a104fe0a2c3dc874d146622fc3ed90630ace02ac112821f069229dc7c280950c3208ec11e83cf0c860e7c72b83af1a95428e09b845aa143091c12a458186822acc2c08abaa13f012c1055095a0be12ea7f8cff102b9160624586a3133e06e42c05087827e11ca841c1330906185c22d46bfa12a2adc4f48ab30d7e421c841909d868e267a35fcab715661a7455d86bf0a82122c84e84bb03720d044cf509d864a1e5c3dc86430c320cd453b47e38e821f8a846c1b921193b8e0a4862f08e5160677184ba8af71604336857aa13706dc8495095956e09a44f483251566425455d90872106267c1a28a87038a3f3c23c8485155a2a6c25a90999f1e0f8455284451269420e19281b9091a3f3c84150958d5a0c942a0848b212a12ec84bc1bf126942563cb879b0f721efc32186730afa08842bc50938d5e0d92386c6dd0e9509a613483470e1942460558f84a11f1ac41b2508da0623ff40ae4fcf8d623f3c1b2508981460f02386c99f156612344f48269133e2acc49a870d117e42240dc832501123e7c06386b10db22a1c376833902ba04c453b50818f7e15fa386cab3133e12348408e1f04d21c344f4508b82ba3ff425d508184d2267c559893513d206e423b832507a22adc35684bb0f421d3484090828e1b1c3484147c58e9a1f12844c28b2105421e1469082a10b103c755508386862a1a840c2e30e9d41fe3c580c51466026c05182391f0a15c45485079897641c63ce87c2a0c70a34145827f156e22fc51980ab0472415e2b38f849fc715c47c24ee38f2e1ee437687950e6e0c9419a8a7702621864186815d0c8608b4040853904a938068348ee28eaf1b243aa4269926a09a482b8a8684d30d041348e01126a27a455d8269133e1d5c7f1505f8c861ee43cb45b18db640c2134c2fd0b6209a2700ce01150d415e5598abb09160c9435281bd13d20b8c7ffc3631f9f3f3c3a542699ffe2a1c1348e00a0ab))) (q (q (ReplayFast.packedGroup 6 0x19c60e28fce8cdb052418f45dd899a136c2e9415981ea05622a5c36502ba0c36377874a84db42ec1c14269891a12ea043d0d304723e440c981972199015e04383d100ad02b635e901680af015c55b80ad150e0a344f4805d010d045611c903a815b2acc84b8ab7156609a4043805703963e44341868106da0d5442b8853015a267c1368a3301563e1413d823b0452012c17c82c5035e04e402c802882270454089829f0e5a1b1a136c28300ba27a2056c6ad04d2021c1b88abb091612ec3ca873703963e4434080ad146602ac8318f8514ee0536116812f82620c32056c6ad04d2021c1b88abb091612ec3ca854103963e4433e836d05aa12b41a9828313d20bac49a8a69022e02b42a586cc815b29a43cb87b90eda1e643998269025e04cc0988aad14ee0c7c14b8fc3057a11d4338838d0c8605341dd40579566425c0438ab715661b6c4cf81c7015a2a1c356885710a60254336834d04da28cc02b85dd13d11dce09c813b005109b6043854b04d919b6134866c84db1574356808709761e543cd90010f7e15f429c826c8db702b454386ad091a12ec7e787950f360c9c80087bf14ee1ab404382690db628cc83182390aaa15f429c82528db71ab4043855d0afa14e4136854b814a152a136c26904da08b406682568cdb11dc23c866c815b021c056899f0d5a3f1c55d848b0a8212ec3cd87bf0afa156c2a5c3cd152102b6356848d09761e5c3cd87b90f7e072c13483711f222aec34085410afa19cc2ad855d0c862a44519832b015a152a186c32b06191776171893486e3072c80e4303827e061215dc7870ee50a6609c81030305027633f86870ccd021e04388bf06e209a404e830f150e0a14519856721c62acc1348371013a0c3c54386b1117e436c043828b13d20a145198ebd09761e843a687970f72215c42982bb012e0a641818a77219e065c8054303956609a41b8809d061e2a1c35888bf21b6021c14589e9050a28cc75e84bb0f421d34194874f05aa18643cb87b90c8614e4863429995663af42b38269061e2a1c42b885302ce0a6453b823921a609dc19081f90c5218b4271854d20f50a66358829885772acc75e8269061e2a1c36d8a770d620c3c14cc6190652432204ecab3095a021c45f90db06e209a442b885310aa214455b82910d5a0a3c1448a8713d228cc1aa81c920723f1c7c882d505d62aec34090d30bae29a449a8a7706a2045c30c83d30916150405b903120be09ec3cc87950f2e1e6c0f381f70e661ee43df82bf057618f433b85df0bba0c0c14c8579154a1b3427485172006027c04e87ab00561b02872c6a506524292805c13d0fda433c0c180df20d53e766b08d59074a357236dc23904a1021e36d8ab304d20dc4043830f150e1ac445f90db1f3a3af6134848b08f22aec55686b50a9e3fba36dc08104d20dc4043830f150e2acc45f90db0db628cc2b3900b1ef61f9453b90e309160ca475e500b8ace02045598269061e2a1c3588477069a3f3c80590e39576438635a90998a9e161a83fc3a91d99402e2b38269061e2a1c42b8853065229dc09e82390fda095c13b83210b4e151c2a684e3040240da36dc08704d21b6c8058abb0d6a153c33386890b0d402e13483710db622fc5598087061e2a1c35890db09163af425d83290f3629dc7cb907e9f1f17a434d46db917e436c0508ab304d20dc4043830f150e1ac423b86db09752a6e1c786f58abe0f022d1c629063e155e2d1869a861f0724101c6bd1f2106362af826c810f021c45f90db20162acc55b837104d2215c429818d15760f4c25c8571016e09ec7c2823b061e155c04b824d0cd21bd4242847915362ab42e685c51f1e04fc311847320a60fa410180288aaf42646b0418d810e2acc55b88bf21b6122c7cd4087917e436c8058ab715660dc404383d3097215c405b8f850fca29dc0c68abb1f8e2a1c18785572133121423c8a9b21322ab22abc0870d5a40c41a6879b0f7e155c2be857b0ab2387c11190df89da43760ee85170fab1b1437e4557876a3b22187c0b70ae2127c3ea83c8831b02dc2b8827b03ce3e1411686ad21b609a442a88510916150430c903120be1e643ca87970f360ca438787330e6e1ee47cb87bf150e18f42be857b207219dc2ab855909d20b5486e89e9018a089c0c68fc9061e1bec2c787a2a1bb0b540f381f514d224d408b82bea19f04f486750db83862aca805d00b1465436686c83b3075a3b1286ccec907523b5a858c533048d402e55b88bf014209a455986ad2016030c2ec86d70a724004810908d845a094a805c0810d5a157405082692026408411682570a7215f480587c2a0271c7c805c6dd01893e362a085d88cdb404c0c245d9814215748054545865a1a941b24371933e2acc24688bf011206d41b889e91f1a19b4543828b0d62176425d85670f3628cc7cb85448cdb3e341b889e9133e2acc24688bf011206d413486bd1f220dbc0c98195032e24d417c866d1466159c3f28a771f3e423455d4f9f836a4354713c32b216119b6134828101423e7c063866d0d461b5c55d900104da1f7c11681e70896111481d8a9b1c4e2a927c6c37113d2267c559848d117e022455b828f0deb1ab47cf893486e3267c559848d117e02240da8f8d06e22a1c35884bb0f363e5c2a28a330dea2aec85fc6b5211b153c83d46f58f2e1bb40da8269065a) (ReplayFast.packedGroup 6 0x31fc2bb85f903be1f54289401d984a081c2c7801d04122f6466e83a722e2313c2909169185d082600e820917e600dc88c82290422323c0f085f90a771bf436291308413007410485ad0d2e1a14349835b06aa4464114858717862f3430485770bf2295c571805d050a2392104d1750a75007614b801c840f30941048bed18e600dc6c482071a0a08442d7420986ee08245ec8c6b19ba073c01b8d89040e3334108858d0806078437d87010f5216fc8b7853d0f45082663c8d89040e08441048bf31a1600dc2d7c403055f09b40f04209840e08446c4850106ee0d5c1ac835b0a762f8c2c684030096083c26984d5055e007c06f824716ee2efc01a81d30a4241541c1420786ae0d641ad8207041200648af453b806e073c280837703c2184438186fd205a1b141c191310a2a16bc29d87a2984b30948be917698f30d641ad8c6718f231aa8bec35906b6338c8bc917b18f32f2463c80370096081c10881e10422140437e86c50a2a15dc61b517b86ae0d641ad82a9054e135400c820e99c70d5c1ac8ce2a2f30d5c1ac8cc51832319a671cc6b1832338a8bbc35706b2349c60c8c72984b0a5c612801d197145ce0388246a2d705f4129401d9a420d641ad801d03ae069c0d0804b041e134c1d883b5074e34545b28cef007201cc0668fed0052026422e817901d930968b5916f184a32fc88c8211188615dc8b0d16103bd309601b8c2519ba44641148211191e078c37e86c50bfe44c2612c03722de0e9c627916922e6148488c8c250aee08448b08fc8a2e70e9c62791710b2a45ca627c03722de44641088c4ea2e745cc8bac211223145ce01b916f06b20d6c025820f09a6078437e86c50a2a15dc62983b1076a315c88d8b38a2e300dc1bb916f03aa1be43829119042207828b7c35906b613fc8b6c04b041d45ae1ac835b17a62f645fb8bf32232012c28082111786083c2bb84d50a2a1eac8b583a717bd45ae1bb81d522d22efc29087a30b2a2f8c1ac835b07620ed45f48b2d083a117403983f307420064269820ea2d30d5c1ad91678a6a01f41234c4f83c21bf462786c522cb15dc28a51638f2645863ea8514a2bf1354157515d889e2c0a8adc35706b230628a4c4e9229145663648760a2af25ac23c8970a2ab1114589515389ee07828a8c5170f6a1c140ef514f888e113c46c48dd91ba222422288e2a29b12cc0528190a2971bf40f051498b1e3e8a365c1e10d961c0a648cc910bfe17ec6934c91991617dc648514787360e742698017041d45162948feca287005c04c514189da00dc1fd913f84da3f2289ec5010709446e22e8fec9f4717dc20985bc8b771c043d485ba9b130d5c1ac80eb0b520aba5ddc5290aa5000e0018005046e3e8c1504b3396662eea610ca85050a28c260cc59f055130561938a789823108c0bc810a981b007c0864c058a423622368c6d10dfd2ff61ab83552236042a5bec35906aa0bda599cbfd042230642768c05006e078c381902d07060fdc20883fb0812103c5be8c11182a3084070859d2092117460683a9166605e47b7513b8b3a19642ea49919326264419489a0a273181c89bc5f700ad44d60198fb781fa3edc0f051338d0a1a4c30751318a023642897c59501b20f6a896c03b22571084894c0e10219449e7e485bd18071ea43804bfd86b2300c1aa8a5d13ae0d6c5fe42f5a23a0bd25fecbfd1445300e1ac835505e6300a892c58f0b79448e2ce904898070d546019121a2420b5c16e8926a24323fc16c89daa23f0d641aa82f2a23b1a143498606a23717241a44bfd84fe2ff288cc35906b6445e02582069f9f15747e75115869e18643d250a58d5e070414890a4a22707640eb82768b4f1ae42c345578b4e155a888c6190c8527a6014906b13d1443e01981dca21b02240da815ca21717142e68d8aa2133e1413d823d03f2138a37ac0a50de9441e33f868f0b0d44160a4862f08e102a605380a90051440e3868366a20304c430c830a8bbf17bc16942bf86823e4208dc5df02360afa87fc2f121ed43f624b8580a1f71c1437c50f989f20e0a87bc6bb1fe516061958580a1eb43d4112821f1cb943d671182231dd52c462278445162143ce7ca843aa1e3176c1708600a1df0b8408b85db057d43b620e8474a1d7111c2268af09ebf185c5594f419b0a1fa47a083b51ebd43a607480e5035d26f6245848d08f226f2873c3e1086923ee245848d11f5438e1f08428a1b7122c2468485136d43561ab813d035d434e09e8320a0e741cc2dc4a8782362a1a866c16d1f59423e0e2908ea147187485150c9827a4102863c59f0ba542ee0e090210d5e40043a183669fe306d435080891f191bbe0da86dd0dde3fc284ac0892129425e0519095836a4354831cf990185045609e8114a0bf0f8421c503b89f6173a548c5711521402e0dc90d49fc7185c3214fcf851215f275ec54115652aee06f82a6956f049421d4ab38d464252556d06b04f52a962228b06952302dc13d4a878bbe0af253bc019020d29a60a181ae94670bac7f9899f8cfe1a044cf43cf879e05722c0c1310c3216040ae49e984763e1249ac1f504ee09d43478934933f07d413d8935834a0b4245fc3e11f75021e19a808690af08e442ac0b71fc51b5636a875890a71b2c38c48518d8a1d4a3c3c68d0ccd168e1ab85a28e5b00ec80780288db700ec363d00f00bd)) (q (ReplayFast.packedGroup 6 0x1a20a7c01d03a20d6c2ea8cc50b1e18e437c829f03da28d2034c033164213cc7e486fb0e021bfc3888f570e7e1edc0348c2919f6147462185430aee32e2034c0d5003a0d2c1808521046608dc150832f06620a742a1826704ca01a42c885930d5e053c15b900c8e7b1cf43e7c4f9006e44fa39ec73d08222e1a39ec73d08221f3a3ebc4fb22751f3e5bf916920aa2e641d38bb08e7b13e401b801d06ae0d6c1808fc9144a1bec38086fd04be1cfc3628b8306020d5c1ac8a5b003a0d6c51282b70566099412f81eb06ee074406a86c100d230e41ab835914b600741ad8a2503d207b41aa8a6d06960bdc49285f5037a03d419886a506ce1d2c28b8b2503211cc63a687d6826b0a145e1404186ae01045e882af17922f4c5968135177e0c0400e835b22f2289238dc2a10e621be2131cf570e79098600e834b04c2098c8064135a2d241545ef83a717e50106157804117a5019e22b8a9480832f248728bcd00822f8c2ca8b2d22ea0d5c1aa824f17e61f3c5bb80670e360d22033c01d165a09245df8bc304be093c5f984f1064a2c7c319813517ee019c2df47cf86b20d540bb87cd17fa0bda3e6c68506b21a4c1aa860705ed0106596868d06ae1a141aa804116ee00f40bb80e10692043c1278421083e1982020cb2d22ea010209ac35706aa04d238dc17d07622fa2020c35706aa01045fb81358e360d240be824f02691c6e32e865b026b2fa41d88bf28083163c27a8035064a0ddc5968b1f003a0744127824917e62efc5e1852104be019c4a0804122fa1be2020c0d5003a0d2c373871b0e62003407f80fd04660a7c09881b3022e0102033c521006a03541bb801d06961f243e687cf0e223d5c372800d046a08cc14f80ff01fa04d408b81b30762010636686eb02b900360e88067008200328bac3fb17c60fdc1ab835508122fa40be83490cba2fdc20d8b7701c23dba872cb2d179243945e8801d05660d641aa8a5d06be2f0a872cbc9003a0acc1ac835b0492288c8bc8bbe9b130d5c1ac835514b62974193898e9833070487246f783de131414f42af855e30645968d8917c62f4c1ab835906b60a9c55d82a901a6007c5bb858909b6167c1238bbf22ea093c5f9852122f60ddc00e81d10dee45f62818beca2f710143bf83dd08aa0e9c7f68bdea2eb0d5c26d835b048e2efc5f18bd316ee101400e8bd122ea45e612f8bc2a2eb0d5c1ad835514522894513842b06520c9c51a84a1130d45c638381f098330abc60c84f517a53066157835706b230645fb42af852e0abc27c84f722f145be009801f0131341644f8c0303c931ae1c1875707b530ce2018382855f45c401b916f1b1200746198215055e2e7c8ad8bb7080616340f087010f5231aa157cc3322e2104400e8037042a0aba635c5bd0bea31aa619d17122de30cc8bd8bab006e36248ad8d051a4e45d40f0517b803a084c108835906aa0bcc61c5171a2de362400e8cad171e00cc8b8917503c245de1098c42a2eb163420380d70df61c0c38087790dca1ea41ed80fd088e16f28b8c29722f145be1ab8359157508c60f682310f4534ae1098215187133ee1ab835b22e530ce1ab8359157645bc6c48c33173e0fec01b83830eb21c143c98b82993f09b40f14c33a2de00dc00e821703c61c0c8168c9f06ae0d646198c1916e130ce01b801d042e078c381902d19f630cc1ab835906b601c412384db055130ce6c48c33080a0e0a67dc037003a085c0f18d8906ae0d6467d8c191a1d33ee00e850306ae0d6406b8405055216242cf8377003a074437d87790f460f74290852308aa34ac8a28cfaa2df3624656837d168e00742818217052e07441ab835906b60a9c55d82a922f2034c00f8b8f0b12136c0198407048e078c61486fb0ef21e8c1ee85210a46115465f9145194d457e614912184be310a82ac35706b614ac8b95051825603f2706cb3722d22d4a685c5010a29338e1448291122533762ce876699a70d5c1ad8c78999b17d42de4c9f88360e0a64bc06300ca30a48b48ca6991f093c3324c8b89ea31f601b82ae98f3096c128852b048d31c62919051203d31be2fa8d9098d70d641aa9036803b0074599cb3309da13ac5e94b33997213e45f6401d803a2cca627c4d30aa531261448fcf0e3a1f7a617c291051228da308c5750a290bd62948ff6803b0bd400e91330c21309689089d68c230d641aa903705ee2f3200ec01d0c212d3620d8e0c8c231a1434986110c0e2df229dc0370a760782308c6850d2618246488056841318240abc5f900ad007600e85ad02ae082427d835706aa313c61282f50c223124642865b0cb2325c669835f14da0c041d98c2f049a2d32627c4fb06ae0d5417a861118b6322c32d8659193e34541af8a6d06020ecc61a824d16c930960ab9175006e13ec1ac835b03c21c0c37e902d0d8a0e0c89883f70bea174c26a916c82af45ec1ab835518ce3094319865b0cb2324c659911905ea08446218c7f06be077c536870106021cfc6148333049a055c5a34c2589f6184634283590d260d6c02582f5041e135430785ce8b5f154c29ec4db0b9d144e2ce80e108421d9a17ac229223108268bd8c7d19c631cc8ba803703c213ec38186fd205a1b141c1913107ee17d42e985d10b3a1964637840118e1081e1ac835505e90076612801d19722f4c65f8ca10a02446411482111886) (ReplayFast.packedGroup 6 0x11662c690551f7d003665e8f9d19e60ea45b483a51a322f2469284b5097203341e98fa1197a2c1c1fb8d2909ea1b8c59184b7095612d45d7842920ba00d41ea9009070631dc3a887590eaa3d5c3d4858f0dce13d41bb879f01aa16fc2de81b30266164c150829f0906116419581170f121e34399873b0de643bc00690ca960f1b8c34184b70d2212d430390e522aa2c1a872c4b7096a111c8ae47e38836100c3f18baea1b3342485ec43119b541b625a90bd0946129465e8633029613d42df906d0f3d2ff625a8bfca183196425a8423094542f620d8cbca15b12dc25a84b9073a0e6c00f900d89b60fd25f8c4b5097201f429a83a292d7167c15647e397e63422371c4b5201a25ac31984a70296128c1fb90ad176233cc3f18423083a32f45d78d09006a035c07c86e30eaa43e45f8496b92d642b66928cbd17933e741d38cf292d712d425c8bb119e625ac4b6838f12a925ae5d88cf3201a19643f1cbc90d061a4425c86070fc60e3c4a8844312a51f8e25a896917921a0c348860712d518fe3f1863ea10312dc25a8be892d7110c4b55055a0da16fa806cd19096a24c423c892e9283167c06f89409f473e74679418d814a06326c4cd8909753e860bc854f094d3e7625a84b9200a2ec45b48e0d876a34925f1cbe306cd3626838857e97c742043a44bc9896e24b25cccb6909d62e645f18cfb17920e0c3ac870503c22cc267dc3f707f62fcc5ae4be397c62da2666c0e107e931fe3d487b097332cac5b4841118fe17d401a84eb07061d4c3628be31731331616082f298ff015c595803509d610441c187590dce2cac63f84b701fa113c656c447154131fe25b84b501a6035c06a8b5d167e16a41fa4bfd8cb2128a5f9c4b7096a2fca5fbc59d1fc12fce07083ee97d30e048044be39662088459d4bdf85620a7a5e4c03716612ec625a84b9174b14a41cd4b1f896a2c7a5ccd13116a12e2e1d283b316ad152e24b8089036a1a841968291217a152a5c3c62f02920c825c1c6a50c2e43025bfd0d91f392dde6978db5075236ca2c9c5930c320a825b5c1d704552d7e35c860e96b313ac2ff821d0a2d23768a788dc968b13a47d14b37808a07c2593c0ff07ba1de43704b2580120e22590c33b09512c7e32f84a292830cec15648378bee1142236c62308d91f560a88fb91f911dfe294839e8e57073c3e547158a6a0e8237bc7d503c11b2e26383948a87131c2a1467b894604fc2544635894612a42c8c13f08e90d2e38087a91f450c363bf871886130b0410643078a02145a15cc0371f910ade06c82a10dee3f22033c067167908c627c803703c1055610981e080cf07b40aa8b4504c22d7c0338e0d081208c2033cb5f0d1a06841c6847322462d64200806684c30d5c1aa817b0b21055627c80371f921bec3888f5702aa1f3c1308e0d08120fec5af8b590b3a0a7439e42618602407c5a9840907f62d7c5ac859d04671174824422f806e43e20aac42108462d645af859501b20e9415083011c1901a6020815500d207b61fb87ce82ab01a41fb8041055e00741ab835906aa319c5a38b8f006603540f682b3056e0ae463f8155045e093c65f8fc90e061b9407f814b046633141a485c905ed08ce01982af18ce03545a3824918523f2438186e501fe03f40d986ff0e461c043d486fb1eae14841928b21003a07441a5835b06aa163c15085bf12820c1c1848635061a05746218261106e1bac10990ad052908be279824f197d0556633801d171e07b41598c7f01aa00cc64981551f9212fc26084f3197e41546148301221e0a840f4872b0e2a08ca0aacc9318ce2e3c06a803307ee0d641aa86fb0e061c0437e87790dca1ea436280ff01fa0554659911f045e331417b84f70b1e3332117c21101aa0fdc00e841d195a16541ed844716663e8465c41ed803a45dc06a80330e1233140f68c9303ba03541fb86fb0e063d5c372829f01fe16540aa8cad083a32ca0f6c03301aa007433d86ca80d301a40f6822e8e1313dc2c781e1053e1bde7ab86fa8d971b2c37d81e1098212f414f870903dd1b2e3838f570ded19ee124915e845f2d1c1ad822f145209246149121003908be5c78413081a331433d8cb283db01a402086cb164e10441578b3d045e2cdc06a84f9006e0ddc00e835706b20d6c5308a6f14520a6c0f481e10df61c140f6473d874e2daa117c0d5082200741ab835906b62984537822f14511b2e3e784090f9e10445d2867b081e2eda186c29f05420acc183815d061a1f6a117c22f09f200dc1bb81d103d207ac365423189f200dc1bb8230829f03640a742319f9208c437d467b86ae0d540be85918cba0d220a7c59507b901a60208069192600dc27c814f0e0640b41c1841117150cbe8a6867a853b1964132c4fb0ba908c600e81d106ae0d641ad8a6114de28a414d8230829f00740f08213187d01a602082af033206840348b47167a2c9c0bf803709f23f2437d8705029d07b600e81d106ae0d6c0f6414f81aa0ddc6c4814f053a0c041328b36853b0ddc00e81d106ae0d6c51281eb0d8201846694265803a07441ab835b06aa0a6c1938a2703db07b40f586f90d8214740308246829f10444ca406980820abc39e8b8f055e319c00e835706b601a4614830122422892034c0d5006645a482a8cfb194e32fc28e84cd09b60dec2798fc90df61c147ab814f0c66)))) (q (q (q (ReplayFast.packedGroup 6 0xe445a883a9076a332c5d88ce0872306a463681ef190e088c2768003061312e4066861107a5082601c80711fad06a6605804b00061a540d681a90d22075414b8309190e0b3c106820f04222f747c284ed17e2332c1bd820919ca1b3c06a803303c21bec38186e50df233442ca839087df07541f746f997ee0fdc82846cf97ba13b410881d500061cec1c98b51151a33442ca83ef97e2332c1bd81df0df61e8c28f824d19c1082664386830d2216b4104430997ba0c242768ca5082220541edc22118990c2660582290e760e4c1f78b508563300c0f041ef981608a40258308800714040f789650df2140428184bd098a13fc25b84b5000633441c09009151a16745cb8d1907ea00d406983830ea2302c6368f5705610f5654b844515250ac65ef86ce8007259425e84c51a320ac40018423172e035c01a89f307061d443ac87790dce0f6c07f8447029612d402b85c9094d000e1588d1907aa1be4280842701de000a158cd1912ca1be42808abb00071cec0018b51056230ca55dc4bd098a035c01a89f307061d443bc83db088a2a5a4b2c50107ee25946728bf7157633424b2c50107fa102c2098cd1197a3e841c946f98a021be4668896515770fec68c49658a02321c7ce8223097a346440ac037193d1be637c8f9d0726140464385ff097a13145468bf319ca34641fb803720e91be62808c870bfe1a44341860f096e12d409588150df2035c06a87c799a2402463646f98a02321c09586910d06183c2ff8971096e259421e84bd13e63462158c4b509720e9c8028d2483df339434186912271000e0f783770e7600342808f9d19ca2d44006824d0a0231b425a91451a4a13142618c3100d6093c64c8301046e000c38886fb0f8d07be39d800d03de14045a8800d03de140c280839301be00f41268fd30d16068c1908abb0582302a0f7c2b103dd1b3e114904a85630e4c1608abb0d16068c1588321049e2dea158c73b049a33e20f7c00d03de13b41c980df06ee1a2c34181a316f600f4083817902ee19941268b2b06420ab426d84cf0aa615d48b041ef872642041bb873b001a2cc45fd8be709d2163425a914517c242045f3837d0d16068c127824d178e0c845e08abb03a6148c15882c1177a140c10d825f0df21b3c0f7437787261cec25a8377166245148608be117ae0e945f54b7b8e7633e2592cb070d862c92595c221042e2ffa1bbc00d06ee2cac2fa84ed1a32311c110915096570ddc2fa83930e76003425a8b99228a2cac1088221042e0fbc5ff4b2b806e13b40f086fd0d8a145c69290c1074a32f238dc401195a24c2200c443089e24b21bbc71b001a13b41c98a8d09f61cec25a805719f245145958377006e078437d8703205a0e0c1fb90c10ba616245bd83a50802339a5bdc4ed039e32f4676839187221e8a595c4b5228a2a3425b8cab1962430465b845715522c7e2218a9e951b10845f9471b87261cec0068221042e33e45ff821107df033483043938e7600345958b7b1fc22ed41c984ed172600dc1f787590e0a1e4c5c243ef896a45145ce8383074a0fdc5fe8ba887271cec5958fe1176a00345c98b7b006e2ee47e584b5228a2e741bd84ed039e2e5c25b906d07060e941fb840317522e8c58f838120120fbc5c68b8901a60e4438d830117010e4625a84b907260e44546506d896a45145ce837b09da073c5cb87510f46148c5c0c24d17010e8e25a84b900e60e8a7f0c73b16562e4c25a84b9200a0e9c5ce4fcb896e12d42c6858f17462fa45c445b98bee16e27d1c6c31fb53e6e0e18f9a9a530aac1914cf997322d2a63bc41d17ed31964288d90821f007c0874c338a023382591c01f020d1cee39d8bb10e762fc404082548e7731dc6948fcb0e7630cc5918cf898670ebc7d1473b805e0034276873b188e30cc3ac870519e51cee632802f001a13b482a8703205a1cec619cfa121820ea46738c3319fd319600683f7084600bc2768fe107061d64382905518ca3e8462a84ed0bee163483a505d81be041a82ac02f0f253f8601784ed188e346466482210bee437239dcfa11962003434186912182181c66485f707fa1cec4ae4fcb97ae0ea45f04cdb99b61d4a7dfc03b209a04327d1c3b519553e8620f8bf29f3b14045ee4e0d8b3e108c14e4d29973a0ea45c94b978a022e5a692c501199534662808ca49a1308846234ccd896e12d46664cd7882a13ac25b84b501c20fd42c485bc997b140466b4c7798ee32f41d68c7798ee33b2679c4ed1f95336e3628510997b0ea465b4c77876632aa5e4c59f175f037c1564b6984423142591c3a919851f8e160870a8f1b1d5c0a7400d997a00345b483a90f190ae627c82b88f1b00345b48cf3197a2ec470647898022007c0a58106895712d425c9004801b32f425583f7001a12d425c87891a32108c20e8baf1a1200d406b878d0296401467987e319b62c1c37080fe960f1b0c3bc83db07b213141c783848fc712ac3c48d19001a107486c478d8f12346465e800d0f1a2f24692478d896a19642534789997a0e947d1473b8dc612dc57a844515f91b8e25b8593889e43aa255ccbd001a2fdc68483fb095612dc0068bf71a1242f457844ab8dc6111425b8a92801b12dc25a8d29197a3e7427a8cf3074a0ea468c8b69001a1f8c25284a3029605e43198baf006a1164684838120123f8463b858920d9) (ReplayFast.packedGroup 6 0x2b4262ac14906452fde5fb8e591c9e0e9472d4c0f815e303a626cc4d12de11244ad4c4d889e113457d431386260ab235fc6bf1171312643e8c3d917630ce2278056986337744f98df898471a04347860e983f012c02482d283e33e940f84c1d875e0f0260bc6c30711304e0bd810a981f01c413a4c0b8a0614522b9c3c51f5e15ca604c1cb1fe5300e2b883d2980343a41fa4bff8d021a3c3034bfd878a3eba5fbcbf71c960eac7234bf7874e0ec472a4bf3815609d25efc2e712652f1e6be83a71af52f065e08e47075e350a5e0c3b5074e35124f6c3a91b0115ce2b989ed073d2ef61618bb581c60aaa5d4c1c702fd2e8e1e28ff68543163c06a82a082530354094466b83ae19aa15bc595056d2e761bd8c7093d3444c4f44b999b1644222ecc2890bb1137e2f484de80cf0abc03347d5805e1f525cbc47b1ebd2e362ae8c488a7713ac29d4b8b838242a25c4d1191f791be621f86f888cb070c2324b85805e07825c0c03303c12dee2758e3a96b3140c5ac4a9b852242ea052c0a51535116e19d90ce826f04dc22d4b51838642ba3ebc41d0fad2d0e35e8ff294d304845344b3f8656440208ac33d022915160db85448fb3074c3ec474f8d621d3a59ac421224503e607c8c1c82a7101c0a94b3180c6148411a4b2b89ea0e0a592c45d0741137e27084df21e52ade2f88ab6857f072415f42bd8bb60af2582c33b04722e1a577c01f0026033c0b98098957704fc2384a938d1e1a242d58900951b06740ca818094d307ec16849f3882a106c6f8496581aa0e42439c50303e1203e695801c80cf019c5a3480d901a203c271486f836e07040de8876902b21bc22288728f97264c53e80f5124d1f1e193899a8f270c9c4cb46f99f1225c47c4844116151b8e29a807d093e0e82367c34306e1135e2b484e288cb0a24050906320610d36358834c88b301ec23283a086ef1a043448660853f1acc303419b896a29a20a9c03308b104a62c7829e8087066c0218393151a1cec0a984eb035204a459f8b5d166233ec2ca80d9086200dc63541ef886244ba0cdc04307261cec0a980f90e160b0409484eb00062cc45a18cfb006e088c2ff8c65070504a60218377019a1a5434184b90b0e0f4a021c12902a60df40d484eb006a0e0c02180030ea21b0c1c4800913e504a60948c770086054c1be81a909d600d41c187530d8a03e4001843103de36442ff8443191208a448441298086054c1be81a909d600d41c187530d8a03bc25b812909ae109c4ab89590862110c0cd44d7896e12d41f7c59d07e904a6021815306fa13ac06989f2808703e40a9837d09d600d41c187530d8a12dc25a804318ee16741fa8013025604a41f780cd215a2dfa094c04b09d6000c02f82111b221454227844702510fbe066815306fa010c63b84eb006a0e0c3ac870519f241548568b8b17d5010e0a9837d035213ac01a83830ea61b1402184470862066e0f7913080870fbc09580f90096054c1be81a909d600d41c187530d8a1d543c187590e0a1d443618003096e12d425c838500862c0c2288129161214541e8821100be0e3c0088039073a2d5c5f0905518a104a634184b70336143c506822900ba30f47f9914f05222b4a021c4eb006a0e0c3a986c502521d443618003070a0e240218009089e14442ad86ad09761e543b883c10aea1de426b80cd071e0f641d48b5c89af12e41e94457851e03121f7c15306fa06a4275803507061d4c36287550f0603bc25b84b508ee109c371913107de114423c8aee87df06a421881ee82a70fbc25b84b509ae32c463b859d07ea2f5c0698013196e0df4276803308ae13b407c804b06fa04ac641822900be03346238b4b0442054c1c844d787de0df40d480f9096e10c45eb84d70256320c1148d0913c1135e27680d70066115e6848fb687df06a434a8683096e12d439d839306ee2d2c5468cc3196210c41f78423196e12ac6558457188e161c2bb8b0487df330c34a8683096e311c2c385771612258c2258af2872300cc7dc81e083df2f9c1108c5481f312dc25a83ef181e302427580f907ee07bc1c0900918021b3c1c187550f520e441c99149184631dc26b43919f42108460b8c230722335a367c03717791846000838283df304c30881ef166918460d4843101f20fdc60484eb07de303c00184b9019a0e9c1e98c1f0aea2c943a887ab0706144401a8377072103e660483ef181e07bc59a80f909af0e9460b41ef98120fbc0f740f9981213ac00184b5097203341e984a50aea052c0bc839306fa00d41c187590ea61b9c362851107221b8c63b80f901ae304a1f7cbb1183e12ac59a83b518110f6e06a858f20fa45221d1c1cf0f9640543ec43918bee308a1bec37d0822104c664437d87fe0fdc5fb8411196109b63b1870283df0ea460741a9989a32945ee81ef0352134c1368b510746332c1be8377074e33821becbdd194a00dc276841107061d64382879284db00dc276873b20aa1044136434b80663f220f7c1a909ae33940f784b7096a16342c787c683df2f740e78c0b0096339427481a909b2135c26a84d3000607bc1a5873b07260f6c5a8803b199a0e8c6688ccb06fa1e8c2918c3100e200a406f83ef18d90d2e5ee8ce5006613a46268221069607820f7c7ab07b613a40018fa883532f7465281a918da07bc643822309da00dc0f086fd0d8a)) (q (ReplayFast.packedGroup 6 0x1a042aa8a65022e0cbc19a8f9103260c7c14b8fc3057a1cd43ba8191078204cc1c684751551202652180a58d56296461988091242015c35181c312aa23ac2b288ef0d1e110c22488f311e223ec25d87950ee2439c05288f492bf0cd412d4955a0161e6439986810d121a3c7138925066a0dbc7c882d505d6064c0ca8923063e0a5c7e18a87087224b2490c809038629644bb89210d5215944aa868f088611244b3895f11f612ec3ca90e70ee202944b6480980ba21f2355c05d189226e402e8c4900ae30cc40486ab124d30be02281f28d57409414286ab11d61d2c3ce900a829b1cdc0a64a5980ba312402b90f3089e43e2524c541222120264908285129d09a63408269057e2022521c05d117526e652c8a828daf028c0508a4284d31b5c1348930931700e404c46d7949215842b28ff700ba202413480810d1230bc02b8cad111a262c4d881bb014200e405f80990dae01bc3b880a5137642cc22389b8995b202402b805d149230bc2b085651fee09a46564f71832a3e42656c689010222ec0d98a2f151e028401c80bf01321b5c0378771014a2aa48598cac985f153c1a19100901309a45418269101229661428a2e91a330bc4688ace949309a487c8808922b29041428a5891a30a14524480980ba09a445d4803918e235c14388a0880314942a942698d0209a402b868f080209a417586812246158434488030a9e0d0c3338f9104a62bbc0c9807122e642a47cc82aa900709a487881c30d020afc891856500ae1aa4040844f11f6202425d440186de3fcc19a81951f6e0b3c2db8fbb080109a68788057100609a2404c79b1f2e2342134c0570886113c02e81cd22461594878891503861aa40408fb7007202644688fbd1f2e04943cd826911e5200e04b8091089e110c3478803050a2024831894690071a3c40190631231245602b8443089e43c417b8f71156e251a468c1c3017e113c05180a1122922ae45588d0a24743c461990f2a1e301748788056a21b123488651218aa2138a7dbc22b00963eda884c7b90c793ffe7ff8028a20308241294c9f993e12ea87cca2f05122ac2879c911051224ca878c44f10f943968b78fd8a08b111c451502585ce3dc6142891099c703ac1f94ae580ae22c4173887c94832b941448a4099af011466b4c218686409256ac8c1065a222a355c28503821aac475832d12412936526889c94af30841488289144d293645e82871161239e34486811fd122ae455828711cd28e612f83a291b72474452844f10f5228e51c88db1145229652688a4947328e4144828515a9293652b829121e128e651c82911499229645288e091b7232414388da94af2b741428a50923b24746718ae3050a295a671cf712089247687288e490f72474671887f050e21ea878c289147524764a58887050a2472875c44d11a922964528287119543967b888cea1bb1a3c1f184d6949f292c5298445149d292e2278447149543660708424a19f00540108098a197003c8a1506d89f6154a7ffc6970d2a038c684432f933628bc55a8a8f14ca0cbc5394fd3847e01fa6bacf1f1aea0ed47844fcb859e08a41694ac780f241f2197c1b306a604c430c85db09660cba355c6ab06c526b64d68ac706562b827afc5d30cc1320e6418fcb1ebe25ba7e5c44f088e2c22587c71b00ad25d67ff89751f963d7c83649759ffe3f4c58789749fff3ffc7e5906d0886251c14389189f97113c2238fca9fff3f4c4ba84451ffd43061d48ddea17b1a2434086632012174a52ac28714a942be8578474a177167c1554fe39fc62a12857c47307d212a2854c68904920c7c83ec52f048d26fe4df89ac92eb25d44a68287123d41d634486810b8a198a836c96f12920a1c48d5063870243ca3e3c7c714e53e762cf8f9ca0a3076412a50098d121a0424d86669fff293c1438ad69f973f2c52549bf937e0a1c4c543778b9a0dda7f1c99d064e29d27dbc6970d121a543408fb69fc314b41cf4fd3962e2b7c1438a529f972c241438ad29f7b1a5c34a8fb980de01b40d74fb7a08e083a4abc44312ad2036221880c9f5314b47fb4fa5884e10b42ce85ce9f3b28cc2144f89889e3e227ccc6890d020ce433182030b3e064c8204f89889a2b327bfc049024d3d7e22189629cb3127472c4f578cb61752198c3ad0de9098e131833082430b3c166812104153cbe0c98f909e57075c0ed82cc9cb716dc7dd44d78ada135a4f6cf2f13da3caa72cc3e715751f4e3e990f09c7707d41778cca87030e0421a4a3383b60e042d484e28fa30bac51981f50fa138260ec81d717e50f8e1f184349a5702e40d742bb887634ac21a4137826e0aec0524df181ea261a6c8c01f003202e26c0c12505a535f64ce80f5153125864b084ba9a9b07d41154a11888a2842695c11f07e50af608b82bc9a4b1ac47ff47d38f721f4a579c44515e534667d681269a13039c0d74cfb9f5e33967bf8d771ada0e9c6b74ce183ea0bda66bc5070715332e09282d0997b45c437d4ca5867e199a64fcf99017d2cde2838b36993305f41bb4c899ec2364c1d48f528627039c18947218e42452a1e7c133079e3f8a643c0eb084d320e58b8975161f11145874219844a08647044c7180ae21f417088ac98db015c53382e1126531ae7278d4d07523962626c90b140e112c50c4b01989a25d4580844b162d2b464a68adf0896) (ReplayFast.packedGroup 6 0x32de7d68beb807604325b1c1bd03822212184c30917d5101e0e980630d810c2665b84f9006e2d8c00684070006078437e86c50611316625c80cd07a52d8e65b8b63075233b41da8bb11a390ac627b82b111dd101e006822118b10f7606b84070b1a0f72261c063097f130c25f84bd03e307c411a44c383c232f437d84c322771c4411a4cbd997a0782235c46b08ce109a89cc6bd0b0d449e2f28434a247172c2e184e2828f0d6c2b7869a8287051c0a1505980724162890c5e50d76183a881c3410405440626d85d4a1e742d41bf8472a1e3072c1b650c9a16a138c1cb8472a1170524317831e8e6334342028cc08c031cc4300437f86fe13ec84545999e9e16742cc81a70871050e0a1802896470044591439987c20f8c87384370d0e17b40ce8f9509c60e6423a50bd833e11d2855c149215542d6313862b09c541c627a9070a15f01ec1d05093802a0094084410f8022043a812c40b19692bae25984b1095a2baa41bd017204a20da845c52909c541e625984af00d6148c1ca507591ea2eca41bc4b1095a20da824c41f209108ce20f8232a0e3100c1c1875720d312bc258858d07ad41660398028a0ab1d5c1eb50258f061d8280bc4b3096244f27ffc4af0962035c1ec4ff181c200a27f6c6b706dd055627c81549fd7123c1968b509a4b07146924fdf8b82171c26b4fbd86b2179c34d4fb78a8e42d238ac07d0e293dd67ba820e9f47155c1544f9989ee449a7c4cdf31bbe0e946f34f658b6a015a7afc49708fe26622d0c5a50b421a6a391c77f1f5e1bfe0578f84852b415411086ff0e460a52390c72105293d3e2cd85990d353d067f6862d0a6a0c82779c5e30bc2138a76cc549224103160e080c49cf317943034e5b83820a2c062d1030189295e14886aa949b1aec604461f8c46187c343829f0b920aea4fec5c9053d274e359866091a3170414f489986b20bec16f880f1799223e2f2843a9027223c4e98899050a27f2401c8d1100508564098215044608746fe49cb899a136c72d489394ae2932447c89305220a1c447489393960a244494e5b8c423d7a72cd113005241ac025827a9c7f27fc44d8291143d38ee109821f1cf109f60eb827c8e3b07043e243ef885a0fbc213457d83820d92137c55d0afa1c741374e27a206030a521c59d07d90d8e5218f54817f070405f870d06c528ee51d8ec91dd2106c6db48139d6a204c7094def8682405a6d0c5c91b1312843344d859cb61852671c67d0d0e181a378c6870c8e0a7a1b0c6890cfa161a021c0430019040635786f106c103ee080800501f5332e06b80d51de524fe17182d7127d26b63e389ac91d709cc4ac480991d62022656c41b0f9d30f67658d6307523b625d1c9d5050e27fa0a9c4f702a52bf61448ff092db13e44b648f582f223d257ac5e71c750f8e2f483e28787157c1e14af389e62e12568c6271cb121b62f88cca902b14b45d1433f867e4322089c1170225085673782151c41204e10b8e64902317ec2ff8eec887f10fc57e480d901a2054409480d901a2044223886c901b113c4064915922a103c2088dbc958f033412d4a878a5a0e6a506ca1b141a111c4844a599e9e41a420883fb1bdd256e4ad8afa92b3012c4ac4a519f461d42521cf65080a37e2416c82d1a8129066b182171a9d28ee51d8dbd082a36ca51dc419082e3b3a4adca3b12b610f44b14a3b88962bca475c8eb04fe0a34528466d8cda2b7a50cc6ad20f215f2404c80913f5284648588fd92060a1c47e49d193a22434221890693a3113c508459f8b3e1aaa4dcc44114191f16849859f8f8a167a416ce3d075238fa415c9cd13ee0a1c5034801900220ac222882c92db13c42758e5c92bb13b427984f91ea52566284820a92af0e9c70d49558a06251610b90de9243368427b84f91d9d16fe2c785be922b3b3c2098db291eb00f420f8d9491e736d46db83a51b6523be2c685be91d72b741418a3a9013286414389d08fd31ab46c4473983b63ffa39ac03508363faa36bc5a919c5164e5688f890b251aae35783668cdb2b4c22389488b27164c4a4459f8d5e15f22bdd0710af5164e224894482b306cc0ac443f95ea11144ae43e78b2610fc4ab8958811f08ec0478254878303ac214432f847204f419d8320825f402c7ef812e8617050c85742e187ce12a215ec3471fdd0a5e29683c5073509a648a82911481064624d86608267070c17040a59b0a3d043f483b707663d12013c34704b5008e0118681057e0642011ca59014a0644134854f0686095c0998689184241442b285630ac23ebc013907d0616008c252907509c5009e34083431f22064c1b782eb0a9e3e6415e9041004e0aaa0c8c05d052e064443e42e18112123484542bd8a9e41442b185610d120cf4099905905c2138a14bc297057a015a185c2690a9e1a24099905904ae42f4563859d08e90b8634086890cce41d42cf866d09490af622789b8852f017461e419192220a1449341338a9a096a08cc1d904a102960528931014a266c52c86ab014a20242b286d7156a015c0dd86810d1e04cc16a82e106de3fcc5478a2f14ca0c9419a819509660d4c08c413394b21aac0528809156a159436b805703762a3c259869f0d021a3c517835302660bac1b78ff3064a0cd40ca811994e60b3c0988619052e16dc1858739032204647dd8aa0826728bc1a984b30d12))) (q (q (ReplayFast.packedGroup 6 0x3eae7d585bca333179c16650fb8c1a015a18dc13d06350f7e25884af07bd41de0e784f30a3e43ec7e44c15a0ee3052261c02f0985465e35d836e854f179c15351959fa20e0a8c9c6870cfa182a617c507185d4646304918f8d0e198a10ac219042904de23c8136a31b05ec2144f77866e3dda87bce3f057e1aec17c44578376115a163c2c7041928660e18a18a083072487f503f839243da1a2c1c9068a40fa797c6bd20f50ce635b83391e5e41028c5c22d025d44461959110a31306740ca8182870317941c05187838a0ca45cb4f73816e3dca7bbcf7720dd4616176836ea307132c26a81d087db16941f64c6b8a8228625e0cbc118d541de1968990982b30544c84897912e0a444fd4fd394ea2a1455c83291a4938ee32a864b0d3537fe27d915e8397072c1ba4d8f8b420fca6a9c33b20ed34860a28fd2974734841da8b64943f2e8c50f4cf5876a0ea467a42199c7608646ff4d3988be18c2674ce031b1e0ea4453cce90426229a674cd53044234e2505c3b3075233a2417c48b090a282a414d18313b520964178825050e20a28c1c9e7050e27228c0c31f18f145fe8368606a2fb1494293869a9a573ee4695517993b6224414289c8989f288450e844f121d28f651e8f9091cb132c627487fa2f2239243cc879051e0a3443f517b89f616742ea48e5950a239445e5179a2f222c414789daa2f30a34148889095bb0a3446348e191c20a2c56e515f9b16138c2958f849afb11248af490b9afa24ca443c88712152b66570894f088a2b628bbc6450c9610b28bac64f0caa10b28b8c5e722d31acc30750918a4a14ac84851619212286c2268a04a2bf24142278a08a2bb10443e7515195223f848a85155882237da29ec4cd0a790916122856b212145467d7827694cf299c49982d915092b3e567896308962c224a5c41118f9221e443828b129521e643c89030522242a716c3e5023e38b28a7c60f0d6617524e7c9cf088a2842727c87b12db112c452495d92ba25b472784e71c993cb62e085c709c538fe1a09038971f1aec5c74ae3923a21ec2268802959f2ac422289329147229443d84451145239614589e6919f38fc472828f051a233a472c8e505162b8a503c8d7159e281a6e9cf2d1b96103c6e94f2d8822104c796514d95223eba567c28b159d283e147829113ed28364c08983089e23a24e7ca0f139e0a1c4fc49d193a228328a5cf0507fa3c32439cde10816376a003c25f0a4221cc00382349d1b03845f54e0b9d1a086c1108e0a9d1b39741098e8c946f28dc140827f118d28de51b828b11413a2e25484a71c0b1174214430b8616129a701ce051c06086c7264e058442084c7414d8f9b1e08841098e8a9b1f395c10d8e04919b136c6c748a78436352a3eec7dd119a229a51ec19704f52336140827f1199229e453828b147937fe71d8dff043638da71dc2211c75043e048810ea293159c011514384b601c4129513f8a9e094a89ec21f18fb13e463e51038cb22eea880c65920d9428622788fea1371794307502f8d66198c343829ea02702ac13d4e2d8bca10e26c0c445124d2a064938d8100ad210649388411506111455b8a7e9083249c02e89db14ba412c17982dd0996142c71680571506017449389db00b2210441f8445089618343078a7f14fa1acc21a839915121074540847b1e323acc1108e349c5b249c6c0c44f150503ee71680fa8be317c46c04ff98c5a0c8a6c7c23d1b1d3fc61e28ff89f1f3ebc12a46eb883a1baa231c53108c60e827b5c71510aa0e72386c077078e0e72375c59d08ba0fca060c70d018116060da80890bb1053624b858102ba14e4375814d04a53476193909a9a330b64143859e82bb04c4195815c879f120c1e74d09899a4402676c0110072428265fc87d00ba23fa65ec291116932e681785ce9967117459a4ca786863e42650c0431e9d325e25b8f8e9927133c2a94b278ace1f5635a85868b670724881418b885a2c9421440d781ae1f542608b26818f00ec7f840c18182062c063411786a2045c379453f8b6614fc31e47ad874e1eb2633c6bd06dd310e1a18fec94931a845244c298d760afa605c4cb09aa17522bdc57b20612f4e14781e90142157480987de971f0bb42f3860e968f134c26d82ad02412cb629483a080cf019c5964b339a3206ba4d1c4bf20a11e260bd825a8da713e42768f088da313c427584f51ed51b060178fc90da2022a25fc4dd09a2154a13ec1d904f90a9e35c82ef0c1d07ae1ac811d1a12179c16741dd8ee605fa0e8c9010b0d019662181d1197a019465f86970d0a0d6c65c85870aee28c20e8c065197e0d5c1ad9167194e07441d78b4683a302040328cbf00d20d6c1ab9167194e0eac65981790411019625f8c4306ae0d6c6148cbd0a5609341238b4717a600bc00f801d0426077437d87030dfa1b4c36282a718ce07443c48bd3005e0d6c1ab8cbd22ce329c032801d0426022c1448cb91666302a0e8c35b06ae32f48b38ca700ca0dec192801d03a206641ac8355171e416c0a880d501161b0414281eb134530a65e984bf192630a41268c96854f0d5c1ac82a6992f2d1c621801d042600bc0ee86fb0e0e2cdc6504c93864a0d5c1ad822d04a202041578c670602289225fcc431926092c00e824f168e2f4c64b802f097e011465044bf9852007465e8213097d32f600e825f1851) (ReplayFast.packedGroup 6 0x6de05683410a0a02b4192827d036e1fd43fe87f30966157c358908f0ce21d2c3a184770eea1bd41e1838d02321ffc243847b0fee1fec09f8c9f08de1fc41f08433222906de05681b70c2e0cc41a38874866302b4198834710cd0cc613e80ad064a1ac45c5908f0e961dd419886708c2f02b41a38864836f02b4192827d036e2184352857d0e961b743c541b7815a0c940db858b891619c20dbc85f0d46070c319858b036e12ea2c5c79b1f2e390a282c27d20d61fbc142883e83a70264828418d84fa157c2598817036a2164056832506a60d2441f82ff193e0a14352854510921d2c3a187450c2e120c5c187410eea40043d287b90c8213bc84183c3031a14142c581d29f3b02245c54627815a0d1c4d143eb8c4e0fac55d4f5789f63d5a21fc3e90206109a1f3c3e70df210fa377c0890ddd05260a4862f220a0fc418f4f9589164062088c14902213e4e39681809f1b1dcc0c04f2d83ce010c8234ef3816a00a22d8c1c30b6117a621a8ab70bd20aaa18bc31706913b6606e815f020d3b4e34786810c1131ae2458c6a8a370d1c0c345198a3612f428c43818702457a6ffc3811bfd3a461c08f2c9ce70e0476c4e6f8702460a556c381155923361c088cc818f0e040634e638702448a72fc38121e539661c090589b4b0e048644d8b870242d21ccc381073107461c081d082870e040a141dd870207726a7c3811cb11dce1c0877298330e047794b99870242da549c3811fbd2a1e1c08fb68e730e0439c49e98702437226bc38109ad24061c08a9290d70e048854869870227a2054c3810151216e1c08b9890870e046c5472d87021cb2406c381120119ae1c0866a90170e04808476387023f12397c381200506261c081888dff0e047fd45f187023e4a271c3811f2900a61c0802889c30e0427143db9f5e3dac54386fe8253169422f83f4803702b401280150252006c6cb810702f605dc70f8d3b0766385a00dc4e1042202b4012801b002a17c43978f9d042e3bb402f810709ee02ec0a5817707b6358a397c5f103ae08440568025003600547378da509da017c08380bb029605dc6a783db80c61b02094c4e104fa076c40581e907b6085c4068ea51dda04a439787631fb63b4a1edc1db1c4238441ed8e24901b00cc10b8ea51dda163c7da812909ee111c7d5480b83b6075c6fe8e6f1cc639cc01985f7183113860eb84e1042917c60eb81d91d22085c72f44e183ae08440ed880b05f217c4268c4e109a2137426c880c901700540eb80ad1f1a197413e81db004a1724086913f03d23e744218e1f081a216c435880b0be211144344843842e210c772513f83ae39b46d28843881a210a854c7cf1ccd41ae1a080ac9f3b365c10b8db89f1b084400a801b00be03341e889a29e8f02b449c8347103132860198c198b1e3e6260ac01d17da08745e64b9d8342467218dc4cf0635075635081d496c7102c7a34a578076466a412c35d1829207e40f882492c300746504599896e16620c8c6230321055601b815491a301c4854487182824712431c6bb230920ce0e28b629043070452b48138bc223422ecc38104ba09f483543cf8372258218dc4d51f3907561448f8c8227075408941d383a62e720dbc48b10c904661a380ad836e0f3c18d80ad1f8e046413e81d910961fbc42788130bb104660ec827d0fe6218c08c8253010214e443086ad236917660e2811904a602042ec481f84fa09fc141886290271ab442743cfa27e02b218dc813036f033408c414d836e123c0a641b7903e11ec410414d890621c2056c0ad10b204640a680950636020413e883d0fde02841428c18829b1a9408c80811066205c0db83cf1092327c0a6883c90670cb440b40ad907e02b40ec88332395176629c85d8a3a70bc48cb430383920c0a419c6bd057e204a3fcc08123a509f641981d703b22fcc13e443388661fe213ec83304fa475c1e951d988fa19c28ebc1d703b20dca099c1310265475605180c4910f0b9428788869cb70b8c72d427d816e15c413e43cf83b2094c128853901020f3a8e9c53920a147462a790cf20a1430e30c90c29273076c0ec833d12710c6e0ed81d906760c6a8e7c48d0ce147361a1913f83b244fa056c1d90d9e02b48e5c4bf04a547260dd812c993f052464f4dc39b860fec1ff8dbe9b87370c2088f04a38f46bc30685e705e547161518322a38705e48e0c073214d46fe2c185851e9d46f628184ed042e145a8ddc4f909d638828dcc5e30a193d1e20783fd1e8d3d2e205840907f23d2a6aec32b1511327e0ed81d90c5e0c8a5f1c1b9091a022464f4813a19e04623eec7dd10252b7654e832d1329035e0a880d6941f357476283b51db5281e5038a0f15ba2252443c6af17c521e643c8886a36f0e042e185cb173146d60e185d8a3670bc462151b18d7241ea3f6c7e5033e1fb28d7c6b90c0d46b62a98252a3571e2c83387dea353179c16851a79f0235ca76bcee70f5a3b5a8d2c6870cc9467e7a68d87075a3d0a477c7790f9223ba884c6b71811056e195815a900f44243cb4381900e0e048cf8056994f1adc65351a39bd6376c1ff8f469bb30fe46ec514b9d563abc1d38eb69e2f452c20783fb1e2d42ae35280c4909b096c12a8335048d0ade27682b6908f42ac2534807908e21342228806a3430224232519f909a113c403519d83461a6a8cdc4230219)) (q (ReplayFast.packedGroup 6 0xc396451180061b6a264c0030b4512e6001900e896f000c3f344b58006411a255c00317110e4e001866a871f000c405437d80063f92184c0031f6107b60018fac835f000c34d41ad800606ba0d4c27f050223220d1c0030b42300207dc949087a251a07cc0f901f628142228a0281f7112c4dc40f9920a241c21e890880873064305400d89d216f463f85168007068c07c873509920c2434a8683001a03ec0218c771f421fd41c98b7b0ea61b14001909918b1010e07d81a301f210c426483090d0612dc3488be7035205e41c9837d0086181c3c541a98e6a132418484b503da129207dc1a301f210c4264830901f60e4c39d8fa116b903ee39a81a301f210c42918043001a03ec5fd85f70b1103ee3e7873480870034264830918ee010c0d68be680071cd41be803509d6000c2648309096a316425385750296144422380fa834700340d481a317ba06b639a821718f9068e39a84c906121fd41fd87f881f31ff41c780f9096e1a0c348800d034612ac29190ad15e206b43038429161603bc2fb873b16e906b6006873509920c2402184231fb60e4c361875116f5068e006873509920c2425b81a318ee010c6738fdb0d861d441fd8b7b15e2108c1c941a3801a1a0c25b86910c0e33fc2fb8b0a81f31ff41c784b703461be400680f9035a27445b48be0835b1cd41088c7d17c103e625b81a309a21a0c25a84b917620e6c26684db01f201740e883d281f312e425a8735096e068c1cd84d3073a005c2558bb117e2003434a81ad13a23e1410580f904361eea0d1c6830d22183c3fe838f096e068c53f82f105da2784531868b0d2a06b425b827b145607a407c468b8d061a440f380430c0d068e25b892d037e12d454f82d509921a5434581ad03460d743588d2509760c943ca87710f0a1bd48518a2b14e209ec18f822919891ff625b84b915151fee1968d248a471cd426483090fea0fec1be8c770a451fbe2258aa0871f12dc25a838f153d1cd639a86830d22181c39a8cc9226e00323d1c5070f451cd625b8bd709920c2439a8b4b18222e4c006804300061ff239ac4c906121fec2118b930e6a1fba3fec71b09b91fee39d84b707ce1cd60068003008617d426e8bd68b13162439a47f998ee33423fbc6fd0d8a342a3fac4c906120df43fa8cc917720fec7d08d128feb0df42648309081e0ff45c98fa119611fce27a8b4c8fe324c421e892c8fdf12dc58747c586820bf23ddcb3b076a31823c5c42907cd1dde1fd8c7c8e8b1ed428b4743910a220c22188888e83003c53b471d8076417236fc4310d32456489746d98076041a34cc4311fb516fe27b85be8b1316342c7858917cd185e38282308b1342045e545238e762d7226ec0331289132629184c909ba0eb462c8cf88a472ec430b44dd899232ac1d98c5916ad132626484b9096a13741cd8cab0992137400684eb097212d41cd8c51000615d45f08221006e458a264c52307a21322291c6950d06161a264c3a5075a0dec2ba86990d2a1a2c3418691001a000c26484d51696311c2868f2d17ae093436f8cc9039e088461685150a461eac3da87a30e0a16343958cb1199a0e4a264c3ad19f200340018119074a0dec2ba8c4717ae09340e784ed044230b428a85230d8a13242c48a86850f26f41438ab489bb134c26d84dd150e1b6236fc4e909da2fea36cc683099a137426d81d08c2f12d425c90050c2e330c1db8b4a8c2f0ec41d98b6e8bd3122c1a6457f901e30522bec8431559157e0088ff48a0b00e436344838916349223dd1611afa2824225890c88df17a408f84368867122c23f8aa8850f266c2418aa882331fbc08c88590866213c0568343107e0d1c1438816886702b41a391d0823310cc13e87ef0512046442744338fde09f405080ad064a212c2c59095107e0d0440b43c3876e3b32143c6af015a0c947ce827c82330f2c08c41b78386030a0c6c6ad0afd053624e83a0823302b4192827d029a157408c81b705120284143818d0e3a42941db8670850f070c05082890d5a1ddc3b886df0f2a1eec06184bb03a70edc7e7418d836e05340c682872112046413e86ad03a61f0c7e783ab075e1192198c48d23410a1e14380ac83a709f405681d3050f219c1a1885e83a7070c05082890dba030c356879d09760eb484441b7831a02b43ff81b706861fca0dbc7f5023209f40a6855d015a0c941438671211e07143e2874b0eea0eac37a418d8fde053408c827d051215740e18c6a823309f40a6855d015a0c943f78289014204640c68860823304640a680ad068215d486789a2823302b41a181b7015a04641a3881c823309f43f780a1029a0a240db855d015a0c9408c881b0d5e1c74852857d0e961dd41d79088836f1ff405681b70686053441f827d01420a242ae80ad064a06320dbc14d10ea2bf413e418d8e3a1fe4852414d836e074c3f7884b015a0534198818d066a20f20c6c85f10ba24e40c64331815a0c9413e8285239d0536056832504fa20647a38c9f066a208c40d814d050a19c20e9c7ef066206dc4278021002a212c1e191cd03a602b4192853908661b6437687b908de208c30c86a30916190a237c0ad064a04c48864433838609f405080c30112205a1e1c2ff036e02b41a481b723a2213a198c1b7102e212c3f7884f066247347cf8858866309f43f78285036e213c8e88f9f10c9) (ReplayFast.packedGroup 6 0x133626688cc90b7084444c431b89b60c6a40bce0910b51a7e353869e8ad315a440b4e099c12046273bc05b00aa017408c8028896b079c25a4d198a52062a650c55d1a31327e14291aa8a7f1a9c29f40d78066035a44cc35511312dbe6d78eab1c2632b475c450582e6059c28249b38a9a0f4408c8a87101a1432288c6d901ba1442249d0db092626ca51bc5031ced0a9670987cf1d5505060a082a492271024489487396de21ca489c40f193d0a2e4e8874305160a044894895946e22524fbc429085a12741fa4895912a27da4e6cecf1d42385c6508db2912b225414289cc9dc7307c4fd4d2992620b8c4f24a4b843e2f0251fc2cf1e5617c2489c913149628fa105c39b073a134c00b820a86230954188825a85d30ba45f34b998952129c23084289673111c58649ef9e562e62285c54f0a15278e541893105b229924e1c493138612444d94321874e3c3a152c0ad054a0c82073c0e7035924164f18904929f317c1da8b3892770b8c16b893a828b007c0a28d288fb727bc4a747c78f8e2a0a249c493092e2bfa352c2f1069118fe352863f0fb50a9612082a5063d119e23384a69abb35745364add97262b7453e4e6f89c610e252bca1314ae2ea2662c6b51cde161c2b08cc49da701e41234cc9999210b2600c6b91802161a768c065141601a2403c6a3100e12ea5b5c5b305e52a2e2f291688a172dac35a8a8b220e39bc28584b71d2138ee17380569beb034406581ac97972f2c0d74df18d7239ba6f3c1d70d0e23742554093983231dc32281ae811b02340498028834304fc0d04d8f85ca015a6bec623035d318634486669583012c8dc41a183422e7409e8c60896b007425a437b86f641da509c0ad030a061c01d87729403067403f85f092ff11e4246897e9303122c4c0431d8642050441e831c80cf019c03449fb86b217c401481ad01ce0b4a4f8c5290efe27c459981ac93e3050c85749ef94020b745604909921227ec16c89f093c727dc16c89ee9207240c4fd490f9426243c2228a1c93bb10b4214816908c2129a486c4b9121925ee246848512f5260624b8980826f27644ee89e5139204dc4f142e985d2015a21bc11f086d356e1f184e11a6b17b42864d33894e463425142e985d20b944934d2b8ace2562520ca411a75344e6ad83a91da133fe0568e910cc533e60f6858908510bee2f882fa99cf12143384cd1815a00a25e3cbc7075e3c92666c48d06993326094842889bb140c26e4cc59d222ffa661c0351b2d32de1d98eb2911b06ec44649f983922d0a298c531079110de1f284369207240c22289f885c30b842534cb19236292c529469f8d521a7c58c4cab9be2244264fcb6f1be91a4603983c88c531a442d0842886fb0d5c0d7837d0c51325e34981a7087531fe68a83a519dd31de60c860690cb08ac025822b16be1a4c4324c558c5e3152630c72d0c61316660c91ae98a313ec3b885d4988f1a4481d4b698ac22da2599c017166517ce18481070e82007c05c41c78d22174c26585f28303071c0c040cf8d0e0c5416940c9819e03240d64c2d91ba06ba00cc0170031305654883d298030bcc6114bfb861600a25f8c6b30d052786825821491ff23fc4f2844513c12f9e47f8c3313c92f8e0518be2841b12d41064be19f8611ba5eec5270c5318a42704bd7884a0f9a00cc00f00312f2e64b85ed09c122b6458887d05b222b25dcc0fb159b2b2c5668445125503ee07d844b08822b4a5d8c3d103992e4e53e8a9d09062a5a5c4c057126e43bc5354b83890a3492316d09d064618b427047678b121d9a5bad0c11bcd27066988d35074e34ca243c9c7090e27025b7c411082610347a848dd8bde17ac270474391ba1d0a358c1610d6115be0a184728ad7097413e856f0ad62da67318bfe96bb1acc12e827d0c06051c7484b578a6206ba5a6c0571256113c54b4b4b8c0618140d74b3b8a561382428c85122612cce00f8126961725848154aa1816e0f4a54fc0750171298e53185ff0bf63cda545c6850d2e161a504ca091f2129de61185a694c73bfc2fb8efc947b01ec3bf4a098cfa0c7a285ced30b4d0b1e28582c68597079c00e855705961cb42704a0383ce00740d685f10d1526f610687730be206b200cc0191a9d26e60cf8197030526b60b981670359251600480fe927321541e9490d824e06b2152c2a509c10e3e60c838e920f1adc51e48c98c9e1a4243ac3c907a5219e114909e90cb1ae481a82a7096a083a430cb5f0c1a13ec60c485f81be00a242ec8b510fa03d4445485985020a2c513484f89ee2e02425d10522cd21262718436907f1e0c228483d8aae0aaa411c991135a20942478a88903b362c239481b8b6e3b8c5f44819835e19841ab8348823b04740764817872e18ac85e83c8901f013c02681ac9017107452145df8bbe04741fa479f88361e7c8148b2a8fff057c0d647fd8872047c08647f980760c223fac1c9027a0cdc0bf47e7873e0e7429884708f7709cc83e478b835a1dcc18446c7884245ea001c0030d8d141600185048f0b000c7c94771800646fa39dc0031f451cd60018d2a8e5b000c8be46f58006363a36dc0031c751ac60018b32828f000c0a3469b800632da0f5c00303d51a560018fb88b43000c2d0469180063d3a345c0031ee91a0e0018fbc8aaf000c2ab466b800643322d1c00321a9162600190e88a47))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a1413f8a30999346f437bc4ed0ded325e684906c91d7012c475820c99271924671420d8d060832626c2171cd530b635d86cf0e5a45fa4f3c0e10db10f0606f83c085030a044f3889105122722140cc2d05020a3c5184c2d917a0a0c44e47ef88821fba170c2e1085114ce37491c88a5f14cc2978b4a97f70c444b54bd7a23e2d2a5bbc4a108492dae1ac85e70e592c863028efe960f134c848909e95833e046b64abd8ec61832466c037119927ce61889f3082e3da2515c4a921c6129a510c1970791286e5808593051a11ea4a1cc9717951f6e1ac8c2c8c7f43d42a087db05c60b5c4a145179d56384c31f87ce83bf3c9461e85ff13ea088c27681df0dfa1b1428b85011a263b0a4facd3b1c2e0ea470d49b58d1e18c24c4c989094d26ce8a8881e93570aec1f349a59c16380c1da88a6927724ec83f8d648673422c19c8f77094d23f64098e72905720ac404844b11fa31324c4c14308e601fc5fd493b874e24ea4c1cfe1073e0e743158b4a92bf0ed43e78d3a91e326944d588f1136a2ab44c4493f9bea0b14674493d8d4e160249dc3af1ab1241616388eb035d06a611e81a8856f00dc15b48e180fa095a44bc897102103ee07d8904912f2ee407c893f05c60b5c21e893c81f70fdc07d80f9051a2b3a2abc87907ee112c4708897051e155a470c8e1189924164ad8acd051a03e2466c02f006634c2411c13d1da5207e38a908b22cd047e21d8435023e1baa408c90512762af416e892a8f1b382440f47218232017c56084e08e3704641bf86e19ee60f4a31fd0851d7118c62af814f1a9e1f722abc28d1195024e35980928a2339b477282171c3d11ae7d3913084f309e4765441990223ad42fb8eb8875b260c50d8a21025e27d2186c28f190500b66ac802d1b650ade0188d3a852b3d5420c8f4c84f3399c10b8e1683df1e7c70840aba232012c88b80ab04f106a610084e08343136c649414f80264132015c3d10abe0684015814f0d7a44e483d895f20f9053e1e8802b079606847d7855f023202940a786b9198a41ec2c3856320fa2c8412d414f85fa0ba467240d78446087c3e78eca80570f441e581a10abe04642c285830a56092c2a7854d19a6053c4308c7718321dc45a589b320c2012c02f8013005606a488b90bb047218c41798c5106ba0fdc87380d683530f4408c824b19a614ac2a6858518ee1dc454384ff10c2160c5a58c19136617d42a78faf0aea2adc5c781290402314412383f705fe18bc1fa81ef22f20a540d482b7044239142188e48856f3cf42188f48835306a451542958f9e18fc186414f83420f442af824b19a6153c2c18585188e0a541e88583029e41846ad414f8342092c14a8c6707a20f2c7d785850b06157c669814f0a9a153c2958d5b009608348259117119a135411c863100ae298c38d82df1eda10d40ce819508be05fc7c088231ae5053e1258c670a9a14ac1e88119156e23740d7814f1366155c166414f87a2046446e82b70096053c02f42b7a0c237fa14ac1a107a2157c1258cd30a9a153c29585830b0a046417e82f9188e080c55b88dd032a06bc0948c1f05a6017c830814f80263322094c2c10aae26ca06bc1a107a2157c1258cd30a9e14ac2c283cb1f5e15d4025820d222e017c12e8239002600ac3188455056e053c14a8d451e5237747268d870252035c7a442958e420a541d68e291b3a38f47228d43025203540a88e4901fe10c458386e0829f1f3c1d68129029e0c365d883a91a95053e275878d07060ea43a88d3d1a8e1de40a742b796ee2dfc09482051ab2385c75d80d71d8d07be61e81ef040b1f3c1028e1a83df385c75082b71d8d06c67678edd0752359a0d0c25517ae1ae42fa83d10796157c08c85750a9e1dfc2a385830a9a218463b8c1904a206841798b6b06aa0d7419a83690a221dc45a58c510e7618c454389b307ee115423584ff222e000c12e802b03620c346a2841d176207bc1d487cf1a9507be79e8ef51d3607bc7a44bb19e861f3c72b430d87ee1c841d6841d0f1a18fc7228e291c92383c0f7c1ef061a1f6231fc4eb0c7d1e367238e531c5613ac3c683828e4313b41108720852b391c14a8d8283630fdc5bf8c3d083a06c231fccdb070506c60d882051d1e356470b87d9202a33ca102c7cf075234ea0d8ce1b1d8a450476a41a187a22f5c08c854710c21ae42a68c7704a20c942d682d51832160c2af83cb0efe153c29c8359156e2e3c341877118a2184c54389b307ee080410282c5017206840d681b1176205d45bf83ad1a8a0884487863f120535161d687cf233d0eb66a28d491c960eb46a14d49874a0ea46a44d459a8a391c1d98e548343068418b4eff8c061cb47314d2b87a2046469a84df150d17ae1e8811913de17ac2f78a87220d2f5e695825104aa160c5eb8d5b842a27441e881190a8e15346ad847a97af15342c185850a8e0f442a7811905f20d6455b88dd035e14344d98d8b0b3616846998bd69a570f440f39061223234ac025805f0026094412a85470b0a153446681af1e1e09e40d28f6d1dfd3c3e2c281af0b0a2adc7874f259d5e355c1d48eaa9e1f079c77fcb0b199333241f34dff8abe00ec17e89ee9bcf06540bf4ca19c1246da1c0ce0907012da67048dfe955b06f465041dd815a0772466c67f1bcd158e2b18b688f3f00d43cf443f893a10fa44cd1131559) (ReplayFast.packedGroup 6 0x3e341e6849d0a5a280412589168a5b14b41cd420580360bf417985e7053e005c48a8ab705aa157c1e680d10042007c00882050c4e1c3c2168adc8e1f0bf417985e7053e3a2c387462785fa0bcc2f3829f122a0b540ee8f8d064a23fc5c98c4d13ee127426d839a840b0d641628df500f604ec5cc8b7e83bf0ecc755401b83be00ec10280d1019600ac029801b0d62189c413835503da1fe48358028904f0ba43068801021a036c44788969003108c2e585c9059a2eec5bf4627840a032c06881df00a6006c358803b005630e40f687f90c4e00a2358c03b05f20bcc1aa86bb1f2207b43fc86b1021a17948739127166a39e200dc20500a6077c01d80d101960d6455b81ed021a00a41fb801b1001204612a852f10991aae32485d483bf077c10284bf84aa0f342c5422781562fca106c2f30b8245a410a85e306fe0e720efc20d03be089c10280d1019600ac02c8053079a1dfc25f8763149a20446a48c3d13ea088c355481190223c923b1c60305e60d5461644bf897e152468444bf8bce0d64836865b015a1d8c4fd420d83be089c10280d1019600ac02c8053079a2ffc671860d0efe12fc17983550d7630b410685e5189a03e225fcbf1097e2dfc09c80288e1f313447f44dfa23e2f5c1e28982831710a4216818b08ba40321cecc251e49077e10283cd03be18fa0cdd11f0afd04e61ac85f1033606b409c84a683bf089c10280cb01a20164029839d0b9617241e6802b0efe34f4200852717ae077a1cec3f70852183488f85890052006c4134227844e081402c839d0ba2137c29882f922121c3a298cab707cd137e27d85d309be0f9a1cec22707ce2adc39043718a6213ec1fb8fa50cb60dc417e82e90549089e11383f70056081406880cb00b2014c1e6839d12120be4378881d05d230e21cec3590de2245c166839d073e126c29e46f18a6213ec2138fa50b12196c66842278e420d6410280d1019610a42c48226836306c42fb8c3c844f01640298029156e1342102c119029e089c1aa8205007641847df86d900be072402480470a46168c0b0816320723e4433f86bb05f20b4c4b583c38b6e1092102c2270786081448189cd14421aec48b82cd1b3a412c25584cb09aa1bc42ea4a2185f2283e62185d0939b240c0a783c3040a089c1aa811900560fdc48486bb0b92172c48b89cd2136183c7f983d3183207241cb89df894e0fba4e6c5cb0b86180c4c1852d09ae398c5a591b9222e257e7b98f6b08c634c249dc88f21ce06941e483a18a5a0e82484c2f9207a015c2ff8ecb12be3baa481c2050786089c08c891709fa1c8435d8d4b18ed08161e1822706aa00ac102881d107a240c6ad83d292070d5429385251a122d2c4f9483d8d760d5408c8d3d09a614942948b211fe628841e9481d89f60be429889f3197108161e1822706aa053c01589150e4217d435d8bff19c612ac41e82051256277c53088b5153206ec6268bd322a228a2102c9151a3208144e6472185f230c2298d1010cb214f21e1cab7044e2e3c58742cd859a35641e18ec8859b0b341d883b31ac90b3677383b51ac1089e0158227103a0b347df83d320c214c4611860d127646e42e585c30b53414c12a45318076017c0238049029e1b647df906102320bcc88f85e7183e16a42e585c309ae1c842988b4a8b53223c27e8bff0c0e46e41e48f7d084a16a41fa8397146518fe12a858b9f5e245a166c227103a283c01582cd01ae40f444b8a6721361acc31f8c2481af2adc12d8325207a03e45dc80d719ce34a2166c227103a283c306811907ee172c2e4893b059a095429a87151832439c12d8325207a035c48789030b162422166ca0f07ee24ec113881d0c1a170c2e485cb029e2adc2f3825504b62fec29a9053064a0b3c1668a3f040206546768d53207a035c48789031a52260433840d7a1ea035c4af8e16941f089c40e82f30bce2adc1ac82d5029e00ac49d83d3078a095412d8715064a283c5a58463192611a42138bb917261fbc5c18930941f0a7c48a8b93031610a426d839707e924ee11389179276283a40ec2fd0e1f0ba481e46ab8c1a03e484d91270d6645ea22ac81d07dd089e08c802b1bfe14a43bf83c508aa089c6c18abd223246e2113c2271c01144670a8c7d1d75089e0158dff165a1dfc22a85290a22381411382f28a23053c8308fbf0db209e4520849d07661442113c5290efe0d646ad8ab705aa17d459685391a86344c566895b10661aac2cf87470aba1c3c11391510583291448b8445148d089e16a81e70582089c3e789cc88ab2cb422a852905fa0ba47558d571d5a0adc8dd83b31d662c948808f171d623ae41c184310b1a4152702c57f1b0537fe6ff81df1c030bcc55b88fe8ec713ec2a98763012714240494dff9bfe31365208279187a27d41d48c4c9b6f10242088db69bff00ac1e98f732232445c84f89590bde239436d8b7e9b3b45446a3490b90ba0a3c4854a3194620a341418a268c131acc3044d838c1a356e6ad906c9afb1834618c41900ad27ce32d8fec852b30c44f982949ab713ec32d85c1015a135c0494d4b8a6a09526a4ceab082236ba6a3c2550a6a21326a2c6b71af9350e2948d3d1c0a10b269ec5c920d92d5e19a91668a5b14b45ab4d3188d2109a689ca3b08ba3802016c02d006a00c46974cf387ee31f266dce3f094d334e29e906c9463)) (q (ReplayFast.packedGroup 6 0x10a423081a282731aec1aa85e5224e39e48738c2d083a14b4052413780420f34029807900fe072c1ae83550bea0fdc00d802b04ba089c2b58faf20260b1c8258c2d09fe257405d81370526077c3928744826f077c1108bc0824328c4414407980420164029802b00361e3406580d105e601fc2f389fd024200a41e68ab7027201e4128813b06b20b0c18d813680f3202417983591f5e01e46fa82c519d2273a09dc5e704aa239484f82d31402350c5d241398ad621a2090c359003e162409c842681af3e048d38ac1074a35ba059c23b016501fe0908021079a014c02c80d700560344065801b00fe04ec8788c09221238fc33e83ad13460d5440e824b13e22624216413b80fe008406b805900a604841e6802b01a2032c00d878d13a225d442d8215209602ac2698faf04760dc4378818a80ff008406b8059079a00ac06583e3027630248848e3f0cfe268c83190e700fe129c10cc2551f5e029209dc01b0042035c09083cd0056032c3c682e90702014c02c843700520f8c03f91751ce645dc2f684ab028e0864414407fa07610a421683e1174a129c09d8ba9049601fa090c021079a014c02c80d700560344065801b156e0e748788c0922120cd433f8121075b09547d7837193a2292c6724121934623946698371085216dc090439d8f1a0ba44e88975042a08041b8838199f609521b8c3592122062c66985c516d1062e214842d0b1200a411d82510cbe154c4ee84cf00fe27dc7454137862637d206bc0d700420f3402982f900362adc17e835500562744367853d20da2b1c12a89a506d60d047d782c5120a02942338df481af0bf41aa802101a2032c214842d0b12006c010805300b20be455b82fd06aa274426886cf0052035c5cc8e8b127d035e09d83411751008600d802b0316008406b9035026e2e3c35d909b0956086407c41378aae281a06bc0210316006c01580d7141e04dc06b8e3f06e231c4636828f08f50dc623d8b0112160a3c6e48dbf081e22d206bc879119e113450340218316157c015802101ae40d46118281171e1aec7f984ab032e09ec6a3887481af00840c5801b00560dc41ce80d700362adc1f18c431c7e096c12a85cf066a08b426583812096086485083ac873b0dc4010818b0232006c01587dd10f2233c12d8255047a113c06b8ab707c60e042e6864910d6194c4a143818b9e279426589e086e3062c00d802b0502035c216842907c2310c66d4281803600ac43f4021831600ac010860d107a00840c5860d0b86006c01587dd0e3618342e488e48043062c00d802b004213ec14089f30b5d0a0608c87dd01ae13ec1f185cf108645dc8ba8549128500860c5855f003600ac214842d1a320a041e98f730042310c25383e101ad0a0637087dc841b27045ba83af076a375a0c5c02b03160dc400d41dd959e256a0c5c18b03ba157c0158ab70bca449c44782f3032a069c35d8f910c0e16747ab8255066a0d0c29782470baa132c8258c148317053c0c581dd0056006c2af820d05010dc6152830d051e23fa186c8bb10fa111445b42a5956224cc2228aa2850317242e185cb0c0a180c88f811907a6189c26b8bd712be1f74010884d0c56277a106c5c30b961814301911f0abe00ac08c83d309ae24ea0c5c1dd029e157c00d802b041a1aec73c818b050108360a7855f003600ac3ee82f3156e062e0c586e0840b0d0c12d41df9762077c1d383a91b25077e5d88f53075e361a0eec02b05f2006c09bcab701af1d0c18689d080f7088463e40218fea0d0463c401b8036007c0088021021a00ac09b880100f5029e6ab8cb71d5501ee00d8017003e008436c855f01a2004408681370846284c192807b01ae0ba4053413780f635f206bd0f102f61b02053cd571d52077c0bd8eb2804301ec00d855f004200ac05380d7026e07745269035097e325c32784ab041907762e8910905d2352415241378c1a1c8206bc0a700f6006c2af802b156e04dc10283e7206a308c06b8bf1192d04de30683e6814f006c2af83cd0c7e006c2af807b1afa00ac05381370b92172c5268bbb023e31341ce413787ee0dc448440a780f6006c2af83cd014e007c0158d7d0e1e172c2e185c90bce18fc69e88e517760e046908b46823f2c1c69e407b8036007c008802b00f6043409b82fd1002047a09bc01b0abe029c068801700f61ac400f8011021a447c01086d90ee606b41628ab7079a072c36081dd026d1b061a08a1283bb3ebc24e8ba504a904de62689d0823f006c2af80a701a2005c03d86b1003e004488f80210db21dcc0d682c505922adc1e680bb05fa2ffc809863f1242181c0a58061023e23fc520827907661b0470f411f803e0044086817b093a3de45d28c4d026d01ee00d855f01a2029c00f802b03ba0d5403d820505f21d8c301811f121a01e412a411f922e047c166470f956e2c3a03dc1dd06aa006c2af80d1014e007c38782f90d76181c2f085e51efe24343f5807b02760fd4214872c8e1f006c0ee855f040b2adc0e58b0e83bb006c2af83cd005608140ee870f104e0b345bf8c971f5e196c12848278952196432e91428e5b12945bf470f85fa181417985e706b218fc313c72d1a79077617e82050c0a0bcc2f3801b0abe0f3406880170042004401581dd1f1a19743138c970c7d189e00d855f01a2004400b81dd06b2029c0108773035a) (ReplayFast.packedGroup 6 0x82e2e285cd09c1080604b809113dd07b678383ab1e0507ae0e681df8d2a02620eacf0b1e0e0edc6b6408b81163aaa0d1c1a30131072e4ff828513a9068e03982430a6d062e62a84a682eb040c4344121824230920b4c05702c711240a4c44d126104f61d28eda8277401c4b341398eaa17dc41f413796722c6a090c121124e0b5c491412185c60b7452e411f94e60ca455a40fb9bd6468c2068dd881f3244c43940e7961a11044b94003807605bc0b1800281c717dc26e40d195fe401c57b40bb8c9e19143ed40b3928e110c4a6408f833a379a02cc17502d206b2029c84907cd00860a18474803702b40bb90928033006c066801b0072017c00c80210d760afc8654019803600e402f8021003244cc02c801b0abe00e404c8021003244cc282805f0092023c61191b9235240d4306888f029e014c10a80f880a704641f785cb1cc6170c09f9087072e397c60083d28033157c00d803901320064029835905e50066179801b0abe00e404c8021010201a4282805f0092223c023814f011e179c16980bb07e20064059896b08b6225407c8deb1c0502ce010801b00722ffc8d786308033023c01085e7003600e402f804905a6223c2af814f01320204034850501760fc402380b3003225ac09e81491e8223cc07c8279237637ac01a83830ea21d643618705057238646fe86991c390066010855f029e006c01c805f0092223c04c808100d2141404785e705a602ec5ff8915235e0a7c00c8bb903ba20cc5148a9d03aa22d205dc427085a0fbc40d85b70c5e137a059c08100d202ae0b881650359023e00d80390096033402f402b89961c9a010c0b300420be400d80390abe00ac71f80988057023c00d8039005618c460187dc8057006c01c808f00be011c02580491f6602ac883802a8157023c00d803900be011c0258fb30abe160c695828a811f0ba400d803900be008417c8eb521963aac00d803900be012c7328ead1872052c0298daf1a9200d45bd87510eb21b0c37386991d623f0c7ee8e9e8043006c066808f003600e408c855f029e017c2f880210176023c055802185fa0082047c08f0167033400d408f811e006c01c805f0232157c2f8814f016602ee05d90ca819731f46d940bb808e00e40e48fc70b660afc2d1867f0d02307c6a782ad09b6133c12391ac8167023c055c01b0072017c1a090ca811f006c01c805f06b20bf41748eab2196006c01c805f0096014c2828daf1d66105c10a808b98fa384a03fc0e301cd01e669a86fe80b3432c029c03902be05ac001402b88760a2a010c01b0072017c02580490abe0b442f589b4803701641aa8021007600ac03f801b019603440f6810c8057016401086bb171e00ac06580d100a61ac4526402b80b200840a782bf0db1006e02c8355004201fc06580d10ff238fc02c8355004201fc06880cb0ff2014c00d86b1011e0b0c164803b01162adc0ce8fc7029607b405d83f70056268c6f78341005219f43408a1314ae0944030850d083e16ac12184e109ca01e44e8408f81a2032c3fc803b0f1637d40b080ac8117075c162878a80ff01641aa8021007604642af814f20c2017c36c8049008e072471f82bf068206b417c867f0d023b8c00c813680b3008401d801b0056016403f810d01b6223c07d407f80b20a0406880cb0056006c3c680210076014c1e6808b0c1a308c81a84210846449c047807f2372398c89981ed0ff21e2c0148a1316660cec2f38b46811f0084211842105020344065802b00361e3401d9119023e07b43fc878b00522aec599813904160292045c28100a6016406880cb0056006c3c680210076447c179878b058a048403fc56b202501e670188a70062022c36a838280b3006c0158a1b00360bf4140805300561e34010803b00b208544e88437005202cc4048a11089e287a02cc01b0502014c06880cb00561e34010803b223207b4014870f011d0086010807900fe04ec055818b149a077c35d80d11f22068c00d80590395077e015876280b301e409d8021031601fc35d80590d9e03447c88def224e45ec12a8b570952029202cc079027602ac03f818b0d7600840688f910346006c11380590496072e4d280f88347079c825850912c2068a02cc18b0042034403f80ab044e38241aa80cb224e223c2c480490476016401441a3a09612ac26586aa831702ac09d807f00f200841798c23003600ac07d85e5224e45a42ce85d50996412c10a9013105504ee055807f00f2008406880cb003600ac3068ce317fe0bcc1aa86bb0c0e12ac2f085e520261d9c52c80f903ba0a0c16040ab80fe01e4010801b0056072c55b80fa80ff008403f802b003601e450d805905f2302433f910900560f9c23d89a3042a418c047d117047602aa03fc53100f300ac00d807f004201e4526812100f201fc6119035004201640c5813b0056006c526878d06b6089c80988eb023e19fc0479063108223fc14682a4831701fc03c860c827700ac00d807f004201e406880cb03d629343c6805900a618346118029027646648dc896b1cc634842948310827729343c68121027308041228e62826f31e418c825080f3008403c80d100fe072c1aa80cb005604dc09c801f0b1210a43b18810827300ac010807f00f2034435d8059079a072c09c805306aa032c486813b0b921d8c6f790510286277a09dcbff085a))) (q (q (ReplayFast.packedGroup 6 0x1e40d0805d0a720064108822900ee40ec2378325049e092c13b810106aa0bac1b5833506821cec1ce83f709922484016840300ae1c94223871b01c5132629c80570ff2113c378439d899224541ce44c980ae0e7422687f882030b5417b8ab70c5610b423b88db090e1d0c64180a10aba16c4080866c88df01e40d0903b00ee006402d80550452017422d82eb07a611bc7e18317085a0ce403a84930122126e73b8437161d124e08c881b22de170a237c42914b22d3222dc70f05ed08fe2148a5911e2200c296864a80ef01e40d0903b0032016c02a82290422017408c8077018e279c894809102ea0fdc20f823f0682126c32586e1226e0c267658c7d1c4108fe02e80df1ef621d203bc01900b6017408c807721ca02440bc8e7710921fd41f341b19006116a03bc01900b608a402e807701be0f4c1e381b106aa0da41a0830883630bdc1ac805b078e06c411f84248363042c3358bea81bf0944264807d01be39da03bc0770362015a03bc01900b608a403c81a100ba11bc24984c9049609dc24d835506d20d0418483c700ed1326160825088df006402d805508de3e2c06f82eb10d225d2249c01904520174249824b04ee126c1a0810b0db210dc1e2449b85ee247443d8ab72089124e00c822900ba124c1e983c900ea067c0cb8a0889270bdc55b874507a50fbe2e783ee8807100c02b85f71d9e1f3c71244039d9636e477687f31d490fae1fb810b225200445f5877308c2037c609817923010f1624387430512320a18bc169169908fe0bd81cd0611038e7658ecf1c2e038c6d941eb86920d5c18b419390022672049c2f720ba3f2a03cc05d023201e42a88813012623f48dc84d707a502ee11d8e7680f3017403c83d30ae21a3c16a8019004602ec6538111832a10ec58740bb823215441e9856d078a15c434486810aaa152429c8193017627a410584870e86320c0508111191d064e2b881190aaa02ec4f484870e86320c050878d02231d0c23b84a10ad616c433640bb96021dfc2c9407980ba0f4c00c805d02321e2c2a485510452015403c821100ba04643c585490aa2044404080bb00821a14346806518fa250c37c40bb80ba04642a485510176154402e81190f16044402a805b045215240c9850d0db639cc0f583c9103639641f5914483d704640cf8197034a02c40f587f50926060a0c9c1190cfe168c20181930792206c24f9144832706943b381ea822308a412880750c4a08fc73b81410a1a17bc17b40798d6e329c1758fc70326065c1e4881b04a201d438a84c90222126c2e986e706aa01e240dc11922de3962373c7150dce0f9a408c40f00c9017602e80188f1715242a883430c9a195c3c5480984520062400c987132623b4556898e8ff324cc43e828912210c5e0d68317035d02ee05d82f684d309a4455471b98fa0e0c5288e1889270b4c17b44879962293c38d891e8293436c2498149090d1fd686c842c8fd7019463e80408f1b25d45bf478b8fb60bda3bfc8330b3d01d6548825118f21d8c03a476789420f9a3b1d14d22cd1d16548897480eb01d41e446bf9116230445e86bf11651256476844f1335121e2438489092a2c6a396c925089e29ca393cfaf04a11c968548dfc8e4333e44fb407980f22f2a38dc443089e2462378c057145e266c558893d11751b9e1aa8d450936168a370cecf07663ba2288cebb1d82103c28846df90aa1c547b945df89aa2fa42ef438f83b207e4139838e8dab2a0c1488ab082eb04140ba46cf90fa0a4449346c1953232f453e46b1816a083a355c1a111ca13ec1bf840107911a7e0488097005117860d088e50bc2325a348cfd90193439406d80dd0191024e0f3801d0a92154404988fc8cfb295458c464b9a7631f46ac451b8942146a31fc4e1094d05fe0cf819702fd18c61fc8ec68c5718ac48a845a8c57393c401462791ca083a2ecc5d91f0901de03b877e85a7004408685f101be0b4a2f5c5b717922ddc82e45e1964240ea2eac35506ae173e4128d5d1321170e05883c88a13142441645af8d3e1a8c3568b1c816302c477945ab9a8231f46bd45a58d0214322d1c67f234915ae437859e8abf12d4739455783762f4a164c459059113d659584f520e500460088c0c8a6f192c2d28d388a5b022444088c711ae230c55688a08a1331f41c88dca8a0b019463e8bd089c323945dd831a89bf103c1fd8d0e88b722d453e8a291532070422d44dd8892015a268ca8314ca28bc4988aad156112fe2f882d287db188c1f640798d1201e2230cf4b08c112ae7e08aba88f712344ca44759f760f9a233c925126e0ca4493411f823e2a0a230cb631ea20fec7b1445b8aba167a20bc4331569100e343868f17950fbe1f78c7d105905461d481511b3d0fbe73e8f231de21b7c79343ad8d0e1a3c3498bca873b2a74514899515322bf445a438187520ed47b0437180ae24a41738a7a86c705cc0b3873486430d8c8328ded0806377218dcd8b08e90c6602b8a7d05b6298216fce67185e3b0a16ec6ff0cc50b5e16f8c3885930f1c0d642c780da1a42160c07d13650a4e0bc90a685172b5445842838916201a140c1a5140107560ea828107660ed478d42819aee0ec46b9427980ae2a0c173893083db09e40f683b1064109e67858f1b074a3c42122c3e91575090e0da8884844f070c0dc8876842b259c4b9844312ed) (ReplayFast.packedGroup 6 0x202426891b91cc513465be8c46899b11e456d4433886611e455744c985562a0a19cc98109ca2612170cff70e4d023e264808f0177153c05d420385c212a206dc54d0a8e0dfc0ca843a811f133426484d1011e080c187854d01b5080e101819718ce00641148fb3061e279c591871d21ca31e419c8424811f023c00c43e98916125c4cd41b1835e14346c5409383fa06c2047c08f099a13442a3854d0992024c06dcfa50852129c1f08b0e81270f2c591839f00b61b643fa830b01b6129c343862f01260fa2047c4cd0a8e15342648119011e025c0488b0f06fe418a282c09107c7040c73b408f899a151c2a6811907c6023c282837f087514162648b0e87c7133426885470a9a132408c8105161e0dfc1f18435073210ec8248f8289cb123450e44d982060442191c85922f109fe44888b104fe2272160c32300ad06c62c2858307961f6c16087c1036113462648316899b02ec264c1190926126e006860c892715342a38c58890b121454b849115691216242848b153911be35386a1138d111e60c860e883313ec3eb863e880727644f5832913b50c3647d88f6828b0a8c0a2411f854a047c1868b8d145a28d4513918714490fbe2e286450c9e157a08fc8bb126206ec55a8a8314e6047c86140078436001a1f5d0cb10350eb62938536848b1274122439389b237c21b6ce090999076e0ed885e86d7076459d41d783ae26f20e3c67f038d0b2e0eb8a028583076c165423b8d6633fa113cbdd21a506c646e817e830f0414081802882ff0a041674175837e089a0b7c0570de21aa4624844f11da24cc2c089108177003405d411183ce00741c940bb822240e402b82c102fe0dac1b680bb160a05bc0ba8187049a24e20c3d03910fe0464128823b00aa39dc06381031e2e1b020bacea91d723acc08f863b030d05be1b6811101760d6c160903902fe05e40b7849d04a2145c43f822b04e21a6a05dc36d022240e4160817f06d6145c43f81b1086602ec78e83d31eca15c454886c103ee05d205dc1790946094408180ba86db0b0408890391126145a160c1110a72015c81c82e915ca0eb416082a90d4e2e34173c1e704550aa61738056830f113c49b417f86d6044402b90390342046420c887f1126353449c824d0a5608e411d818702fe023c15480551cee016c115877301da1eec59288748507015c13c8ae50582070c2bd8a190bf219cc2ae828314690dae006811106da0d141d68057068a145c1b58c49089e1b521d6c2e91a9a40da1bfc67f07590db6088834507d50aae0e188b082230034155836f0cfe04441b642ab86fe0034155437f801a0dfc6a683ea86ff00341bf83eb80ae224c20c437f86fe24e411d849a86ff042c81b800d16de0dfc02b439d890e320c5c6874285570e7402b41418556050415443e98b9e298c02b439d90fe10621bfc36b089a1b021b5c6cf12650b9e51382e712210c8e4c982e711d90b065ef8a84855b1abc1b38e5b0e8e063c299423f88f212344cc41b191822ae41488a888327211c1a441519116123445d41459ef200a2080c251013245bc7bc82ac81d329c43c98a7e81bb417406e40e383ee21a206fc869041d0376083834901ba3fe203cc1e7003a09448728103072501de070884880eb08e4449400d80f20034292906d003201dc006807505e2038c03c805d02321a0415f80df00aa016c29286890d1e23940d0857301d210b45cc84a721662c3a074c9ab095215ba071c077001a01d402d80df0d020afc03c810b020e149434487f511ca15cc18540df8452256203bc00d00ba300a03ac079001a14948368bff08b500b638887070fb23a5c59b8e60801b01dc03c805d0a72003403a8325049e092c06f8c290676040400c805d05aa084411482ef04ee18ac1fb842d093a11dc0748921005a1344392867101c6360438d40e984d2229443d8d25037e2e5c55986191589037e00c81a100ba046429c821104520bc417786a504ee0d5c2f08ce3047e05147e18e7701d20c8a03ac01900f2017403b80df0202003408c82d50452015402d82ef0ee601d2080c1a111ca04641bf8265164206ac43a4075820230a429c8ce300ea3f0c214862a80eb30a418f862b112610b41e9847709a201d41a68fd301023e6c458410184ee09ec126817e81bf0064006807700f20684472805d02320b54108822900aa016c17882ef01be099459083f70baa141206fc5f500ba037c128849307a5037e0d08539049a14ac2a984e501be3f0c1548239047d037e16080df07ee10a408088930326144401683090c961c944aa815101c504061fb8a9111321fb406983e90b9e1afc2d580890a11037e31587ed0b9e374c3608510801b01dc03c81a111ca017408c83d3001a099459081ab0d55003602e80790232239403b801905e206841778f8b01be092c080817b007601541148277049e08442fa8ce307d6224c184864b0e4a140c370800d0b1e3a8c708853b1d41040636c834901ba18b419184fb19c5037e03c81a100ee00641778f8b05e20154114805d023214e416a80df0202094413b8179012239dc0638103192e11840d8410180ba046401d801900aa01e403b822905e206841778f8b01be1dcc126852b20da338c18f807507a5037e108805d21ca279c08586d904a2037c1fb80dd0a5641b4671831f07dd033e36c834901ba036c067832280ef)) (q (ReplayFast.packedGroup 6 0x3adc78f82211c710b861c083af1e850aae5e389ec850713a42dc42819342123455a4243950a0d34558423f847e266c2408aa8837720cc15541b1906606c40dd88ca83d33b347778ea70f3e36ea0d9cc7d1c45064e0d280ed0161062e0d9824282930a0402181930d6a05241b086630cc205ec021818b03d20bdc0e683cb06b241ec02d85f28503064c35a804306c23fa20c9c281008605240c983c105060b840bd8425067616da170cfd506220d22141c14903260f0414086d902f60cdc1e1419382920a0414183cb03261fd4212804303160bdc10182e1156e0fd426d839b01490b86021828306c2052414082030796064c1708f8f210d0b864f384248327107c0bd80cf1f5e064a141c2810086062c0a480192272080c8a482cd0232107c27e890085030a040f4814904fe141487242818292010c35e906f21ca096a13fc04304b5080e0bb90e483df0c8c13f41e9a38e0bf20a4c0430316116c021814911ce44e20a4c043085a046427e814882ff23140bf88a8836320cc155894883432b446d2418ba20e46ba0bfc1e9113505be3e78ccb072105262d991390406203209ac3b1074e378a094d1bb1c2e13b4765411f803e0f9473741019d9e31f471240df956e2f8206ec3d51255036e0fa8a9081af122c26640b981723b2203cc0791c2e36cc4b28ea080f331f403c8e24817331f470f40a780da02e203ccc7d03de365a021c11900f2014c32d85490aa2195c132804300f2014c132864d0cae154432f85490cb60d0c2a783470032093c1258119045612d47398939045612d40538ff103ce007425a81190fb61684107842508c2381c18c880316dd029e115811907a6029c25a87db0d620f22053c02316fd023e55384451569014e0538053011e41b427d801900f20034115805b00aa2eec472824f0496046406b80db1272083a06dcb8f02fe250406e40d7811e01e4125893900f2092c127801900a6023c00688e5014e13ec5dd822b20da149c2008c9700b6068429c811922da1a0c0bf83d310ea1a7418980b110e203ac270842708ee45b455b916d171e079c08f916d171e224a047c0530232151c4308053014e006417882d50d72151c1088079049e0c9408c85830a122a1c73187710b3a1664033806517720ecc69280d7011e0fec6098d0081af0d6c63e88d5026a291a053c0530936014c08c849280a701e406b80a702160cec125801900a60034115810b02c2079c00e816d101e068447283d3175e2154107861507cd029e02988e503420fdc03c801901ae003411581e7003a093c125853907a6215406f88db01b60cec0bd816d02c2029c5d7868b04f218542d7839c81b701e4125805307a62154472801901ae00341158211049e14e438e80da81bf0fdc1088341066a2ebc06dc1e70e82083c30a83c50e86320c1ce864b011211ba06bc31700a601e406b8cd3049614e4216847701b60f4c42a88db05062dba06dc24b068214e41e9885502dd035e029800c819f062c1a44093850a121a029c01900f2033c02d811901ae024c008912900a5024e2a6822b00b6092c2a3824f0126079c08085830b0a007402a80df0252036c7c641298422052409490371c6a3c1c07c8c7c82532d0c06dc0db07cd037e254833b07ce0dfc5e583ad0869035e08c854d003201e4067822b00b6092c2a3824f0126079c08085830b0a015409481b1084a1fd44f385d901be0d0419d836b206e409c23480d68363016c08c841f05c234ca094c1e7003a15347d284290c522a1c25a83ad08be0cec25340cf862e00642a3854d00f2093c1258119079616142c180cf06820bdc1ac88dd00b608a40d88129174a0a047e5419f8866105a067c5830b0a00642a3854d00f2092c08c819f05ee0d241ac88dd0fb618bc623837d062a129c0fe8d350bbe033c215419f8b0616141e580190a9a01e4125811906aa311c1cc837320ae1c8c0fc819f150e168418d84a708490e662c2858306aa311c03c8369079600641cc805b0be610b21ccc0190a9a0464253805b05c30e6458741018b0616142238b0a811f10441fd8b9e80f30464170808f09f601e42a486450c9e04041f7801906b610642e988c90ae2153c1e944198a92139410543ef9d2230640a34227807a0432080c08f00f2152427d811905c2040408c808f00f20b8400c841909f608ac1f782268833023c03c82e10032193c322836b8456015425a820e85c301e4132c54f0019089e2e9859d08e9040660c916880f3006403c8265011e13ec0d08aa1102d01e6080801905c20994047822b044e07f427d81a1192e0dac03c422780aa189c115410184ca023c64b801905c2099404784fb0a7204640d088e51776154c669836b232e0944115805500b6079c8b685e716d61a740808091044e1dcc73b8a3f0b6e0c6c716842708ee224c08f410199a613ec2a98b6b034223941b58251177604644c5916f020201bc30a841908a905fe2f3817e89cb07e411544d18cfe1692170c00d04cb023c13281190a8e0064430903b0456079c00e877084cb006427283cb011e17d417086c70422151c2ba84d104ca042c0088c510b360e7c0328591094631fc50585190f6a185c0204509845246e2170c08f0232134427286030d7209942cd8c0b22f60f2c2a384fb0b0631445ce82e10636128c76844e589a2174404744d18a8e023c08c85850b06) (ReplayFast.packedGroup 6 0x1c2400481f2821b140418390df0f56000460b40f785ae0e9c1d78d8700d700e4015c2d7074e0c340868f55062a13cc07b8e9b00d6033428f8209131600ac6ee8423021d00ae29c84f301ee094c7658e9b00663f2437d8711046a08dc12e825f05fe3a0c066916f12d63bd406a865d131601b403790cb00ca0d2401581ad06d212a4784840107ee04ac89a402b832a0b1488b820f21fe00aa162c1951d960334162812506ea2d0c1e242098a7245aa07bc0cd0232019403882090526052c0b381731bba12e401980291f92034c37d87030d861b9407b80ff1e7a04ac2208fdb1e122024741410d85ae0e9c18a830d021a377420980cd1bba0c6c2c6858f1e923bd418e820913163a6c030872b0df61c441708236863b03ac066811900ca059c0b9817d0972416c014431b80660c6c0be8d051e510c6e01982091d360e8c7cc837b04ba13fc7658a391d06219c2fd8f08821b0b5c1d38065021a0c5616b83ab074e3d32186c2d7074e3932182c4a1093e1b5a170c2ff0b6d0b5e16b8d8d0a720b8216bcf4307623d741698de522ba395a0e3c68f038d0b4e0bf810c83b3076423041bb837a0f9208fc013023d02be16a80ae836306ec0d8418b8372062a156c16b02fe1ffa146c28d05590b461ad838e802b005416942cf86ae0c720e3c693038d0b2e0bf8690835307640d442b58b92274a158c22b03dd0a5e1b083d102321ad433085c503a109a64048a90840f172c30640f99bc212046fd80f9076a34da07ccdf91b7a12046fd8de1176e368c03d80f9074e37a41fb8a5903d7446c22e84db0e1a0fcc5778588839700dc27682210fee078a027c52908ba2c9414b801f07e61bd426786550b0a2eea026c1e7003a432c026804f135906ae27485190a2a342c2fc8a36834f342c718413d876204f20cdceb31d5e0e947554199881218c20bfc08100ca0ad40d3869703561a140cc869306aa072c0bc817f008200dc10388f509be07ac3198c6303360ac462942078102010400e82130396019415a88f509be31f20bfc1cb02fe0ad40d3869306b60d5410388f5087244744ba4207856a318c408808100820ad46318081055e30dc0e5817900ca00dc1ab8355033630fc8a987010f5216fc31985ce839702041578065056a066c02080370396318c61b8c57082a454c38083b10f52317c2df824f0c7630fa0e5c1cb02ee0ad434686970d0a1a4c1aa824f1031072e15a81cb02fe0d6c1aa8893012a326c342868d0cca17520e5c685056a1a34332817f06b60d540e5820706fa02541c0420780ca0ec41aa835b02fe1a1415a868d0cca072c1ac848b091a025418689a7131a26bc55689c4839722942458268833708440cd417f856a0d540bf83ef05ce00720bfc2b5040e15fc34283d1003a0d64349835b06aa181c648817f03960b5a15ac0190102084415a80650fd610241fd803d182244a468042b587ee1faa12bca89068e264a0f7c1ef07a220a2122c0df07e1080623c847f143907f627687f7170106861f4800c8313117438a41418742007c37a410589020d1c0a0809701220414545818909420c5a0c4c0ad013a418a082c1890cfe0d1c0828481013a12840a080af057a202c0bc8dc301b906260a08091012a020408280af068a12041a3916907ce1d0c25085cd062a07b40c483cb1906064c33681a108de3c6478d85771f3506862508091012e0d1c0568623027e3fbc12281a10052012c268419385220304410418987a612dc1cf4141815e12040ea80af09020d1c24b410589020d1c6c484330c120c5a057c34509020d1c08290370d6646441a38345020a40dc2e085c70312134c3108141067e1acc240866708ee048405789e30a16299c35682bd095a064c12b86e30556245c1af81fd037e29b45138a5d09760d3c182855d056a406a0fec31b0aee3be46b583a91ded064e2698141206e04840568095012e02440b3817302f2134c1e9909b1016064c165822a831312041a28105206e171c1a38da1015a0622057c5c10b8e205c0578347015a210c6d086b3057a3dac0fe8189831245a20fec621217104161a28481068e02b424d84a11b12173404e85c905d229a410081fd0dfe199c08280970122136451f8c87005104161a3848109420274056851b1f06041416781450bd508061008f8305a1133604a8362893745c4298449799ca1b8c12b4493a28639da240c05d008511be23c8b1f154a455a230c84320f9117e442894912362a6c4b7445b9b1210cc14f8316866f0cdc3ea4455962e2b7c4718a9b14a510ce33f918e885738cc1d38e38885317040e844258c4a329209acf89026a376c1d58dd680f328ec03c44198456006220bd1930cc11006108801887eb13dc2dd81e087df0d6488e82f687d30f4402141578c1a055a0a4c3d102910f9614682e306cd030e2cf874b0dba1dd460e80c280a3014400c410d82f21a4200ac015004a043211bc521046d0f5667a873d16a507c628381f087933e1c78383fb1e250f0e3408c6087830d0c48343ad8b121baa1cecce313a506fe0df8931037a2a0a185c30b014906fe0df81c5124d0e6621689ad09c61c821c0c497137d0df633e8ae083e3097c02281f086d72a642a08a9c866f1a0434486628647453c30642dd815a13f416e40ed948603b218dcefb05c235a218cc6d11ca10c56342878685030fa41404313a1ea)))) (q (q (q (ReplayFast.packedGroup 6 0x3e61d68b7a81930a745b6404f91ea3352001c05d02320324001804f01f212bc25680ff1692330465a863702720eac65483eb0296079424c8b910f221c140ab41e5895e12b40a5815f02d61264186878f0eb61de40d09069018e32ba09cc0ff019204e207fc0f9081e03fa0a9c049008e0ab207fc2b900ba0464064804f01f203fc68d8153174e0e9c6758073238205dc0af816b0cd2327418a863902062a720a9c0c901f200d466a83c51a2d03fe02780f907622fd401b80fe8273409407c40ff8272348a064c307019a03245ea80ff060e03e4064815317221cac37d875b1316068603980710341054e0a988f5060d054e18380c902a60b4c5c8415381f203241258caf20d21de43e4858d168a32ea07fc0c901f2013c66084ef060e12bc0bc817d17223254209863901fe32bc47783dc81ff032407c830702fa32540bc8b91009e33040a5841301fe30ac11b8c69012e024404a80ad04c603ac654802920f201343b48c0719461ca40db40ff8c7212cc2578bd5006607940a986fb0e061c04657875b0dca1ea40c480ff113e32a400586ca82af1cac5ea4107896612c425684530f021e0c361875502ad03261838039066605e4064810686670ccc07c840f172a20dc5d6433381f2103c18380cd023200e402780ef006a41c409c8d231a0e0e9c678826307d50c1e0018b490573000c597800301f200dc207813916cd089625984ad15d60f8457441b7896612c466b4003809e000c6608031009e03e40db8d228007000c1da8cba800703e40018031036d000e07c84ef096212b402e8ca3202e17dc3b086c30f061eac228830707ee104c2058211172232d4001904e836f103c09c41a1985641e465441578c220e1a09cc4b1095a04e2027c1570342013c1c581b7179e01ec64641b782ae0e2c02781b7227a2fba0dbc1570716013c07c82250bf206dc5ed82251915055e07c81a11902055c65d41eb86fe439a0dbc46b202d013e0d0838b01f20ae420783e516920fdc640804f192a0d7c0f5814b095206dc2568a8283d703e420781eb17a9092e1fe8cae83d703e415c838b081e32041fb8b4907ca013c64a83d50e021cfc19985b521f5013e23b85390cea19bc192824b17aa30ac017821f07aa1bec3ad907919520ee4027876f195e1f8465d858d0c8607aa1f2c0f9081e4092199c35f06650f5627b821f17090e2e1c58042878b2cac1d6cfd1202d04e609c8b2a871703e41e88bc5001a311461d840118ba17e429d8c4a8573033402140f981f21204696421789ce10048b240f997f203e45b983b5198d011628084b30962085c02281e104da0e2a07cccc70072033408c83a719fa01cc1f583b11a3e0a4c13180f91a220ae420286fb0ef23ffa0e5c57703950e8e1e680428043046401c8379094a432c010437982e6059c1868378874338bc1da8e38873f29f4537832915390e661d387d91b590e3e0e08e2687032a2455c8a35153623021bec2d51c7d0cb619691ce86f71a8487e41eb8bf20fd200ec01d03d5098e00e826281930074064404f803a013a1bcc01d0999050600e814086eb00741d641df803a077a164c01d05910d8e00e836286b700744d64003803a000a03fc01d00fd016600e805886b3007429740ab803a02aa1abc01d1695075e00e81d686ab00743c24345803a1cd218ec01d0d290c6e00e8588862b0074291430d803a12e2180c01d0e5d06be00e81ae835b00740d640c3891e06e48058ffd02b9028e0e082910ab6028c061882080a7017402942f38086094a170cca10c19038e071889885af0f44021907a8567123c3fd42b18bca417a157c043236106a62e085c703520bca130c3930b0e0d842b0823a84a30f4402182a0846b0f4402191068027004c1518a3e8437103c20880f88427372c6cd8db11b9e12046e8857703963732003c7110e0e001a0f9c937065a23b20f7c54f066d06de32f8fec82ff01ac72e4155a286262c12d4069851202840db40678ace300a032c0f71ea501061e8817e803b0074033815500d230e410e804100ca00c4033801d02aa01a461c821d1786078c37e86c516b101a60f983d1001a01a40f741f380d2010c0f7c155129e01920aac06900ba0d6c1ab815522ce019402183d482ab019c00e821b02aa2efc12f81ef0f561c1c59b8bd883df00740f780670436140c032835906aa31bc17b415583de0d641aa82f7003a019c281806502aa1bf4362821b18dd07be0f78067003a086c6138b41179a097c0f941ef85aa07ba0f9c4c3008a32120f7c01d03ce10620bfc0430b0d019e032835706b6019c0348b65075233bc8b3825080d3020416b406780ca019c034817f04c20ecc68a417f97da316c00e81e706b60d5410987cd056101a600e806518b62fb40aa87030dca084c5d580670102079c1ab835b06aa01a4693915b18e603540f7822b02fe0d241328ba282ff0194018814b046a03fa034c01d00ca316c5f681550e061b941098bab00ce00c404081e706ae0d6c1aa841b03de2e8c115824b04ca30d41a4825f02962514261406785ae2d92020c01d0a0601941578067008201a401b81e302fe1bec5b88b3d0e0e0acc0f9406780ce0b5e0bf8068858b191c32884b48543452489c42378c720c0411b426382e601cc22e911b03d61c3426d8398846f098c150423588220192107c05d00bd08261bc87a283e7) (ReplayFast.packedGroup 6 0xb140268867047a09c41398b5d00160c040d781f5038d00564048265002a0d1c1e187d500ba305200ac3470022099401083c30faa003402e8fc704a6005446d40218122238405240158d660d64212824680230d1c006805d1f8e1204082801104b6094c04b86e30e2a0f0c31182bd06ae3ebc08c82fd05ee036c8b3881f00aa0512008c027020a00847e3801105ee12041a3805d0232096c8a1817902d6025c0af8315013a0a6400a4027820a00340108fc700220bdc17e8481068e1f8c12d81f5067e136412985dd22e50046006802109020d1c2e48011004e0114129402789020d1c08286b304c20034010805d04b6094c0bc8359084a30548b94021820a12041a3800d004e024412980210d661704022804b022a0cfc2128bbd0061012e00683590b82171c0ec917306ae09ec32389b8808b003402e8119020a0d6474885c70d6612047e382c5096a109485882d1035100860828809004e024404b810509020d1c02e81191f8e011435a907b220e1f541b082f7097e0f2c1e185f1060a1284010404589020d1c129822d004e024404b8081015e01747e383d31522006473b81b1023201148318437013a2c042c98477069a064c22f90eb08a901166418743090e40840509067017900c62408347020a1acc1308027001a017408c864706b60d5c0188a9306c5009e2408026807f36cc6da83a71b7500c605a83d2805f076c51f401b8d66105a006c105068e003412d801b00ba02ea006c34708b6003402e80430d6a0cdc64c85868037120414f83470865002e13881d680131404734400587d21ae42e383d1023210a2001c0050006002c2088bdb00123362001c003001700146514003801600c401780030842038400d803f02d63dba00dc02f000610842ce9043003604640708b35007a001405882250812013a01fc02f000610842ce9043003600f401f806f02be026201fc02f000610842ce90430036046401e81ad021e138a00dc0e1007a365400d815f02d602340548123035900c60028b94801700145ca803f006200bc01e8003096612bc2588d0707f630441178ed90ea21d6c3bc83d907ae036400580d3098e31d47ea8fd9072a2f242558f4119e100fe5f78031806200145ed4031800a333c1fd800980f6312a002c005005e000c25984b1007201140188d07175a033421080e1023200241c3803f021e00a2004c02f006201145f78bad000a341c00486c30ea208bc47a84091a2d00c600490170d861d440228005005e000c0188ba117ca08bc2048c111a0500c600490170d861d44022800300620fdc210822f16f100c60228031005e00e48948b788063000c2ce8009202e1b0c3a88045045e10247468ba700620a741d3802f20ea346a022c009082203e45f78009082203e427c822f020e1d4409586c3191a06dc4048c1a801300140178003195e32ec80b87650ebe1c143b58009083a23d400e8b91195241e4615824d17aa25741a54009996a32ec80b875f0ed600bc0d08005195e033408c898b00122e440a980c6801300146578cbb202e1d843c1802f0ebe1dac0d08009180e2f5427680330089002601780cd007212c4256800900962e4420684530256017c1148c80806300bc5cd801d174d00260708111214d0016002802f000600241fc83ff1722304465a4009800a00243bd8729202e32ea004c005095e12c47ff80d907b2034c0048b91000631a438582231791002601782271721001625984af09620fec01883d907ae00140044031896612c43bd86c90e521d541c28387097a1842004c009098246541c3402f895e12b4029802f137612cc57680c9079a055a017c0c9005e0ed40c0803100ba03fc021845d1766337c39880f91a4506060f283cd00a600c401780c9096612b44d8895103020ecc07a8ba683cb010c1194181806212cc2568225084e2ba2029c18104660e8c029418180a60e8c018802f019212bc2568181076a2ecc66f81e50942104457c41e5895a12bc2588b0308ee000c2d686750cde128c58a83f7083a3eec893863d01f22b0c58987d312d1060602983cd01fe127c24e8053079611dc064802f08ba0ed4018802f000616b433c86750cde12b45d98cdf0e6203e457d8aff0af21ef431e4053806200bc06484b3095e12b45768053076a060422e849d093e2ba40f287311765079611b8002830312cc25684af15da04fc018823303020fa41e94053895e12b42598aed006200bc06483a903ca2e6c24e841115d100c601780c9000600c41d483b503ca33dc32c805283cb00bc06483a9076633aa07fc02f01920ea41da804319ed00c60188481046500c60f280031966000c01780c9076a03fc01842378a520fa48364031819200bc0188d0d18f6348c06c83fb0eae04e20f2c02f0192000c25884ad0e162f2411181e5196638347dd8af1076a0fec68641e580061c2c5e48223048a0792119c02f01920ed41d98d1a83cb12bc25884ad03c9088e00184af096212b4211842103cb44147dd8b0282af022446f402f805e032207fc4fb07d2440a017cca300ba00bc0218cc0805f32ec80b87650e0a139c5ea802f008a2e14603822310123202064cb49169e03fc594800302ae0fdc20483fb16c22d6c2ce823316aa0e9c064415782ae1b0c3a8822f165d055e80b8b6681b3165406c83de827313ac1c140ff969210445a48b4f16ce)) (q (ReplayFast.packedGroup 6 0x23c49b406380c6214c5984175803e429a0b9c481092505be05082890b6105ae7498d55076a3a520b3cd511cf60ed473a415f890207520abc99311da0b644c7413f874234fa07ac93101ea266a06ec48104a5007620e801c8007037454b86bb00063dc44474105a3660062001c8b5125630a40828335064a2a6400189a9068626dc061c6190151000e54c892b064a000c06183431591030e54c86ad064a04ca001c6ad0bea123c80587950f2e1e8439b86ed0f7204fc53781310c32056c09780c3167e3f34819884514c203cc078912500061f2404f8406827f0bb46c2413d85e24482008c011069104e605090aa820b062c0ba888c81b31d7438940c781763fdc16640b19b6e02c476440bb9dae04f405d4017868607ba007c00f002e07fc4f740ad8a06140474440a7a1b6270a016c1b5011200b2033ccab1451008e0338022812b4524870406b85ca143c44383670cee1802021c04300160364035848b13c901ae03580a680ef072409f8303003e060a035cc4f121e0f8489340438672279423b848d12fe25ec3118043056a2832021c8e90086188c222897d07c211c423683cd147900f64258714803f0064114806b0122025400c810502f205dc03b809500920f4c54880ad007a089c894801f114604e406e4077818e00f403b82f6818f024404a8105003101ae00c815f02d60c3404a803d02ee02b418782f11f2219fc340806b030e031c73783e680ef44a423a401f803e01da0a9c25302ee09520a3ca85065229d2070c2e3028d01462e480e0808f01440234013803e004a08fc6af03750096012811e80f3248403c4147837a0a320a2c207088d04364b18291128d02a62458ebc80d70b1c1e9402d8a820dea003c007005701741f5400780ba262c0388007049e0bca003c019000e0174108803902aa080c015806b12963d4a014c14118f9001e003805d0032010c0148229229500a602e8019000e262c021807109da08440e782f3040600340f086fb0e221b0c38380a91d8a399c7668c411d1e3b0c3be8db305be00b480f8cc904121a6401985db04ce17f414d861b0b2e00a2054cc7d082200fa003c05d131601c40308019028a08a460782f30086080c11484ed042202a437d86fd0d8a0434003807b07ee104410d81350cba174402482f110f5001e0a98006821b051c086815382a6140c12f82171d39054e7428e7f0a02085a086c4ed006e01ec2088441089a33240868da8828f1c442768007006e01ec2088441089a0e64664810d1d0d001e0168f451d02001c74c40a984622e04054414580ba262c0368071003202040a28325049e07b40a3815307a60b1c611802282a7019c7c24147a0ae219415082352292438425384a90b0e439c34e8743090e2e2c0224145931601c417941418822023209cc1991dbe0fec7644107859a041c48b412780ba09fa08bcad305222c2208ac2911595044626584d50bc60c8a087c5ad0c19041e7d78535059104161f190a681bf037c1f340ff87b6451a07cc1390bee3192035c06b1bed02a66eb8ddf0a3e02a2076c00b157103863598190814f08040538a1681b703dc7b340d9905e28742488a0481a724cc2a08936811b36642408dc71b7e37046e281cb1b5d00be1e882d513f2006406983cb046a03648628ae50552010c115805b156e00bc19d808d04aa459c48b8285008902360b8808c805f29a408c825b2286023434f802f147e2bbc075842708e9036616a89f9206e034e1f482d514ed03361e882ae8193153c3ea8377052d02f6234814081773b343d68ec4806717dc019884f21be1c0426287a9168902ce10f910e814f122c50a404981660fa41e881190726169c662856117fe398c02380a702fa12a2023d0cb0092011a053c0b307d2006410891b1054e02d417883d10232169c5ff83930ac2398c4ae85651f520d8488380390406029c2b780bb148602f400f916f029605c439c8bf7026a03ec0b740bd82321a7c09381cd03bd02ee893859d057502d61f48a768167006415383e9236208441e88119079601542d38361198a02645ff8563016618d433d824511a2094a059c56112ba0d84883803907a204642b782f302aa450c83e882302961a7c831831f01a6290c3858bf7026a03ec1c840b19b6e10346d940af8d720102055c3e90d720f4408c85630b0d02a66d58dd503e2369a04ec42b1c5d02667d78252808f011c055408d83ea025c048811903f617c43b9834480df015c4cd8443132d017e11c825280a7174c2f382ef0645013e1e88119101901363f787f08097097413e8842808b19b40598445089e2b5a001c003022d00c600191148053000c3d3402780061b32010c0030de5005600187a48023194c32481ae801b00346618e16801b00dc0198db28017041400680150c8e1944250849f04ca00441a3805d02323f1c12d9143012e05e40b3800b0042009c26584d309aa07443ee8b5d028e15f417d90c70bda03b2013c01504ca0d1c129800d0c8e00a47e382fd004309941a38253001a005432384a1002201747e38021004e00a401187d515c500a61ac823a804f008413283472286017408c825b012e00540b38173061a00a4129800d0c8e128426584d309aa091c19f82a3176a431c1bc8a9306ad00861328b2700ba3054005c01504ca0d1c12d8173012e094c8a1800d0c8e1944250805d0232) (ReplayFast.packedGroup 6 0x150c141404d800a1832025c4810739009e01383bf009a02b2013ca7b15020134542818b150607ec0138a27037615741988c6b1512095c01f4027804e264c05b857103f62a0c0268a850fca002c5368a890c32012c04080a9064a049a025c00b151201340fd8a83150a3e5424587970eda0242013c04d150a009c0268a8503162a24016804a809b2a0c4938a810156112c53e404b90ae29b2013ca830d5a062c01f8325067a04cc5364021891e40c43cb87b90dda1e5439b87a10d460d3c8888b3f0262057430c812f010619042c781130042009c04f80628037001400d403f800a12048174005809a308c01f804d0b82171c027804b000a1724005810b00a602c410281b480a70bc400c404d809a0d5c00585c9021600fc00285c90c3e0fb407d404d890217042e385c9064606f481a800b009a00e40d1404d8b9200fc24085c10b8e04442d480a4807f17042e380b30b82171c05e85c70c8e1acc0d781bd0bca00fc2e4800b009a02b42528569029e3372026c65d0c8e196402d80ad094a068c1cb82aa807f17042e3803f009e012c0d8865d000a1724005804d01d2112c0c380f515622a3c517805313ca03842ab8a8310c62992029c187027a014c54189e3014503a62e385c1007e013c025847702d624cc498816f122100fe32e864706ae00fc359836e807f191c359865d007e171c0a3403f8c8e1acc0d785e5000a002c074843d0f8d001608c85c9007e17042e3800b0d66265453e8005064a0c9c53781470902199c23b8134828f1a0c0d782cf048206f209aca970342012c0278a2923422a62002c5c9007e29f40058995152e00140f791ce8233172454b85c9007e29f400589950c4a29bc1938623152a068423e8b5101be2a6201fc03f0005045e36a818681671204059410d803e0b2a07fc481227103b62408c2081d7120447340df89020d8204cc2f50131034608680fe819f045c0af40c789020b3205ec1b1015902ee2408f2e81233dcc1c68541077501fe0a380ed1fc501e6008825280e72524148811880430d4c0508020808f00442408154802301fc0248073017a008c1e58481220e01e40088039008e08a417b81710122080405d820303b502f6067807e81770924670827680ff01e4063807280f30d04008407380e60124008800b02fa007c0a58019042201fc2e880df00f101ce039807f8022007c0be842702e2120405d8135087e1c3418d4073802205f400f80b100160c942408a990176205403985d10c0a180c1ab8003152e184c05e81bf086a02a40684073890200440be801f016202ec039816500fe1f9c0758135808e071a075c00b029603ac1b581e880ff1204008817d0176007c0b8814b078e011c00c81c7042201fc03c40cf80921f1400840cb8196365a003c02b000e05da008c01109020b54015800702ee388a008c0110686005c063c249018e06ea008c039002101b65fb813503fa3cec7ac83a71eb5004600c824900220cd40678fd700da06a418e812505ee08a413a80490375033e00883351fae01cc124848105aa06a418e8b330586033c0038bf680233f5c00c801106920da41758b330639004616a800700321a947eb8073059612045fb8175220e45241508011145505d67eb80190d4a02b401182c6818f215405640b3818e02ca02ec05d02e9018602e8060840b01744b6400380ba000a011c05d0045080e02e8d9080eb017403a4201818e1a7a0f5c0c703d507fe02e838082ab01740aa41fb80ba13220a2c0c70289054602e815083eb01743fc41f180ba262a0f7c05d0d8107b602e8a9e83cb017414941a380ba068a0f0c0c70415077e02e828a829f01740a741db818e27ea0ecc05d0e85075e063856283ab017445641d180ba21720e7c0c706a9073602e91c28397017443f41c7818e39620a1c0c7028506f60638c188377017444941b780ba2b920dac05d10f506c606384d6835b01748b741ab818e0c020d4c05d0399068602e88b483330174457419180ba23020c5c05d1161061e02e88ba82d7017443e416780ba22720afc05d11b1053602e88d28273017445e413780ba222a08cc05d110903fe02e888281cf017444440c980ba22e2063c05d023102d6876847281671ae40e840ad80ba0f4a01fc0170902081200bc0ad002e00fa056c00b015a197424083d102a900fe05984810faa20540249149001602b423b83d122de12047ec803f1afa0b540a48136816710040248be6815b120405683c30fa902b605680490d6a120406487d5139615948a48481018d02b60238039041d00760568f29076a35fc02e8ebf015a0ec479980f700e60a4c109803509e2039c79b801d016a3cc477e840507061d6438280b31c81039e6568e40816b017405683b11e6603dc0398463102a0d5c4c5800b0ba214f40a640ad89023cd2017c0b5005e2c3a030c0450e86121c14280e6805f006411a805b042200bc1e583d1023212042ba8ab720c610d421d8061012206540d28ce51aea057c81e837500fa117418c816b01fe0e6c0b380ad0a3a097c89d87aa81cf1d0c02280e70272121a0c1c559157d02b628a81ab015904a609483090a2a1ecc3da902d0e0a0e0c0f18e1682eb01cc0ba40dd8686037209dc3490b9e084a09bc137069a1f2a09bc0f5152d039e10a8b11026d034606880e7089604ea0c0c0f7191105de4ab8e16811f))) (q (q (ReplayFast.packedGroup 6 0x6740ca812300c20acc02c8201093a06141928482801300041ae804108f200240388ab700c10026015805706ba0004240801900b62bd403080091a4900ae227800080130c94004801b80ea094a003c001126e023c227909b00ad000600082d50036001c6218ab4800f006c003899b0092061c57e802d145e021c539401b80da1204015806d004e061c0e080490d5e00bc1b2874b00020b542408039068e266c3778477003609e201cc039000100be0008325005e00e601f8278805f01b4240802b805e008a003c37d000300040248187000e009c03686af23aa031454780a104d228ba003c001003208a4003802b15220092003c019126200041788057042200e41788057045208440b48317161e17dc21b810102e60d040034039889a0c2201ac19705c100ce192803e805301fc0c8401f80fa008a00bc5410071000600b801f00021004014401780320844000801f011a00d400b84811c7213c41c187530d8a384c71b8577034d007e00c8001002e084463e8001003e120409f809d0762073471a401f802e000424087cf1c71005e0008481002e103c204801f1e423c5c78e800111ea0ed46bc401f802e00041fd83f7090244b478a83c9225a00040858179076a35c2008c3f70116004400f8d571ac200cc697803b083e359c6ac8d5f0b1a0adc27a4033807a00ca00fc08b00ae00441fb801f1d6605e40468019000208447568eb510a22dea00fc01f093a0094240800b0032410436f8079045a01ca00fc3f70032084405c40118116020c0058011032601140608fe6802311dc02b808b001602440128093003e00448c4842d111e181415f8ad8812711dc005903f040e2b8456c80d703360e5c0f5409188ee031a045c00b05aa022c0488e3f15cd024671d808b81160b5481f80268117020c00582d914d60b54171800b01162adc487408b8bce002c307899f008e023c51a886d0aba079c64f40838016064201bc037008d01fe2a080228013002403f407d8012034a001c009000501ee0048a9880eb002403a4073801207fa038c009048501b6004811680cb00240fa406380120a92030c00914cd017600481ca80b700240dd40598012267202ac00914e9014e0048138809f0024499404980122ac2023c009157101160048b1880830024555403d9012120412a8481122e0b3401d81890a6a01f43b18bfd04b61164231833506220d5c17e82f7023a39da003c3f708021204011803b05aa257406580070c960b341da841d1d86399c70b8ec70d3209b45c0403b821a00ec0858421084600ec4048b23090202948a8803d04a900ee240801f04b605b40b081530076040c21180a500fa073a01dc03b003e010201dc00b0ba2180c00c803b208244ac3fe8045001207740048047019e110403940478012112c21e80d0808b002454c8a971256111408a814c808312043c480c6806734ec6b38d63080200ca01cc481004500de1488190805f002455a8541156100ae00490f9030d009600480ac80473b340128eef1c46008c00c912d04221ddc77040259c4600dc20780251ce200641088eeb0a0603e2012c40f1c4620241898c8a804736ec7668411003208440d9401d868e00fa00bc141000100260048018801b0cec02f4009801a00bc01185750012005c25480a7035a00741088481007200ac084806c801b008c0088009002e037c1e58099004a18d400680e502e500360048023009208d40064025804600440238009021a012411a9189001b10ec1f34009804600240868023001200bc1654009804a0fdc00e82110aea0f2c00680090046012400b8081003a0844017808b019604ac2ff897712e2254c47c909701cd0026094822900110096011804100aa011c11a80490402009458740418902008c1e580492292010434e8251002e08d400e82110aea00bc0f8802b0bae0114253828700d90116873804f00c1008e029802f0902008c066805904b60c941148fb3034a026c548837305aa0b5c34e80bb046a007410885751f5e086421d8bc102f61be40ec8045041a01ec05f81fd1e7e0ebc79c40598046014c01782291f6606940cb83730902041a029c05b0796008c85f856701be120412a80e31f5e0c2a004c5030011008e240825500460f2c2c5402380ba1204011825504b602bc07f90e101be0f2c02d80551f5e08640f6806300b20bdc092805280c712a42538149028602d202ec481004602bc07f90e1046a00bc1e582190952129c8738053808a024c0ec404f836e0dc413c8be30581008e240825504b6159400e82110aea2ff4027802304322f042fa81d71826146446686f6809f120412a8bfd122d012e002804a803b0074024805c803b013c108848100a63d4c02e8011003a3d841d280db04a601c472e81e522aa31f202ec48107963e3c0c040538796120407b8faf04aa00761e58faf00a6094404a804f002240147fb805d003a2e1c29e8149073e0a5422e832080a70f2c24080531dd63e3c07b405389023bac1e5804f0022026407b404f846a00bc108848107962d7c027809500a600ac7c740538302019407b8f61074a036c0bf8cf30951013e7758ecb01ee0ed40158d6280033aac7178f090442120478585770da63c2478085011a1607f43d587b50f621ebc04686c30e0a1ea43db8af303c635b40008389085e10c478288f50a263c1c786840b0c6e) (ReplayFast.packedGroup 6 0x64001800100121ab400780571852474c1928335002620c441a8911130e28942478131004203c41e74013801e015c1788c290012004c144855d0e3e0b9c3ef401380120004008c79d002240c2007c633000612040158065003d000e001800f08ee004471f8341001601dc0cf401188ee0a0411f862301d9003e0018477001212040138291001e004401280b710aa0b340058477000a000424082490cd2005423d4011804e000400482910006004c2458481004600140008a9d134224dc22783b70021004e001814b0501003e009800308ee012c001819f00060a040138013005a002414880030002070c356802f10421d1c37480c50326063c040800f08ee000409680ef151a0ac4245808e805f0004013848b00860b8c49b402d8006001400b8995003a121200bc48d0001004e00081c30006009c004829100ae004c00b80270002015c22782e9199a23b200bc009000211dc3568481068e19a42d6806b0085004e0008057089e000c007c48b126d000e00c8003001200043e8802705220d3416a8d4c80070014240800314c2003c5358013020a0d0c35b8c43203a0be40cb801501d60f040fc82dc802b17342e288168027000c000800920621e843a6800f14d6002c4c78481004e0a445a88d1d064a017c52d400f8006248c007892318660002007c001001240c4001800f002a263c82080270522004a00ac001001240c4001800f107620e43cb86ed03863fac013808723a6296c192815b01e20082007c7a10e9a1e6c7cb8001038600244eb828f1246113c22b811f00ae390c04d802714be021c614857114b63e148c5898e800700040048003004e0a445a8834d05b20b6c0078013802e0022007c32500ae00fc49b40038006003c009810505f2310a009c00913d60a3c87b89a121ae0002007c00321ee0024240800f002625e2007c003010e0004004825d000a120400789d900270a3c03f400fa0621e5c3dc86ed0f2a1cdc0e186ad0c320574888815b025e2cfc1958fcd2066021406a8b3105361c6438b86e50f5203f422785bc8007000400490310f2e1ee437687990e661e540e180050026003c00a805721fe000c1788034804340c43cb86ed03860084079815a802b07dc00084810bb6113c402801503920d0471f82bf04a60b5409385d704e2046c04b81ab1259005600480050bea2d34043872d03f209740008481092a00545c483430d6e037411e81e105b9005639b86ad02ba186459f911100620cac097853f2066163c0c1400f800200248188795000a003c02b80150005003e1a8800f000100561b686bb0029004e00281e706da004c35d8003002b0bc40a2401383ce0d44000800920621e5402b800f8bb6113c5488087000a000400486ad0902249449589290ab600c400a89370c3a0d0c1e09009125d00160b48005003a003c0c8802f000200240198027038a40643cb87b900260c9419d8a490331004e016800f02ce001400e8191005e00040048033004e071480c87970f721204129823903320ca4524400f800a00740178001001200cc01381c520321e843a6802d16a220840078a3506522894488811f05b227245118481064a179c16a801314d2080412d400f805e00040048033004e071480c87a10e9a208416a8b51064a001400e85f50902003c6a682530472119c04582d90652296a007c02f000200240198027038a40643d0874d10422d441928005003a1204007840305c6119a007c2d5065e08e409086870026003c1008258800b00bc00080090066009c0e290190f421d340168005026e261c5a88821064a0b5401b803f03e6055c08f8d4d12f100de16a80571b1e0b6c4bc8d4d131d00ce00080050066112c4764033985205a2016c02d005f0004224805708ee0fdc0258484805b00242ae825d00021204016802700b607141a686710fd240641928795200205bc017908d04d500be013821d005e38ec65f402f864a000401381c504ba016c004855d007e31ac0c8402d80021374002802d185204da016c00902de0002002c0010912058c02b8005005e0414002800100120cc40168001091206e400490190f2e1bb40a583f7032206640e8815a805b000401682ff000212240b18005001215740dc90190f361efc7cb879520021ab4144902100d21f7c8688fcf031a301428184e701b100be12e80010372002480c814b004e016c3388325007e408c0ef4005800206e4004848920321e843a68481000a00cc01382b31fce1d3c410802f006d00160028033800212240a583f7001212040858039095200cc0338a350a8237ca01cc163020a015a019c03302960fdc08580010372002424490190f2e1db437684a9011200e449b808702b204c453c4039890202242a083bd082237ca019c001005b112c0b5400585aa058c02b8001091200240138033005a00fc3598005064a182c5a885e703a900ce004800102ce152c5a88033146900b601380010372002424490190f421d340a583f7005a2d4422581f2805b052c085802705aa06440e881d50a8a04ec016805c805f006c1938198801300040048027005e0d0c01d8046805f000401780090072009a01dc053066a0d0402a8f9f00b100e68e98018805f015c227804e80370cf400d402d80ea24d2004c04f00c60004004844b00f50026015805706ba00042408e2d0012014415888bf008e)) (q (ReplayFast.packedGroup 4 0x9c0e2801d0322002419480c2801f015c0018001000f113c0b540038022002c0008009000e009c001805b001e015c0098017002a02842ae81c30d5a0cc41db826f0b3e079c03782d510da40da00bc48d130d0056356855d014201a41c786dd0bfe1f0c0c640138012000c000800f00ae113c009808908ca2442009c003001200040b78986801f00440078007004e00240008481007e00740288325047e2d42008c003000e009c000800900223fac1988a34802300440098009000e009c41087490f7e1d2c36e800300b600041a686ad03a601a2009c003000e016c01380010bd228d2008c003000e00040e1800905aa0044339855d055228d40098541021e201a009c48b000100460078003000e00040048011130e26844768157088a05bc4cb88bf1ebd0046001800700b600040e18009002231ac51a4011800200240b7848b126e113c045400f8006001c02d8001038600140048a290aba003c6358a9c801f00145a68007004e00140048001007e00741928995002e2d42003c00f000200441a18937000e023c227813d00ad00460078001002224dc00391d31865001e00789370026002400089eb089e155c02b8a6b0d760bb40034011802600240008481194e0724129822d2042004438f4013801e000c0008a35020a015c2278910801f) (ReplayFast.packedGroup 3 0x1c0028003034200042408009001604dc007803f00a2041419280c923b2009a004c0030012120401480078006001c00981b7000600540c8801300b6009c00681370022005a00ac013000e0b54001804d036d004e00382d518860052003c0030002004c00a8105000d005600180150002005c19a801923a6001e0038056802f000c0c88009000204dc0dc81990c320cac05440159852003a009c0030002009c02d801303220acc09b800d001d004e013800300021204005801b026e066419381511a490046001800106ba0cb4159805d00b601d416a893503a90036001800d00220662006c4810019004600180011852))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28522 : (runProg 6 (evenMask 217) (s28522,get4 s28522 0) p28522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h44 h68 h76 h82 h86 h88 h90 h100 h102 h104 h108 h112 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u104 (R u100 (R u68 Z1851 68) 100) 104)
  have u98 := (R u104 (R u100 (R u68 Z1857 68) 100) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4054 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,Z5267,Z961,Z961⟩,⟨Z2141,Z6244,Z2141,Z2141⟩,⟨Z3093,(R Z7177 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z247,(R Z4744 u76 76),Z247,Z247⟩,⟨Z1188,(R (R Z5537 u26 26) u90 90),Z1188,Z1188⟩,⟨(R u38 Z2357 38),(R Z6455 u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3250 127),(R Z7354 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4924 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1452,Z5850,Z1452,Z1452⟩,⟨(R u49 Z2597 49),Z6658,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,(R (R Z7643 u98 98) u99 99),Z3493,Z3493⟩⟩,⟨⟨Z719,(R Z5069 u112 112),Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6112,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2885 u40 40),Z6990,(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4174 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,Z5312,Z983,Z983⟩,⟨Z2172,Z6290,Z2172,Z2172⟩,⟨(R u127 Z3152 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4806,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1260 u26 26),(R (R (R Z5573 u26 26) u90 90) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2393,(R (R Z6534 u98 98) u99 99),Z2393,Z2393⟩,⟨(R u63 Z3266 63),(R (R Z7491 u88 88) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4965 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,(R Z5915 u98 98),Z1497,Z1497⟩,⟨(R u49 Z2707 49),(R Z6702 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3546,Z7687,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5114 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1922 u102 102),Z6147,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2952 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4380 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1058 86),Z5463,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2246 44),(R (R Z6361 u88 88) u98 98),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3200,(R (R Z7245 u82 82) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R (R Z376 u4 4) u40 40),(R (R Z4825 u26 26) u90 90),(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,⟨Z1369,Z5607,Z1369,Z1369⟩,⟨(R u49 Z2511 49),(R Z6563 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R Z7521 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z656 79),(R Z4989 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1540 86),Z6054,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u38 Z2767 38),(R Z6906 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3613,(R Z7744 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z766 15),(R Z5188 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2001 u40 40),(R Z6176 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2992,(R Z7109 u99 99),Z2992,Z2992⟩,Z3830⟩⟩,⟨⟨⟨Z194,(R Z4538 u112 112),Z194,Z194⟩,⟨Z1135,(R (R Z5514 u26 26) u90 90),Z1135,Z1135⟩,⟨Z2328,(R Z6396 u88 88),Z2328,Z2328⟩,⟨Z3224,(R Z7297 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z441 65),(R Z4898 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R Z5749 u112 112),Z1404,Z1404⟩,⟨(R u113 Z2538 113),(R Z6596 u99 99),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,(R Z7555 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z703,(R (R Z5043 u76 76) u112 112),Z703,Z703⟩,⟨Z1628,Z6087,Z1628,Z1628⟩,⟨(R u127 Z2834 127),(R Z6955 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3647,(R Z7815 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5229 u26 26) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2110,(R Z6204 u82 82),Z2110,Z2110⟩,⟨(R u127 Z3045 127),(R Z7136 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4078 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z965,Z5296,Z965,Z965⟩,⟨(R u44 Z2147 44),(R Z6256 u98 98),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3119 u116 116),(R (R Z7185 u82 82) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4749 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1192,(R (R Z5541 u26 26) u90 90),Z1192,Z1192⟩,⟨Z2361,Z6472,Z2361,Z2361⟩,⟨(R u127 Z3254 127),(R Z7369 u99 99),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4933 u76 76) u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1465,(R Z5857 u112 112),Z1465,Z1465⟩,⟨(R u113 Z2633 113),(R Z6664 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,(R (R Z7649 u98 98) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z723,Z5095,Z723,Z723⟩,⟨(R Z1789 u36 36),Z6120,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2912,(R Z6999 u98 98),Z2912,Z2912⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4210,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R (R Z5424 u26 26) u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6310 u98 98),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7217 u82 82) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4811,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1283 u90 90),(R (R (R Z5577 u26 26) u90 90) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6539 u98 98),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3270 63),(R Z7501 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u44 Z578 44),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1504,Z6031,Z1504,Z1504⟩,⟨(R u113 Z2732 113),(R Z6708 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3555,(R (R Z7694 u98 98) u116 116),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z753 79),Z5131,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1931 38),Z6156,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2958 113),(R Z7059 u99 99),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4402 u26 26) u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1110 86),Z5491,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2254 44),(R (R Z6366 u88 88) u99 99),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3210,(R (R Z7251 u82 82) u98 98),Z3210,Z3210⟩⟩,⟨⟨(R u104 Z383 104),Z4853,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1377,Z5692,Z1377,Z1377⟩,⟨(R u49 Z2524 49),(R Z6568 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R (R Z7527 u88 88) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5008 u76 76) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1549 u90 90),(R Z6063 u98 98),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u86 Z2788 86),(R Z6913 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3617,(R (R Z7756 u98 98) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5208 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2029 u99 99),(R Z6182 u82 82),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z3003,Z7117,Z3003,Z3003⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4650,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1150,(R (R Z5519 u26 26) u90 90),Z1150,Z1150⟩,⟨Z2338,(R Z6411 u98 98),Z2338,Z2338⟩,⟨Z3228,(R (R Z7311 u88 88) u99 99),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z450 65),(R Z4904 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1414,(R Z5819 u112 112),Z1414,Z1414⟩,⟨(R u49 Z2543 49),Z6614,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,(R Z7563 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z707,(R (R Z5047 u76 76) u112 112),Z707,Z707⟩,⟨Z1644,(R Z6092 u116 116),Z1644,Z1644⟩,⟨(R u127 Z2846 127),(R Z6968 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3663,(R Z7850 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z922,(R (R Z5233 u26 26) u90 90),Z922,Z922⟩,⟨Z2116,(R Z6218 u82 82),Z2116,Z2116⟩,⟨(R u127 Z3056 127),Z7151,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4106 u76 76) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,Z5301,Z970,Z970⟩,⟨(R u44 Z2151 44),Z6270,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7202 u82 82) u88 88),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4770 u26 26) u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1202,(R (R Z5564 u26 26) u90 90),Z1202,Z1202⟩,⟨(R u38 Z2365 38),Z6490,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3258 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4952 u26 26) u76 76) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1478,Z5862,Z1478,Z1478⟩,⟨(R Z2668 u36 36),Z6671,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3517,Z7665,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5103 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1874 38),(R Z6131 u98 98),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2927 49),Z7032,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4313 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R (R Z5428 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u44 Z2191 44),(R Z6316 u99 99),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3175,(R (R Z7229 u82 82) u99 99),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4815 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R (R (R Z5581 u26 26) u90 90) u112 112),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6548 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7506 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6036 u82 82),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2743 113),(R Z6891 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,(R Z7720 u116 116),Z3561,Z3561⟩⟩,⟨⟨Z758,(R Z5168 u112 112),Z758,Z758⟩,⟨(R u38 Z1941 38),Z6162,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2971,(R Z7084 u88 88),Z2971,Z2971⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4413 u26 26) u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5503 u112 112),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6372 u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3215,(R (R Z7256 u82 82) u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u104 (R u68 Z397 68) 104),Z4858,(R u104 (R u68 Z397 68) 104),(R u104 (R u68 Z397 68) 104)⟩,⟨Z1392,Z5736,Z1392,Z1392⟩,⟨(R u113 Z2529 113),(R Z6580 u99 99),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3375,(R (R Z7531 u88 88) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z688,(R (R Z5032 u76 76) u112 112),Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6068 u99 99),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u86 Z2797 86),Z6920,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3632,(R Z7765 u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5218 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6190 u82 82),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z3014 u90 90),Z7126,(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4694 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,(R (R Z5526 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2344,Z6434,Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R Z7318 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z460,(R Z4914 u76 76),Z460,Z460⟩,⟨Z1438,(R Z5839 u112 112),Z1438,Z1438⟩,⟨(R u49 Z2547 49),(R Z6619 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,(R Z7578 u98 98),Z3458,Z3458⟩⟩,⟨⟨Z711,(R (R Z5052 u76 76) u112 112),Z711,Z711⟩,⟨Z1655,Z6098,Z1655,Z1655⟩,⟨(R u127 Z2852 127),Z6976,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3680⟩,⟨⟨Z940,(R Z5243 u112 112),Z940,Z940⟩,⟨Z2133,(R (R Z6224 u82 82) u116 116),Z2133,Z2133⟩,⟨(R u127 Z3063 127),(R Z7167 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z975,(R Z5307 u112 112),Z975,Z975⟩,⟨Z2155,(R Z6282 u116 116),Z2155,Z2155⟩,⟨(R u63 Z3128 63),(R (R (R Z7206 u82 82) u88 88) u99 99),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4781,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1247,(R (R Z5569 u26 26) u90 90),Z1247,Z1247⟩,⟨Z2371,(R Z6500 u99 99),Z2371,Z2371⟩,⟨(R u127 Z3262 127),(R Z7445 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4960 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R Z5870 u112 112),Z1490,Z1490⟩,⟨(R Z2672 u36 36),(R Z6692 u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3524,(R Z7682 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5110 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1917,Z6138,Z1917,Z1917⟩,⟨(R u113 Z2940 113),(R Z7041 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4369 u26 26) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1051 86),Z5458,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2238 u108 108),(R Z6354 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3195,(R Z7236 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z349,(R (R Z4821 u26 26) u90 90),Z349,Z349⟩,⟨Z1356,(R (R Z5585 u26 26) u90 90),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6558 u98 98) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7511 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4980 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1530,(R Z6046 u88 88),Z1530,Z1530⟩,⟨Z2753,(R Z6901 u82 82),Z2753,Z2753⟩,⟨Z3595,(R (R Z7733 u98 98) u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z762 15),(R Z5179 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u38 Z1945 38) u40 40),Z6168,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2986,(R (R Z7092 u88 88) u116 116),Z2986,Z2986⟩,Z3823⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),(R (R Z4418 u26 26) u90 90),(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5507,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2318,(R Z6388 u88 88),Z2318,Z2318⟩,⟨Z3220,(R Z7270 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u1 Z426 1),(R Z4890 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,Z5742,Z1400,Z1400⟩,⟨(R u113 Z2533 113),(R (R Z6591 u99 99) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,(R (R Z7543 u88 88) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z693,(R (R Z5038 u76 76) u112 112),Z693,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6078,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2811 63),(R (R Z6949 u88 88) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3641,(R Z7772 u99 99),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5223 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2105,(R (R Z6198 u82 82) u99 99),Z2105,Z2105⟩,⟨Z3018,(R Z7131 u98 98),Z3018,Z3018⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4734 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R (R Z5531 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2350 38),Z6442,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3244 63),(R Z7340 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z481,(R Z4919 u76 76),Z481,Z481⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5843 u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2551 49),Z6624,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,Z7610,Z3467,Z3467⟩⟩,⟨⟨Z715,(R (R Z5059 u26 26) u90 90),Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6103 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2880 u40 40),Z6981,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3697⟩,⟨⟨Z950,Z5262,Z950,Z950⟩,⟨(R u44 Z2137 44),(R Z6231 u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3086,(R Z7171 u116 116),Z3086,Z3086⟩,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4062 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z962,Z5292,Z962,Z962⟩,⟨Z2144,Z6246,Z2144,Z2144⟩,⟨Z3101,(R (R Z7178 u82 82) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z249,(R Z4745 u76 76),Z249,Z249⟩,⟨Z1189,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1189,Z1189⟩,⟨Z2358,(R Z6456 u98 98),Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R (R Z7359 u98 98) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z492,(R Z4926 u76 76),Z492,Z492⟩,⟨Z1453,(R Z5853 u112 112),Z1453,Z1453⟩,⟨(R u49 Z2598 49),Z6659,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,(R Z7644 u98 98),Z3495,Z3495⟩⟩,⟨⟨Z720,Z5071,Z720,Z720⟩,⟨(R Z1736 u36 36),(R Z6114 u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u104 Z2888 104),(R Z6993 u98 98),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4186,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,(R (R Z5418 u26 26) u90 90),Z985,Z985⟩,⟨Z2181,Z6292,Z2181,Z2181⟩,⟨(R u127 Z3153 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4807,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,(R (R Z5574 u26 26) u90 90),Z1273,Z1273⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6535 u98 98) u99 99),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3267 63),(R (R Z7492 u88 88) u99 99),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R Z5942 u116 116),Z1499,Z1499⟩,⟨(R u49 Z2719 49),(R Z6703 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3547,(R (R Z7688 u98 98) u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z750 79),Z5116,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,Z6148,Z1923,Z1923⟩,⟨(R u113 Z2953 113),(R Z7052 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4394 u26 26) u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1059 86),(R Z5484 u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 Z2248 44),(R (R Z6362 u88 88) u98 98),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3201,(R Z7247 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R Z377 u40 40),Z4831,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1370,(R Z5643 u112 112),Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R Z6564 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,(R (R (R Z7522 u88 88) u98 98) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z657 79),(R Z4990 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1541 86),Z6056,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2775 u22 22),(R (R Z6907 u82 82) u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3614,(R (R Z7745 u98 98) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z767 15),(R Z5189 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2002 u40 40),(R (R Z6178 u82 82) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2994,Z7112,Z2994,Z2994⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4542,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1136,(R (R Z5515 u26 26) u90 90),Z1136,Z1136⟩,⟨Z2329,(R Z6398 u88 88),Z2329,Z2329⟩,⟨Z3225,(R Z7307 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z446 65),(R Z4899 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,Z5750,Z1411,Z1411⟩,⟨(R u113 Z2540 113),(R Z6598 u99 99),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R Z7556 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z704,(R Z5044 u76 76),Z704,Z704⟩,⟨Z1629,Z6088,Z1629,Z1629⟩,⟨(R u127 Z2837 127),(R (R Z6956 u88 88) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3649,Z7839,Z3649,Z3649⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5230 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2112,(R Z6210 u82 82),Z2112,Z2112⟩,⟨(R u127 Z3049 127),Z7148,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4094 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z966,Z5297,Z966,Z966⟩,⟨(R u44 Z2148 44),(R Z6260 u99 99),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3120 u108 108),(R Z7186 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4754 u26 26) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1199,(R (R Z5560 u26 26) u90 90),Z1199,Z1199⟩,⟨(R u38 Z2362 38),(R Z6482 u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3255 127),(R Z7374 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4934 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1470,(R Z5858 u112 112),Z1470,Z1470⟩,⟨(R u113 Z2635 113),Z6666,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,(R Z7650 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z728 15),(R Z5098 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,Z6126,Z1791,Z1791⟩,⟨(R u49 Z2914 49),Z7012,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3739⟩⟩,⟨⟨⟨Z35,Z4230,Z35,Z35⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5425 u26 26) u90 90),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z2187 u98 98),(R Z6311 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3164 127),(R Z7219 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4812,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1285 u90 90),(R (R Z5578 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2401,(R Z6540 u98 98),Z2401,Z2401⟩,⟨(R u63 Z3271 63),(R (R Z7502 u88 88) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1510,Z6032,Z1510,Z1510⟩,⟨(R u113 Z2733 113),Z6710,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3557,(R Z7695 u98 98),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z754 79),Z5141,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1932 38),(R Z6158 u116 116),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2961,(R Z7072 u98 98),Z2961,Z2961⟩,Z3793⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4406 u26 26) u90 90) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1111 86),(R Z5495 u112 112),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 Z2255 44),(R (R Z6367 u88 88) u99 99),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3211,(R (R Z7253 u82 82) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u104 (R u68 Z386 68) 104),(R Z4855 u112 112),(R u104 (R u68 Z386 68) 104),(R u104 (R u68 Z386 68) 104)⟩,⟨Z1382,Z5732,Z1382,Z1382⟩,⟨(R u113 Z2525 113),(R Z6572 u99 99),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z671,(R Z5009 u76 76),Z671,Z671⟩,⟨Z1553,(R Z6064 u98 98),Z1553,Z1553⟩,⟨Z2790,(R (R Z6914 u82 82) u116 116),Z2790,Z2790⟩,⟨Z3618,(R Z7758 u98 98),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z792 79),Z5211,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6184 u82 82),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3005,(R Z7118 u98 98),Z3005,Z3005⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4658 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1151,(R (R Z5520 u26 26) u90 90),Z1151,Z1151⟩,⟨Z2340,(R Z6414 u99 99),Z2340,Z2340⟩,⟨Z3229,(R Z7312 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z452 65),(R Z4906 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1425,(R Z5824 u112 112),Z1425,Z1425⟩,⟨(R u49 Z2544 49),Z6615,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R (R Z7564 u88 88) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z708,(R Z5049 u76 76),Z708,Z708⟩,⟨Z1645,Z6094,Z1645,Z1645⟩,⟨(R u127 Z2847 127),Z6969,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3665,(R Z7852 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z934,(R (R Z5234 u26 26) u90 90),Z934,Z934⟩,⟨Z2128,(R Z6220 u82 82),Z2128,Z2128⟩,⟨(R u127 Z3057 127),Z7159,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4114 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,Z5302,Z971,Z971⟩,⟨(R u44 Z2152 44),Z6272,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3124,(R (R Z7203 u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z284,Z4773,Z284,Z284⟩,⟨(R Z1203 u22 22),(R (R Z5566 u26 26) u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u38 Z2366 38),(R Z6494 u98 98),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3259 127),(R Z7424 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4955 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1479,(R Z5864 u112 112),Z1479,Z1479⟩,⟨Z2669,Z6672,Z2669,Z2669⟩,⟨Z3519,Z7674,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5104 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1879 38),(R Z6132 u98 98),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2930 49),(R Z7034 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4314 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1045 u22 22),(R (R Z5429 u26 26) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 Z2197 44),Z6326,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3177,(R Z7230 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4818 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,(R (R (R Z5582 u26 26) u90 90) u112 112),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6554 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7508 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6038,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2744 113),Z6893,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,(R Z7727 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z759 15),(R Z5174 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1942 38),Z6163,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2976,(R (R Z7085 u88 88) u98 98),Z2976,Z2976⟩,Z3799⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),(R (R Z4414 u26 26) u90 90),(R u100 (R u68 Z174 68) 100),(R u100 (R u68 Z174 68) 100)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5504 u112 112),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6378 u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3216,(R Z7266 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z406,Z4883,Z406,Z406⟩,⟨Z1393,(R Z5739 u112 112),Z1393,Z1393⟩,⟨(R u113 Z2530 113),(R Z6586 u99 99),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,(R (R (R Z7536 u88 88) u99 99) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z689,(R Z5034 u76 76),Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6070,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2800 u102 102),(R Z6929 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3633,(R (R Z7766 u98 98) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5219,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z6194 u82 82) u98 98),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R Z3015 u90 90),Z7127,(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4714 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1168,Z1168⟩,⟨Z2345,(R Z6438 u116 116),Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R Z7319 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z470,(R Z4915 u76 76),Z470,Z470⟩,⟨(R (R Z1441 u76 76) u90 90),Z5840,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2548 49),(R Z6620 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,(R Z7591 u98 98),Z3460,Z3460⟩⟩,⟨⟨Z712,(R (R Z5053 u76 76) u112 112),Z712,Z712⟩,⟨(R Z1656 u88 88),Z6099,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2855,Z6978,Z2855,Z2855⟩,Z3682⟩,⟨⟨Z941,Z5245,Z941,Z941⟩,⟨Z2134,(R Z6226 u82 82),Z2134,Z2134⟩,⟨Z3068,Z7168,Z3068,Z3068⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,(R Z5308 u112 112),Z977,Z977⟩,⟨Z2156,(R Z6283 u116 116),Z2156,Z2156⟩,⟨(R u63 Z3137 63),(R (R Z7207 u82 82) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z300,Z4782,Z300,Z300⟩,⟨Z1248,(R (R Z5570 u26 26) u90 90),Z1248,Z1248⟩,⟨Z2380,Z6518,Z2380,Z2380⟩,⟨(R u127 Z3263 127),(R (R Z7450 u98 98) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4962 u76 76) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1494,(R Z5871 u112 112),Z1494,Z1494⟩,⟨(R Z2673 u36 36),Z6695,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3525,Z7683,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1918 u102 102),Z6139,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2943 113),(R Z7042 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4371 u26 26) u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1052 86),(R Z5460 u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6355 u88 88),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3196,(R Z7237 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z353,(R (R (R Z4822 u26 26) u90 90) u112 112),Z353,Z353⟩,⟨Z1362,(R (R Z5586 u26 26) u90 90),Z1362,Z1362⟩,⟨(R Z2478 u40 40),(R (R Z6559 u98 98) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3297 127),(R (R Z7512 u88 88) u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4984 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1534 86),(R Z6048 u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u38 Z2756 38),(R (R Z6903 u82 82) u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3596,(R (R Z7737 u98 98) u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z763 15),(R Z5183 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z6170 u82 82),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z2987 u26 26),(R Z7093 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3826⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z4442,(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5509 u26 26) u90 90),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2319,(R (R Z6390 u88 88) u116 116),Z2319,Z2319⟩,⟨Z3221,(R Z7288 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z434 65),Z4891,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z5746,Z1401,Z1401⟩,⟨(R u113 Z2534 113),(R (R Z6592 u99 99) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R Z7544 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z694,(R Z5039 u76 76),Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6079,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2814 63),(R (R Z6950 u88 88) u99 99),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,(R Z7792 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5224 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,(R (R Z6199 u82 82) u99 99),Z2107,Z2107⟩,⟨(R u63 Z3025 63),(R Z7133 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4736 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R (R Z5534 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2351,Z6443,Z2351,Z2351⟩,⟨(R u63 Z3247 63),Z7341,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4920 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1445 u76 76),(R Z5847 u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2572 113),Z6626,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,(R Z7630 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z716,Z5066,Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6104 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2882 u40 40),(R Z6982 u98 98),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3699⟩,⟨⟨Z951,(R Z5264 u112 112),Z951,Z951⟩,⟨(R u44 Z2138 44),(R Z6232 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u44 Z3087 44),Z7172,(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4067 u26 26) u76 76) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z963,(R Z5294 u112 112),Z963,Z963⟩,⟨Z2145,(R Z6254 u98 98),Z2145,Z2145⟩,⟨Z3110,(R Z7180 u82 82),Z3110,Z3110⟩⟩,⟨⟨Z258,(R (R Z4747 u76 76) u112 112),Z258,Z258⟩,⟨Z1190,(R (R Z5539 u26 26) u90 90),Z1190,Z1190⟩,⟨(R u38 Z2359 38),(R Z6458 u99 99),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3252 127),(R Z7360 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z503,(R Z4930 u76 76),Z503,Z503⟩,⟨Z1454,Z5854,Z1454,Z1454⟩,⟨(R u49 Z2608 49),(R Z6662 u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3496,(R Z7646 u98 98),Z3496,Z3496⟩⟩,⟨⟨Z721,Z5072,Z721,Z721⟩,⟨(R Z1786 u36 36),(R Z6116 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u104 Z2899 104),(R Z6997 u98 98),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4194,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,(R (R Z5419 u26 26) u90 90),Z988,Z988⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6294 u88 88),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u127 Z3154 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4809 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1280,(R (R Z5575 u26 26) u90 90),Z1280,Z1280⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6536 u98 98) u99 99),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3268 63),(R (R Z7498 u88 88) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R Z5943 u116 116),Z1500,Z1500⟩,⟨(R u113 Z2727 113),(R Z6704 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3551,(R Z7689 u98 98),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z751 79),Z5120,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1929 38),Z6154,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2955 113),(R Z7054 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4395 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1065,Z5488,Z1065,Z1065⟩,⟨(R u44 Z2249 44),(R (R Z6363 u88 88) u98 98),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3208,(R (R (R Z7248 u82 82) u98 98) u99 99),Z3208,Z3208⟩⟩,⟨⟨(R (R Z378 u4 4) u40 40),Z4836,(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,⟨Z1375,Z5658,Z1375,Z1375⟩,⟨(R u49 Z2515 49),(R Z6566 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,(R (R Z7523 u88 88) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z658 79),(R Z5005 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1542,Z6058,Z1542,Z1542⟩,⟨Z2781,(R Z6909 u82 82),Z2781,Z2781⟩,⟨Z3615,(R Z7746 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z768 15),Z5191,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2006 104),(R (R Z6179 u82 82) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2997,(R Z7115 u116 116),Z2997,Z2997⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4550,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1141,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1141,Z1141⟩,⟨Z2330,(R Z6400 u88 88),Z2330,Z2330⟩,⟨Z3226,(R Z7308 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z447 65),Z4901,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z5751,Z1412,Z1412⟩,⟨Z2541,(R Z6600 u99 99),Z2541,Z2541⟩,⟨Z3418,(R (R Z7561 u88 88) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z705,(R Z5045 u76 76),Z705,Z705⟩,⟨Z1630,(R Z6090 u116 116),Z1630,Z1630⟩,⟨(R u127 Z2840 127),(R Z6957 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3651,(R Z7841 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5231 u26 26) u90 90) u112 112),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2113,(R Z6211 u82 82),Z2113,Z2113⟩,⟨(R u127 Z3050 127),(R Z7149 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4098 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z967,(R Z5299 u112 112),Z967,Z967⟩,⟨(R u44 Z2149 44),Z6262,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7187 u82 82),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z275,(R Z4764 u112 112),Z275,Z275⟩,⟨Z1200,(R (R Z5561 u26 26) u90 90),Z1200,Z1200⟩,⟨(R u38 Z2363 38),(R Z6483 u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3256 127),(R Z7395 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4935 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1471,(R Z5859 u112 112),Z1471,Z1471⟩,⟨(R (R Z2645 u99 99) u116 116),Z6667,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3508,(R Z7651 u98 98),Z3508,Z3508⟩⟩,⟨⟨(R u15 Z732 15),Z5101,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z6128,Z1871,Z1871⟩,⟨(R u49 Z2920 49),(R Z7013 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4238 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5426 u26 26) u90 90),Z1023,Z1023⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6312 u98 98),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u127 Z3165 127),(R Z7227 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4813 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1286 u90 90),(R (R Z5579 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6546 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7503 u88 88) u99 99),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z586 u4 4),(R (R (R Z4973 u26 26) u76 76) u90 90),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1516,(R Z6034 u82 82),Z1516,Z1516⟩,⟨(R u113 Z2738 113),Z6711,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,(R Z7696 u98 98),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z755 79),(R Z5144 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1933 38),(R Z6159 u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2965,Z7080,Z2965,Z2965⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4408 u26 26) u90 90) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1112 86),Z5496,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2258 44),(R (R Z6368 u88 88) u99 99),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3212,(R (R (R Z7254 u82 82) u98 98) u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u104 (R u68 Z392 68) 104),Z4856,(R u104 (R u68 Z392 68) 104),(R u104 (R u68 Z392 68) 104)⟩,⟨Z1389,(R Z5734 u112 112),Z1389,Z1389⟩,⟨(R u113 Z2526 113),(R Z6578 u99 99),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R (R Z7529 u88 88) u98 98),Z3327,Z3327⟩⟩,⟨⟨Z679,(R Z5010 u76 76),Z679,Z679⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6066 u99 99),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u86 Z2792 86),(R Z6915 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3619,(R (R Z7763 u98 98) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5215,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6186 u82 82),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z3008,(R Z7119 u99 99),Z3008,Z3008⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4678 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1153,(R (R Z5521 u26 26) u90 90),Z1153,Z1153⟩,⟨Z2342,(R Z6416 u99 99),Z2342,Z2342⟩,⟨(R u63 Z3234 63),(R Z7316 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z455,(R (R (R Z4907 u26 26) u76 76) u90 90),Z455,Z455⟩,⟨Z1427,(R Z5828 u112 112),Z1427,Z1427⟩,⟨(R u49 Z2545 49),Z6616,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R (R Z7565 u88 88) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z709,(R Z5050 u76 76),Z709,Z709⟩,⟨(R Z1653 u88 88),Z6095,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2849 127),(R Z6972 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3672⟩,⟨⟨Z935,Z5236,Z935,Z935⟩,⟨Z2130,(R (R Z6222 u82 82) u116 116),Z2130,Z2130⟩,⟨(R u127 Z3061 127),(R Z7160 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4116 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,(R Z5303 u112 112),Z972,Z972⟩,⟨Z2153,Z6278,Z2153,Z2153⟩,⟨(R u63 Z3125 63),(R (R Z7204 u82 82) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u86 Z287 86),Z4777,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1204 u22 22),(R (R Z5567 u26 26) u90 90),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2367,(R Z6495 u98 98),Z2367,Z2367⟩,⟨(R u127 Z3260 127),Z7432,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4958 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1480,(R Z5865 u112 112),Z1480,Z1480⟩,⟨(R Z2670 u36 36),(R Z6690 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3521,Z7676,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5108 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,(R Z6135 u99 99),Z1897,Z1897⟩,⟨(R u49 Z2932 49),(R Z7037 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4315 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1046 u22 22),(R (R Z5430 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6338 u116 116),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3188,(R Z7234 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4819 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1345,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1345,Z1345⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6555 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z7509 u88 88) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u86 Z1528 86),Z6040,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2745 113),Z6899,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,(R Z7730 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z760 15),Z5175,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1943 38),Z6164,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2977,(R Z7087 u88 88),Z2977,Z2977⟩,Z3800⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),(R (R Z4415 u26 26) u90 90),(R u100 (R u68 Z177 68) 100),(R u100 (R u68 Z177 68) 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5505 u112 112),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2295,(R Z6380 u88 88),Z2295,Z2295⟩,⟨Z3217,(R Z7268 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u1 Z414 1),(R Z4885 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,Z5740,Z1394,Z1394⟩,⟨(R u113 Z2531 113),(R Z6587 u99 99),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,(R Z7540 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z690,(R Z5035 u76 76),Z690,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6071,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2806,Z6934,Z2806,Z2806⟩,⟨Z3637,(R (R Z7767 u98 98) u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5220,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2083,(R (R Z6195 u82 82) u98 98),Z2083,Z2083⟩,⟨(R Z3016 u90 90),(R (R Z7128 u98 98) u99 99),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4718 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R (R Z5529 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2347,(R Z6439 u116 116),Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R Z7333 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z472,(R Z4916 u76 76),Z472,Z472⟩,⟨(R Z1442 u90 90),Z5841,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2549 49),Z6622,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3464,(R (R Z7594 u98 98) u116 116),Z3464,Z3464⟩⟩,⟨⟨Z713,(R Z5054 u76 76),Z713,Z713⟩,⟨(R Z1657 u88 88),Z6100,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2859,(R Z6979 u116 116),Z2859,Z2859⟩,Z3686⟩,⟨⟨Z948,Z5256,Z948,Z948⟩,⟨Z2135,(R Z6227 u82 82),Z2135,Z2135⟩,⟨Z3071,Z7169,Z3071,Z3071⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4158,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,(R Z5309 u112 112),Z979,Z979⟩,⟨Z2168,(R Z6284 u116 116),Z2168,Z2168⟩,⟨(R u63 Z3140 63),(R (R Z7209 u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4799 u26 26) u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1256 u26 26),(R (R Z5571 u26 26) u90 90),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2381,Z6519,Z2381,Z2381⟩,⟨Z3264,(R Z7451 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z550 79),(R Z4963 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,Z5872,Z1495,Z1495⟩,⟨Z2700,Z6696,Z2700,Z2700⟩,⟨Z3536,Z7684,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5112 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1919 u102 102),Z6140,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2946 113),(R (R Z7043 u82 82) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4374 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1053 86),Z5461,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2243 44),(R Z6356 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3198,(R (R Z7238 u82 82) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R Z374 u4 4),(R (R Z4823 u26 26) u90 90),(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1364,Z5601,Z1364,Z1364⟩,⟨(R u49 Z2509 49),(R (R Z6560 u98 98) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),(R Z7518 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4985 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1535 86),Z6050,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u38 Z2761 38),(R Z6904 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3598,(R (R (R Z7738 u98 98) u99 99) u116 116),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z764 15),Z5186,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6172 u82 82),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z2989 u26 26),(R Z7094 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3827⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),Z4470,(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨Z1129,(R (R Z5510 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2326,(R (R Z6391 u88 88) u116 116),Z2326,Z2326⟩,⟨Z3222,(R (R Z7290 u82 82) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z437 65),Z4892,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1402,(R Z5747 u112 112),Z1402,Z1402⟩,⟨(R u113 Z2536 113),(R Z6594 u99 99),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R Z7545 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z695,(R Z5040 u76 76),Z695,Z695⟩,⟨Z1606,Z6080,Z1606,Z1606⟩,⟨(R u63 Z2815 63),(R Z6951 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3644,(R Z7812 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z5227 u26 26) u90 90),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2108,(R (R Z6200 u82 82) u99 99),Z2108,Z2108⟩,⟨(R u63 Z3036 63),(R (R Z7134 u98 98) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,(R (R Z5535 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2352,Z6446,Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R Z7343 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4922 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5848 u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z6627,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3489,(R Z7640 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z717,Z5067,Z717,Z717⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6106,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2883 u40 40),Z6984,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3703⟩,⟨⟨Z952,Z5265,Z952,Z952⟩,⟨(R u44 Z2139 44),(R Z6238 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3088 44),(R (R Z7174 u82 82) u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩,(R Z4034 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4068 u26 26) u76 76) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z964,Z5295,Z964,Z964⟩,⟨Z2146,(R Z6255 u98 98),Z2146,Z2146⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7184 u82 82),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4748 u76 76),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1191,(R (R Z5540 u26 26) u90 90),Z1191,Z1191⟩,⟨Z2360,(R Z6460 u99 99),Z2360,Z2360⟩,⟨(R u127 Z3253 127),(R Z7362 u99 99),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4931 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1464,Z5855,Z1464,Z1464⟩,⟨(R u49 Z2610 49),(R Z6663 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R Z7648 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z722,(R (R Z5088 u26 26) u90 90),Z722,Z722⟩,⟨(R Z1787 u36 36),Z6118,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6998 u98 98) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4198 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z991 u4 4),(R (R Z5420 u26 26) u90 90),(R Z991 u4 4),(R Z991 u4 4)⟩,⟨(R (R Z2184 u98 98) u108 108),Z6302,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u127 Z3162 127),(R Z7216 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4810,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1282 u90 90),(R (R Z5576 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6538 u98 98),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3269 63),(R Z7499 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4968 u26 26) u76 76) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1503,Z6030,Z1503,Z1503⟩,⟨(R u113 Z2731 113),(R Z6706 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R Z7691 u98 98),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z752 79),Z5126,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1930 38),Z6155,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2956 113),(R Z7058 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4400 u26 26) u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1075,(R Z5490 u112 112),Z1075,Z1075⟩,⟨(R u44 Z2252 44),(R (R Z6364 u88 88) u98 98),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3209,(R (R Z7249 u82 82) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R (R Z379 u4 4) u40 40),Z4852,(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,⟨Z1376,(R Z5659 u112 112),Z1376,Z1376⟩,⟨(R u49 Z2518 49),(R Z6567 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3323,(R (R Z7525 u88 88) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z659 79),(R Z5006 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1546 86),(R Z6062 u98 98),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u86 Z2783 86),(R Z6911 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3616,(R Z7755 u98 98),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z786 79),Z5192,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2007 104),(R (R Z6180 u82 82) u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3002,Z7116,Z3002,Z3002⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4646,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1142,(R (R Z5518 u26 26) u90 90),Z1142,Z1142⟩,⟨Z2331,(R Z6410 u98 98),Z2331,Z2331⟩,⟨Z3227,(R (R Z7310 u88 88) u98 98),Z3227,Z3227⟩⟩,⟨⟨(R u65 Z449 65),Z4902,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,Z5752,Z1413,Z1413⟩,⟨(R u49 Z2542 49),Z6608,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R Z7562 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z706,(R Z5046 u76 76),Z706,Z706⟩,⟨Z1631,(R Z6091 u116 116),Z1631,Z1631⟩,⟨(R u127 Z2841 127),(R Z6958 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3661,(R Z7849 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z917,(R (R Z5232 u26 26) u90 90),Z917,Z917⟩,⟨Z2115,(R Z6212 u82 82),Z2115,Z2115⟩,⟨(R u127 Z3051 127),Z7150,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4100 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,Z5300,Z969,Z969⟩,⟨(R u44 Z2150 44),Z6264,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7192 u82 82) u98 98),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u86 Z276 86),Z4769,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1201,(R (R (R Z5562 u26 26) u90 90) u112 112),Z1201,Z1201⟩,⟨Z2364,Z6486,Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R (R Z7401 u88 88) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4936 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1473,Z5860,Z1473,Z1473⟩,⟨Z2665,Z6670,Z2665,Z2665⟩,⟨Z3510,Z7663,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5102 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1873 38),(R Z6130 u98 98),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2921 49),Z7014,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4242,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1037,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1037,Z1037⟩,⟨Z2189,(R Z6314 u99 99),Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R (R Z7228 u82 82) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4814 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R (R Z5580 u26 26) u90 90),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6547 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7504 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,(R (R (R Z4974 u26 26) u76 76) u90 90),Z618,Z618⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z6035 u82 82),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2739 113),(R Z6887 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,Z7710,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z757 79),Z5147,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1934 38),(R Z6160 u116 116),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2968,(R Z7083 u88 88),Z2968,Z2968⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4410 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1122 86),Z5497,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u44 Z2261 44),(R Z6370 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3214,(R (R Z7255 u82 82) u98 98),Z3214,Z3214⟩⟩,⟨⟨(R u104 Z394 104),Z4857,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1390,Z5735,Z1390,Z1390⟩,⟨(R u113 Z2527 113),(R Z6579 u99 99),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,(R (R Z7530 u88 88) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z683,(R Z5011 u76 76),Z683,Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6067 u99 99),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u86 Z2794 86),(R Z6918 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3620,(R Z7764 u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5216,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2066 104),(R Z6187 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z3013 u90 90),(R Z7125 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4686,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1154,(R (R Z5525 u26 26) u90 90),Z1154,Z1154⟩,⟨Z2343,Z6426,Z2343,Z2343⟩,⟨(R u63 Z3235 63),(R (R Z7317 u88 88) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z459,(R Z4913 u76 76),Z459,Z459⟩,⟨Z1429,Z5838,Z1429,Z1429⟩,⟨(R u49 Z2546 49),(R Z6618 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R Z7566 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z710,(R (R Z5051 u76 76) u112 112),Z710,Z710⟩,⟨(R Z1654 u88 88),Z6096,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2850 127),Z6974,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3675⟩,⟨⟨Z939,Z5240,Z939,Z939⟩,⟨Z2131,(R (R Z6223 u82 82) u116 116),Z2131,Z2131⟩,⟨(R u127 Z3062 127),Z7162,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z3994 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4134 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z974,Z5306,Z974,Z974⟩,⟨Z2154,Z6280,Z2154,Z2154⟩,⟨(R u63 Z3127 63),(R (R (R Z7205 u82 82) u88 88) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4780 u112 112),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1235,(R (R (R Z5568 u26 26) u90 90) u112 112),Z1235,Z1235⟩,⟨(R u38 Z2368 38),(R Z6498 u99 99),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3261 127),(R (R Z7444 u98 98) u99 99),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4959 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1483,(R Z5869 u112 112),Z1483,Z1483⟩,⟨(R Z2671 u36 36),(R Z6691 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3522,Z7677,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5109 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,(R Z6136 u99 99),Z1911,Z1911⟩,⟨Z2935,(R (R Z7039 u82 82) u88 88),Z2935,Z2935⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4327,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1048 u22 22),Z5457,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6350 u88 88),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3194,(R (R Z7235 u82 82) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4820 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1355,(R (R Z5584 u26 26) u90 90),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6556 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7510 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1529,Z6042,Z1529,Z1529⟩,⟨Z2750,Z6900,Z2750,Z2750⟩,⟨Z3589,(R Z7731 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z761 15),Z5177,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1944 38),Z6166,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2982,(R Z7091 u88 88),Z2982,Z2982⟩,Z3813⟩⟩,⟨⟨⟨(R u68 Z179 68),(R (R Z4416 u26 26) u90 90),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5506,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2300,(R Z6386 u88 88),Z2300,Z2300⟩,⟨Z3218,(R (R Z7269 u82 82) u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u1 Z415 1),Z4886,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1399,Z5741,Z1399,Z1399⟩,⟨(R u113 Z2532 113),(R Z6588 u99 99),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,(R Z7542 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z691,(R Z5036 u76 76),Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6072,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2808 63),(R Z6947 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3639,(R Z7768 u98 98),Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5222 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2104,(R (R Z6196 u82 82) u98 98),Z2104,Z2104⟩,⟨(R Z3017 u90 90),(R Z7129 u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4733 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R (R Z5530 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2348,(R Z6440 u116 116),Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R Z7334 u99 99),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4917 u76 76) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5842,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2550 49),Z6623,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,(R Z7595 u98 98),Z3465,Z3465⟩⟩,⟨⟨Z714,(R Z5056 u76 76),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6102 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2872,Z6980,Z2872,Z2872⟩,Z3688⟩,⟨⟨Z949,Z5261,Z949,Z949⟩,⟨Z2136,(R Z6230 u82 82),Z2136,Z2136⟩,⟨(R u44 Z3085 44),(R Z7170 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4170,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z981,Z5310,Z981,Z981⟩,⟨Z2169,Z6288,Z2169,Z2169⟩,⟨(R u127 Z3151 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4802,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1259 u26 26),(R (R Z5572 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2384,(R Z6522 u116 116),Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R Z7489 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4964 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,(R Z5887 u82 82),Z1496,Z1496⟩,⟨(R u49 Z2706 49),Z6699,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R Z7685 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5113 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1920 u102 102),Z6146,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2947 113),(R Z7045 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3763⟩⟩,⟨⟨⟨Z88,(R (R Z4378 u26 26) u90 90),Z88,Z88⟩,⟨(R u86 Z1057 86),Z5462,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 Z2245 44),(R Z6358 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3199,(R Z7240 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R (R Z4824 u26 26) u90 90),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1366,Z5606,Z1366,Z1366⟩,⟨(R u49 Z2510 49),(R Z6562 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3316 u112 112),(R (R Z7519 u88 88) u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4987 u76 76) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,Z6052,Z1536,Z1536⟩,⟨Z2764,(R Z6905 u82 82),Z2764,Z2764⟩,⟨Z3602,(R (R Z7739 u98 98) u99 99),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z765 15),(R Z5187 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,(R Z6174 u82 82),Z1977,Z1977⟩,⟨(R Z2990 u26 26),(R Z7108 u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3829⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z4522,(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨Z1130,(R (R Z5513 u26 26) u90 90),Z1130,Z1130⟩,⟨Z2327,(R Z6394 u88 88),Z2327,Z2327⟩,⟨Z3223,(R Z7293 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z440 65),(R Z4894 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,(R Z5748 u112 112),Z1403,Z1403⟩,⟨(R u113 Z2537 113),(R Z6595 u99 99),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R Z7553 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z702,(R Z5041 u76 76),Z702,Z702⟩,⟨Z1617,Z6086,Z1617,Z1617⟩,⟨(R u63 Z2826 63),(R Z6953 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3645,Z7813,Z3645,Z3645⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z5228 u26 26) u90 90),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2109,(R Z6202 u82 82),Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R Z7135 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3875⟩⟩,⟨⟨⟨Z244,(R Z4740 u76 76),Z244,Z244⟩,⟨Z1187,(R (R Z5536 u26 26) u90 90),Z1187,Z1187⟩,⟨(R u38 Z2356 38),(R Z6454 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3249 127),(R (R Z7353 u98 98) u99 99),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4923 u26 26) u76 76) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1447,(R Z5849 u112 112),Z1447,Z1447⟩,⟨Z2594,Z6628,Z2594,Z2594⟩,⟨Z3491,Z7642,Z3491,Z3491⟩⟩,⟨⟨Z718,Z5068,Z718,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6110,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2884 u40 40),(R Z6989 u116 116),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3704⟩,⟨⟨Z960,Z5266,Z960,Z960⟩,⟨(R u44 Z2140 44),(R Z6240 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3091 44),(R Z7176 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩,Z4046⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28522 ok28522)
