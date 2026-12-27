import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s36174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 8560090982201348735014) (lf 57349)) (node (lf 1515687) (lf 1117002666804314128) (lf 1515687) (lf 1515687)) (node (lf 8781650092566125297862) (lf 963883577471844430) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389566579) (lf 1099005860212703327) (lf 8389566579) (lf 8389566579))) (node (node (lf 5033517067) (lf 89620398735384) (lf 828760193877082162) (lf 5033517067)) (node (lf 65424633159703) (lf 8043708241229526974488) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 860288693293219852) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980598971) (lf 882808885621522440) (lf 16980598971) (lf 16980598971))) (node (node (lf 702645114753925252) (lf 1116999922186387510) (lf 7748569360841078079544) (lf 702645114753925252)) (node (lf 68723839311901) (lf 9150566931048665137180) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 1062972118746890278) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 801717705391882252) (lf 3187075) (lf 3187075))) (node (node (lf 85835946946058649289785356) (lf 1117015863829921888) (lf 9003056050843736145988) (lf 85835946946058649289785356)) (node (lf 57729259986953) (lf 1116992771199991862) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 107758515585092) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473723) (lf 6936741465019331723284) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335431) (lf 3391869) (lf 9002857875967457067046) (lf 1335431)) (node (lf 1941675) (lf 1135030259721961488) (lf 1941675) (lf 1941675)) (node (lf 7584096337) (lf 1117010363386036310) (lf 7584096337) (lf 7584096337)) (node (lf 7986896951) (lf 1062926485121237000) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537246859) (lf 89620667023388) (lf 9002893911361545863218) (lf 10537246859)) (node (lf 9076653868811560468630) (lf 9298167903037351002136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107586635) (lf 945832893937762316) (lf 6107586635) (lf 6107586635)) (node (lf 141304224719037) (lf 1098986069003108360) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159239) (lf 117658683621440) (lf 882808886963765308) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 1116994970222805038) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852597349) (lf 882803389875388466) (lf 7852597349) (lf 7852597349)) (node (lf 3440913) (lf 846753701665669132) (lf 3440913) (lf 3440913))) (node (node (lf 221207) (lf 981868287690473488) (lf 8707800062571324244042) (lf 221207)) (node (lf 1044949476249747652) (lf 1135009369001164858) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 1062972120894373958) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 7305739396888977145876) (lf 3162439) (lf 3162439)))) (node (node (node (lf 565253) (lf 119857706909763) (lf 8707800042780114944038) (lf 565253)) (node (lf 7717937171) (lf 83567179055128) (lf 7717937171) (lf 7717937171)) (node (lf 12470404365078690807826) (lf 105014500835336) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 801731996492808200) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035389073414974177288) (lf 1134996726765027356) (lf 1098976173398622258) (lf 10035389073414974177288)) (node (lf 16711622809) (lf 9150404801462079504412) (lf 16711622809) (lf 16711622809)) (node (lf 794653) (lf 860280997248581652) (lf 794653) (lf 794653)) (node (lf 974943) (lf 1098993765584617480) (lf 974943) (lf 974943))) (node (node (lf 84628054252200188107194376) (lf 109958679560259) (lf 7748569363040101335100) (lf 84628054252200188107194376)) (node (lf 125907571875973) (lf 1008919572671741998) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 1004406083345154104) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 8707754992490189996044) (lf 3490079) (lf 3490079))) (node (node (lf 1564823) (lf 4295344144) (lf 1062977062656868440) (lf 1564823)) (node (lf 8634058124478159274122) (lf 1135024762163740736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 1062972121162809418) (lf 16040943823) (lf 16040943823)) (node (lf 3227987) (lf 7674728321559367811092) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13356032135) (lf 119857706909712) (lf 8560136020396645777450) (lf 13356032135)) (node (lf 417813) (lf 9297996766251510611992) (lf 417813) (lf 417813)) (node (lf 16376283284) (lf 114355585286152) (lf 16376283284) (lf 16376283284)) (node (lf 141303956185273) (lf 909824986230177800) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013756563) (lf 136350381572142) (lf 7748515317645549535288) (lf 12013756563)) (node (lf 138001260109995) (lf 7600959364060951412764) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471083827036192) (lf 936830092729516052) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9445859000902036996286) (lf 8559955859918876213260) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85232590957988797898440714) (lf 1008923975214694486) (lf 7674755369545411149892) (lf 85232590957988797898440714)) (node (lf 118211393151111) (lf 1135043453861691438) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 936852082962071612) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 1062926485121859596) (lf 3457327) (lf 3457327))) (node (node (lf 15100813469) (lf 963872580610506768) (lf 15100813469) (lf 15100813469)) (node (lf 7315529741) (lf 8265105225299742343240) (lf 7315529741) (lf 7315529741)) (node (lf 7986896947) (lf 1044950569250971730) (lf 7986896947) (lf 7986896947)) (node (lf 3490145) (lf 8560235087493820203028) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 90119) (lf 3195253) (lf 7231952430489609371686) (lf 90119)) (node (lf 1400875) (lf 113257214492688) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 9150566958536455831630) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 666609712007053320) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624254603) (lf 963859940656201752) (lf 7231970451485188653106) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 9298086838244058185752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106505241) (lf 882782499154460684) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846250171) (lf 945859281344233480) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 900827140340645946) (lf 9002947957855609290808) (lf 3691192343)) (node (lf 139100906021021) (lf 9298167905236374257692) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 882798991828877354) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 7231952416195958210572) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638229) (lf 136350381572208) (lf 8707773038774536716358) (lf 103914654638229)) (node (lf 57730333745221) (lf 963872580610555962) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742763) (lf 1062957271447494724) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 6789203541226405904404) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3539325) (lf 8707745999584586399782) (lf 1597587)) (node (lf 1941645) (lf 6715317487938654404632) (lf 1941645) (lf 1941645)) (node (lf 53331750363153) (lf 9150593986731289870426) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130791) (lf 801722100888010760) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973579) (lf 107212853215260) (lf 8707755013380910923826) (lf 1140973579)) (node (lf 8120639543) (lf 819740897712652316) (lf 8120639543) (lf 8120639543)) (node (lf 1126021967331868874) (lf 122604942458892) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975676) (lf 1062958370958917640) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1253401) (lf 123158389325888) (lf 7453376421863937851452) (lf 1253401)) (node (lf 565315) (lf 117653516058670) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 936846585403932722) (lf 7315693637) (lf 7315693637)) (node (lf 3391763) (lf 7305793435686459179020) (lf 3391763) (lf 3391763))) (node (node (lf 778263) (lf 1134990677302771728) (lf 1098989367538155594) (lf 778263)) (node (lf 127557309112516) (lf 1008916274136809536) (lf 127557309112516) (lf 127557309112516)) (node (lf 7584194661) (lf 936859779543466058) (lf 7584194661) (lf 7584194661)) (node (lf 3293511) (lf 8560117993903508357140) (lf 3293511) (lf 3293511)))) (node (node (node (lf 107762072780933) (lf 89620398407696) (lf 1098969576328855590) (lf 107762072780933)) (node (lf 133603213631667) (lf 83570400280600) (lf 133603213631667) (lf 133603213631667)) (node (lf 16309215443) (lf 97862910623752) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950943320) (lf 936839987327189000) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1204243) (lf 10939269166) (lf 7231970454783723536440) (lf 1204243)) (node (lf 33539064422427) (lf 8264979100320919928860) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826911) (lf 860288693830090772) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 1062977062656868360) (lf 2105591) (lf 2105591))) (node (node (lf 87971199107220) (lf 1135017065582231619) (lf 9002947960054632546364) (lf 87971199107220)) (node (lf 98531217821735768226848834) (lf 117655261069358) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 936853738202202168) (lf 7986798631) (lf 7986798631)) (node (lf 3260709) (lf 909804096448970764) (lf 3260709) (lf 3260709))) (node (node (lf 1318945) (lf 119852807602192) (lf 1318945) (lf 1318945)) (node (lf 5436432397) (lf 123152819290176) (lf 5436432397) (lf 5436432397)) (node (lf 70926084186217) (lf 945870277333106768) (lf 70926084186217) (lf 70926084186217)) (node (lf 3490135) (lf 8707745989688981749780) (lf 3490135) (lf 3490135)))) (node (node (node (lf 40133852274697) (lf 10939662352) (lf 7674728333653995716650) (lf 40133852274697)) (node (lf 466965) (lf 981868287690801176) (lf 466965) (lf 466965)) (node (lf 1761367) (lf 6376062984) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933496) (lf 1044932977064558600) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1220629) (lf 837769597188259894) (lf 9002893914660080746552) (lf 1220629)) (node (lf 9224227824150620029082) (lf 900805694897848348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668512) (lf 81370236518420) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067521) (lf 6936723446222775697420) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 1117010368419266646) (lf 9002920942854914785348) (lf 14698127515)) (node (lf 8486466154191170060422) (lf 1008906378532094006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820872) (lf 1044940129527726140) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391797) (lf 9003074034455920082956) (lf 3391797) (lf 3391797))) (node (node (lf 1400995) (lf 109955995140112) (lf 1400995) (lf 1400995)) (node (lf 892941) (lf 8265123239698251857992) (lf 892941) (lf 892941)) (node (lf 16577896691) (lf 1098993765584724050) (lf 16577896691) (lf 16577896691)) (node (lf 3195235) (lf 8707908119275567382548) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 9518817189505810874372) (lf 3375481) (lf 7231970444888118886438) (lf 9518817189505810874372)) (node (lf 1342130966965346314) (lf 1117010363385823248) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 7583965263) (lf 1117005965339525198) (lf 7583965263) (lf 7583965263)) (node (lf 16980582645) (lf 846753699786227720) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624369291) (lf 1008895936929988632) (lf 846774592386596914) (lf 13624369291)) (node (lf 135802102669479) (lf 9150548914451132366872) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769369) (lf 1004411577950584844) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389615725) (lf 1098981670956531720) (lf 8389615725) (lf 8389615725))) (node (node (lf 5838659591) (lf 1008908582051905594) (lf 1062950674377670712) (lf 5838659591)) (node (lf 532543) (lf 100059853537326) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 1044940128319766570) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 7748461250260765179916) (lf 3326211) (lf 3326211))) (node (node (lf 846764701413228692) (lf 702645106632753168) (lf 1044943972181147718) (lf 846764701413228692)) (node (lf 48933703852041) (lf 1135009369000771642) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 1004413780866187334) (lf 15906726091) (lf 15906726091)) (node (lf 3506497) (lf 7453286327881157722132) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 891803991590617126) (lf 1409359877)) (node (lf 61026049810471) (lf 7895909108658213191704) (lf 61026049810471) (lf 61026049810471)) (node (lf 123159329751240) (lf 1135030259722092640) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577880247) (lf 891794094777597960) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 963877533110681628) (lf 7748569357542543196210) (lf 5301985295)) (node (lf 4362543129) (lf 927827290380156956) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956382669815962) (lf 1062954524816015372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 1062960569982205960) (lf 1056891) (lf 1056891))) (node (node (lf 48932092846101) (lf 138549404860480) (lf 8707755018878469062716) (lf 48932092846101)) (node (lf 1614019) (lf 136347495432238) (lf 1614019) (lf 1614019)) (node (lf 827461) (lf 1044932977064927282) (lf 827461) (lf 827461)) (node (lf 3326229) (lf 8560172032700990390284) (lf 3326229) (lf 3326229))) (node (node (lf 1319055) (lf 900805692213133328) (lf 9002956978249003581520) (lf 1319055)) (node (lf 129207314800843) (lf 981897974504865856) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554371817700) (lf 1004418179181199434) (lf 138554371817700) (lf 138554371817700)) (node (lf 3244363) (lf 7305757411287486660628) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617319431) (lf 100066497314832) (lf 6936777505910978658346) (lf 2617319431)) (node (lf 1089973376620322978) (lf 7379517368183718068248) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16309182611) (lf 107764957872136) (lf 16309182611) (lf 16309182611)) (node (lf 113643749955258445145505848) (lf 882798990016725000) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570453523) (lf 109964249595950) (lf 7748479288848530505784) (lf 5570453523)) (node (lf 67623924883483) (lf 900805692213428252) (lf 67623924883483) (lf 67623924883483)) (node (lf 778319) (lf 882810540257738772) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 6567707499954620760076) (lf 2056439) (lf 2056439))) (node (node (lf 101165808427156) (lf 981897979403911246) (lf 1098981670956761148) (lf 101165808427156)) (node (lf 98531217821735768159698950) (lf 119854284357678) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 1044940129259290680) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 936825694213242892) (lf 3211559) (lf 3211559))) (node (node (lf 6509830173) (lf 138546786975760) (lf 6509830173) (lf 6509830173)) (node (lf 893003) (lf 138546787516480) (lf 893003) (lf 893003)) (node (lf 13577380161132323242064) (lf 1062963874087403600) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3293529) (lf 9002902902068126203924) (lf 3293529) (lf 3293529)))) (node (node (node (lf 9740205143286557491204) (lf 89620398587928) (lf 9002893906963499352106) (lf 9740205143286557491204)) (node (lf 958485) (lf 1134990677303099416) (lf 958485) (lf 958485)) (node (lf 103367511432038939215052822) (lf 129749620613128) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615731) (lf 882806686598234120) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182728842672787832836) (lf 927841589735833654) (lf 8560181064089500958776) (lf 10182728842672787832836)) (node (lf 4362575931) (lf 8265069172313467502620) (lf 4362575931) (lf 4362575931)) (node (lf 942181) (lf 1062930883168428052) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 7748380185467472363532) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111115) (lf 1008926176385433690) (lf 9002947964452679057476) (lf 14698111115)) (node (lf 48933166964805) (lf 8265042165009354391606) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196226605860028488) (lf 891820491177246788) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408183) (lf 7231871355800711905300) (lf 3408183) (lf 3408183))) (node (node (lf 30239724199943) (lf 7516717072) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858300615) (lf 1008916275210747976) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 129749620613208) (lf 16577880275) (lf 16577880275)) (node (lf 3211625) (lf 7231889380094826070054) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 7748479278952925855782) (lf 1335429)) (node (lf 129205167022219) (lf 1117012562409111568) (lf 129205167022219) (lf 129205167022219)) (node (lf 62127843434513) (lf 9298140915524447191126) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 936825693675814920) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559947) (lf 1116982327987077144) (lf 7305793456577180106802) (lf 15944059559947)) (node (lf 7010591510958326464662) (lf 9150566928849641881624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449987498008) (lf 936853735249412108) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 114852675792889672658419772) (lf 945863679390810120) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282175639) (lf 1116999922454822970) (lf 9003074058645175894072) (lf 12282175639)) (node (lf 1564859) (lf 1135007169977434158) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 860288695843356722) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 9002839847275296391180) (lf 3260681) (lf 3260681))) (node (node (lf 270363) (lf 83567178874896) (lf 9003056051943247773766) (lf 270363)) (node (lf 114912455614661) (lf 8265069188806141919290) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846250187) (lf 108858027212870) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 8707664924895688933396) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106501) (lf 10939293712) (lf 9002920926362240368678) (lf 106501)) (node (lf 1466419) (lf 9150287705672744402968) (lf 1466419) (lf 1466419)) (node (lf 15034097864) (lf 76972189384712) (lf 15034097864) (lf 15034097864)) (node (lf 9150697582724241866934) (lf 81369766199304) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9346855575561) (lf 1008913529384468508) (lf 8560235103986494619698) (lf 9346855575561)) (node (lf 11511308769138242404376) (lf 85769423536156) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1024091) (lf 1098955282677751820) (lf 1024091) (lf 1024091)) (node (lf 1007735) (lf 1044949469739221000) (lf 1007735) (lf 1007735))) (node (node (lf 84628054144109948558278664) (lf 981894683016511560) (lf 909830484728037436) (lf 84628054144109948558278664)) (node (lf 1613893) (lf 1008916274136809518) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1098983324385181746) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 7674737324360576057356) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 85769423388688) (lf 8707908152260916215888) (lf 1269903)) (node (lf 1053962173398212802) (lf 1135020364117164096) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 1044946177043005514) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 8560136008302017871892) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208351879) (lf 109962102112272) (lf 828755795830571050) (lf 11208351879)) (node (lf 466995) (lf 819738702581776408) (lf 466995) (lf 466995)) (node (lf 16443400341) (lf 111063492804616) (lf 16443400341) (lf 16443400341)) (node (lf 136905775456441) (lf 828760191729549320) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013707411) (lf 123156241842222) (lf 9002857885863061717048) (lf 12013707411)) (node (lf 103916399648939) (lf 1008892084880932892) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 909832138022010900) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 7305577262904345001996) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 1117005970372755534) (lf 891820484265033796) (lf 6107144219)) (node (lf 127008023060679) (lf 1117015860944044078) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 882810542942093372) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 945832893468000268) (lf 3195179) (lf 3195179))) (node (node (lf 4362346513) (lf 100063074762768) (lf 4362346513) (lf 4362346513)) (node (lf 7315529797) (lf 8265069196502723313736) (lf 7315529797) (lf 7315529797)) (node (lf 8255348851) (lf 1098992666073096272) (lf 8255348851) (lf 8255348851)) (node (lf 3318163) (lf 936830092259754004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1812045835) (lf 878301993096364056) (lf 6936804531906789441586) (lf 1812045835)) (node (lf 31339772698647) (lf 8265042148516679974936) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 666609717040283660) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 101160975794184) (lf 8255135803) (lf 8255135803))) (node (node (lf 86321931657349) (lf 1008913531129298998) (lf 909828285704781880) (lf 86321931657349)) (node (lf 8389107771) (lf 963856089681149980) (lf 8389107771) (lf 8389107771)) (node (lf 843843) (lf 882810541465698342) (lf 843843) (lf 843843)) (node (lf 17249050849) (lf 6936777489418304241676) (lf 17249050849) (lf 17249050849))) (node (node (lf 33537051025421) (lf 1135026963804553306) (lf 1044942872669519940) (lf 33537051025421)) (node (lf 57729796874311) (lf 8265069186607118663734) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 936856481008582724) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277113) (lf 747678907909849108) (lf 3277113) (lf 3277113))) (node (node (lf 1324114369164140550) (lf 963880277192015888) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 114912858267791) (lf 1135017065582559304) (lf 114912858267791) (lf 114912858267791)) (node (lf 16309182643) (lf 1062977068226936936) (lf 16309182643) (lf 16309182643)) (node (lf 3285391) (lf 7231925408891845099558) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3506545) (lf 8707664934791293583398) (lf 90117)) (node (lf 1908903) (lf 1135017065582231568) (lf 1908903) (lf 1908903)) (node (lf 8191291231262545068174) (lf 9150548944137946316878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389599349) (lf 1099008064269221996) (lf 8389599349) (lf 8389599349))) (node (node (lf 9597722763) (lf 900809545872900120) (lf 8560118010396182773810) (lf 9597722763)) (node (lf 93694038668630720082395158) (lf 8265069170114444247064) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769431) (lf 828739303625916428) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315739) (lf 891816085010481160) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 936849883469054008) (lf 1237015)) (node (lf 8389107741) (lf 9298140883638609985564) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 1098983323579875366) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 8560090967907697573900) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 1117015865977405536) (lf 9003074065242245660740) (lf 86322065875085)) (node (lf 48933703852101) (lf 9298276005921082507318) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 1044942878508122180) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 7231889370199221420052) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3416479) (lf 7674728331454972461094) (lf 1204363)) (node (lf 15906349227) (lf 136347495825424) (lf 15906349227) (lf 15906349227)) (node (lf 6510223377) (lf 1135024762163953750) (lf 6510223377) (lf 6510223377)) (node (lf 7986798647) (lf 1098955282677071880) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537246853) (lf 819744752848519196) (lf 7674737345251296985138) (lf 10537246853)) (node (lf 1515577) (lf 1116976278525575192) (lf 1515577) (lf 1515577)) (node (lf 67626072694811) (lf 1004418175020449804) (lf 67626072694811) (lf 67626072694811)) (node (lf 139104664527037) (lf 936857579513495560) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429642887) (lf 119857706909760) (lf 8560172059089269456956) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 1135009369000722478) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258181) (lf 891817741525762098) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 8560136003903971360780) (lf 3457297) (lf 3457297))) (node (node (lf 221199) (lf 1008889885857349648) (lf 8707809069770579001418) (lf 221199)) (node (lf 114362699792580) (lf 9298276008120105762874) (lf 114362699792580) (lf 114362699792580)) (node (lf 68727060930667) (lf 1098987173548294214) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211591) (lf 7453313349478921994260) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 123156241842243) (lf 9002947947960004640806) (lf 10000375941)) (node (lf 32439284424723) (lf 900803493190025240) (lf 32439284424723) (lf 32439284424723)) (node (lf 12470512451469747699730) (lf 105014769303560) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528305946681) (lf 846767993437601800) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035389081661512728588) (lf 1135014318951071772) (lf 8707908135768241799218) (lf 10035389081661512728588)) (node (lf 136351858475160) (lf 9297978754052024352796) (lf 136351858475160) (lf 136351858475160)) (node (lf 8389402653) (lf 1004396185324437524) (lf 8389402653) (lf 8389402653)) (node (lf 909407) (lf 127550328864776) (lf 909407) (lf 909407))) (node (node (lf 101715094462613) (lf 109964249923656) (lf 936852082492309564) (lf 101715094462613)) (node (lf 15369543813) (lf 1117005965339246638) (lf 15369543813) (lf 15369543813)) (node (lf 7449944167) (lf 882806688410271800) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 9002902897670079692812) (lf 3522847) (lf 3522847))) (node (node (lf 1826967) (lf 109955994992656) (lf 1099005860212703320) (lf 1826967)) (node (lf 5436432453) (lf 1008926169741606976) (lf 5436432453) (lf 5436432453)) (node (lf 16040911055) (lf 1098989372571549770) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 7748515297854340235284) (lf 3277139) (lf 3277139)))) (node (node (node (lf 891803995751956615) (lf 119859854393360) (lf 8707709972986590625834) (lf 891803995751956615)) (node (lf 958515) (lf 900803493190172696) (lf 958515) (lf 958515)) (node (lf 134154513055892) (lf 115461539381256) (lf 134154513055892) (lf 134154513055892)) (node (lf 1153058410315284712) (lf 936846584397053960) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161240211) (lf 136352529055790) (lf 882806687940509752) (lf 14161240211)) (node (lf 138001260109979) (lf 7896107269240841109532) (lf 138001260109979) (lf 138001260109979)) (node (lf 141302345375905) (lf 945860935041040404) (lf 141302345375905) (lf 141302345375905)) (node (lf 2105473) (lf 8707529812508821061644) (lf 2105473) (lf 2105473))) (node (node (lf 10537361555) (lf 1008923977362178134) (lf 909834882774548548) (lf 10537361555)) (node (lf 8486466157489772093634) (lf 900819985864589366) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642343) (lf 945859282216828988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506479) (lf 1098955282677694476) (lf 3506479) (lf 3506479))) (node (node (lf 15100813465) (lf 981886979388424208) (lf 15100813465) (lf 15100813465)) (node (lf 892997) (lf 963880278936961096) (lf 892997) (lf 892997)) (node (lf 8255332435) (lf 1062964968028889170) (lf 8255332435) (lf 8255332435)) (node (lf 3514795) (lf 1044916484390453268) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3277173) (lf 7674674288259443916838) (lf 155655)) (node (lf 32438747488267) (lf 1117005965339246608) (lf 32438747488267) (lf 32438747488267)) (node (lf 1712209) (lf 9298140911126400680014) (lf 1712209) (lf 1712209)) (node (lf 139104933028083) (lf 747674506507681800) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 963877532842246168) (lf 7305757427780161077298) (lf 11476787339)) (node (lf 101717107957927) (lf 8043744270026546003992) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882073) (lf 1004410478438940684) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846119099) (lf 103359999082504) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 927843788759089210) (lf 8707809059874974351416) (lf 5838675991)) (node (lf 16980091037) (lf 1116978477548830748) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 1004410480452206634) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 7305739392490930634764) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 136352529055856) (lf 936857580050448454) (lf 103914386137229)) (node (lf 48933166948361) (lf 1008908577555349562) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181262891) (lf 1062972120760156228) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 6936777493816350752788) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 9002893904764476096550) (lf 7158066364012550996100)) (node (lf 15906349197) (lf 6862891440528599253016) (lf 15906349197) (lf 15906349197)) (node (lf 62127843385361) (lf 9298167939321234718810) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130775) (lf 828743699054886920) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973575) (lf 900809546141335580) (lf 9002902918560800620594) (lf 1140973575)) (node (lf 35737953558553) (lf 837755296490569756) (lf 35737953558553) (lf 35737953558553)) (node (lf 999919527894007962) (lf 1044940126306500620) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609606910140) (lf 1098987168514752520) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 48929945346057) (lf 10939662400) (lf 7674737350748855124028) (lf 48929945346057)) (node (lf 581699) (lf 119852807749678) (lf 581699) (lf 581699)) (node (lf 893029) (lf 945860937054306354) (lf 893029) (lf 893029)) (node (lf 3178773) (lf 7453367388276404027404) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572614215221262) (lf 85764994203664) (lf 8707908148962381332554) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 109958679560256) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 1004417079669555274) (lf 8389533805) (lf 8389533805)) (node (lf 3342663) (lf 8707691946493453205524) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 89620666875920) (lf 9003056034351061729318) (lf 1105927)) (node (lf 133602945163411) (lf 1116976278525034520) (lf 133602945163411) (lf 133602945163411)) (node (lf 14430134419) (lf 105015708942344) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943288) (lf 1062940778772611080) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422724115) (lf 4496818222) (lf 7305757431078695960632) (lf 3422724115)) (node (lf 67624059232299) (lf 837755300114546716) (lf 67624059232299) (lf 67624059232299)) (node (lf 794719) (lf 828743701672427540) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 1099005860212703240) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635278484) (lf 1135017070347386952) (lf 8560235109484052758588) (lf 828750302635278484)) (node (lf 98530627489893313900199942) (lf 1117010363385823278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 945860937456959544) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 8560199054298754662412) (lf 3309861) (lf 3309861))) (node (node (lf 2214830105) (lf 123151745138704) (lf 2214830105) (lf 2214830105)) (node (lf 614469) (lf 1117015860944044096) (lf 614469) (lf 614469)) (node (lf 62129722695761) (lf 114355585351760) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178841) (lf 9002893894868871446548) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9739988966106397196292) (lf 13087146000) (lf 7748515309948968140842) (lf 9739988966106397196292)) (node (lf 958521) (lf 1008889885857677336) (lf 958521) (lf 958521)) (node (lf 48934106587207) (lf 127556167467016) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315186360) (lf 1062947375842476040) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1677893651) (lf 100066497396790) (lf 7453376419664914595896) (lf 1677893651)) (node (lf 9224227824150619963546) (lf 9150485866255372320796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564843680) (lf 1044940126843371540) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658034801) (lf 7231871351402665394188) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 1135024764781297750) (lf 936856480538820676) (lf 12550627475)) (node (lf 8486466157489704943750) (lf 100063074844726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040712) (lf 1044938474623066172) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424565) (lf 6272640663966070390804) (lf 3424565) (lf 3424565))) (node (node (lf 1466531) (lf 117653516058640) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 981894677446475848) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 127556167467096) (lf 16846332147) (lf 16846332147)) (node (lf 3309923) (lf 9003056024455457079316) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 7305757421183091310630) (lf 1106053)) (node (lf 12550758539) (lf 1135024762163740688) (lf 12550758539) (lf 12550758539)) (node (lf 5436465169) (lf 8265123247394833252438) (lf 5436465169) (lf 5436465169)) (node (lf 16712114405) (lf 882782497342062600) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624500363) (lf 1008913529116033048) (lf 8560136024794692288562) (lf 13624500363)) (node (lf 100617327796375) (lf 9298122867041077215256) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426767385) (lf 909832137485139980) (lf 66526426767385) (lf 66526426767385)) (node (lf 8389566573) (lf 891820483057057800) (lf 8389566573) (lf 8389566573))) (node (node (lf 5838921751) (lf 1008913531397734458) (lf 1098979471933505592) (lf 5838921751)) (node (lf 516155) (lf 1008906378532012078) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 1098983323848310826) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 828739303156154380) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413228684) (lf 83565970915344) (lf 1062958370959065158) (lf 846764701413228684)) (node (lf 57729796874249) (lf 8265042167208377647162) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 936857580520210502) (lf 15906726059) (lf 15906726059)) (node (lf 3522881) (lf 7674647256766074994708) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73733) (lf 3473791) (lf 8707755006783841157158) (lf 73733)) (node (lf 11142328850567594852366) (lf 8043483061248158040088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027440328) (lf 9298276029010826690656) (lf 14027440328) (lf 14027440328)) (node (lf 16577781975) (lf 909808493555515400) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 981874339434151964) (lf 936846584934170674) (lf 13892706443)) (node (lf 8120705081) (lf 963856087935991836) (lf 8120705081) (lf 8120705081)) (node (lf 794715) (lf 1062926485121916940) (lf 794715) (lf 794715)) (node (lf 1056887) (lf 1098989367538040840) (lf 1056887) (lf 1056887))) (node (node (lf 48930482233353) (lf 138551552344128) (lf 9002902924058358759484) (lf 48930482233353)) (node (lf 1630403) (lf 138546787123246) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1062947375842844722) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 8707745985290935238668) (lf 3424537) (lf 3424537))) (node (node (lf 1564833) (lf 963856087935844368) (lf 1044949469739286608) (lf 1564833)) (node (lf 120410416439435) (lf 1008919572671742016) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 111063492919370) (lf 1957999) (lf 1957999)) (node (lf 3260747) (lf 7453331363877431509012) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764803079) (lf 102265520603152) (lf 8560090984400371990570) (lf 4764803079)) (node (lf 1089971177395601554) (lf 7600878297068635340824) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8929206034056095482002) (lf 107758515421192) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955257345633878072) (lf 891806189405683720) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 82814444134824463330082835) (lf 117658683621422) (lf 846777890921480248) (lf 82814444134824463330082835)) (node (lf 94905178124558541550665770) (lf 927827290380304412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 882786897200971796) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 6789068428839538032652) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 1008919577168183374) (lf 8707908141265799938108) (lf 1269787)) (node (lf 118211393167559) (lf 1117012562409111598) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 1044936275599810616) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 8560226075896518934540) (lf 3309863) (lf 3309863))) (node (node (lf 2214797329) (lf 100059853537296) (lf 2214797329) (lf 2214797329)) (node (lf 614413) (lf 1135043453861691456) (lf 614413) (lf 614413)) (node (lf 13577380161132323209296) (lf 1062963868517261392) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3342681) (lf 8560199058696801173524) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9740205143287027277830) (lf 107212584632344) (lf 1044928579018358826) (lf 9740205143287027277830)) (node (lf 11363716799950966112276) (lf 7600959361861928157208) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 118211661586583) (lf 134153237331976) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615723) (lf 891813885987192840) (lf 8389615723) (lf 8389615723))) (node (node (lf 86321931657363) (lf 963870386754863158) (lf 8707755016679445807160) (lf 86321931657363)) (node (lf 35738222026781) (lf 9150512887853136592924) (lf 35738222026781) (lf 35738222026781)) (node (lf 827459) (lf 1062972117538930708) (lf 827459) (lf 827459)) (node (lf 8657969217) (lf 747674509863337996) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 119857707090010) (lf 945863679793578052) (lf 14698373275)) (node (lf 57729259987013) (lf 900819988549009462) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 891820484734795844) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424567) (lf 7305658332095684329492) (lf 3424567) (lf 3424567))) (node (node (lf 56628540203047) (lf 136347495432208) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967755) (lf 9150593976835685220424) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880243) (lf 129757338239064) (lf 16577880243) (lf 16577880243)) (node (lf 3260777) (lf 9002776811174164250662) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 846767995316830246) (lf 1597573)) (node (lf 1053944578863022218) (lf 1135026961187029008) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510223433) (lf 1008923971792142422) (lf 6510223433) (lf 6510223433)) (node (lf 8121147479) (lf 945832893064773640) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957195) (lf 1116999920173121560) (lf 7674728338052042227762) (lf 1140957195)) (node (lf 9076653869361651925158) (lf 9298140881439586730008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601495359512) (lf 936825694683004940) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 139105067245805) (lf 107758045659144) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429659287) (lf 1135009371618508858) (lf 7305793462074738245692) (lf 14429659287)) (node (lf 1564855) (lf 102258876825646) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 860290894866645042) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 7231970430594467725324) (lf 3293449) (lf 3293449))) (node (node (lf 270359) (lf 900803493189845008) (lf 9003074066341757288518) (lf 270359)) (node (lf 128106595147973) (lf 9298140900131284402234) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 1044943978019749958) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 9002812830075578630164) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630618117) (lf 10939293742) (lf 7748569350945473429542) (lf 4630618117)) (node (lf 3959873587) (lf 9297861658262689251352) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 122604941836296) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1044916484389896200) (lf 2039929) (lf 2039929))) (node (node (lf 18143082815497) (lf 89620667564060) (lf 9002956961756329164850) (lf 18143082815497)) (node (lf 12416639129) (lf 1116978477548290076) (lf 12416639129) (lf 12416639129)) (node (lf 745501) (lf 1099000914021089292) (lf 745501) (lf 745501)) (node (lf 1007727) (lf 1062963868517138440) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252200188107210772) (lf 1008916278633300040) (lf 8560199080687033729084) (lf 84628054252200188107210772)) (node (lf 11953940559313576148996) (lf 109958679560238) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 1098976173398679602) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 7748524300655548481548) (lf 3359007) (lf 3359007))) (node (node (lf 1564827) (lf 1116978477548142608) (lf 9003056057440805912656) (lf 1564827)) (node (lf 981897982089117834) (lf 981902372551442496) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 1044946171204460618) (lf 7584210991) (lf 7584210991)) (node (lf 3539279) (lf 8707709960891962720276) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355835527) (lf 109964249595920) (lf 9002839863767970807850) (lf 13355835527)) (node (lf 3825623061) (lf 9150404799263056248856) (lf 3825623061) (lf 3825623061)) (node (lf 16443285653) (lf 111057050353672) (lf 16443285653) (lf 16443285653)) (node (lf 141303956283625) (lf 846774590507466760) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161191059) (lf 123151745310766) (lf 7305793459875714990136) (lf 14161191059)) (node (lf 103916399648923) (lf 85769423683612) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 909808494965243924) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 7674512144379207122956) (lf 2023615) (lf 2023615))) (node (node (lf 3959644179) (lf 1135020366734786638) (lf 8560181070686570725444) (lf 3959644179)) (node (lf 118210990497927) (lf 1135030259721961518) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 882808887433527356) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 8560235083095773691916) (lf 3309867) (lf 3309867))) (node (node (lf 6509830161) (lf 1116992771199516688) (lf 6509830161) (lf 6509830161)) (node (lf 5436383245) (lf 9150512912042392404040) (lf 5436383245) (lf 5436383245)) (node (lf 7852679251) (lf 115461539430482) (lf 7852679251) (lf 7852679251)) (node (lf 3375457) (lf 8560226080294565445652) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2885787659) (lf 837759151089598488) (lf 7231952437086679138354) (lf 2885787659)) (node (lf 65424767508519) (lf 900803495874592792) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951382) (lf 1004384090159480844) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 1044936275599491080) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537345173) (lf 100066497790006) (lf 8560199078488010473528) (lf 10537345173)) (node (lf 68723570860061) (lf 9150548916650155622428) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 882796792805621798) (lf 942187) (lf 942187)) (node (lf 17249018081) (lf 7231925394598193938444) (lf 17249018081) (lf 17249018081))) (node (node (lf 1946329101) (lf 1135026965952036954) (lf 1062957271447437380) (lf 1946329101)) (node (lf 44535120453641) (lf 9150512902146787754038) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016101) (lf 945863686705791044) (lf 16712016101) (lf 16712016101)) (node (lf 3359035) (lf 8560036929110215540756) (lf 3359035) (lf 3359035))) (node (node (lf 12282290311) (lf 981894675969933328) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717255) (lf 9298276015816687157320) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 1062977062656868447) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375473) (lf 7305712385186817523750) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 9002812839971183280166) (lf 155653)) (node (lf 1908921) (lf 963883575726948368) (lf 1908921) (lf 1908921)) (node (lf 8781650092566125297806) (lf 8265123242996786741326) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121131109) (lf 1099008059235991647) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403029131) (lf 900827138058944536) (lf 8707691962986127622194) (lf 10403029131)) (node (lf 93696104730989123407855654) (lf 927825093638864920) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348761) (lf 846753702135431180) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315707) (lf 909830483788398600) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677910035) (lf 102265520652346) (lf 8560226100085774745656) (lf 1677910035)) (node (lf 12685107357) (lf 1008892085954936860) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 1098969576328912934) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 9002812825677532119052) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186389) (lf 1135030262339436640) (lf 909835982286176326) (lf 103914386186389)) (node (lf 57729796874309) (lf 900822184887844922) (lf 57729796874309) (lf 57729796874309)) (node (lf 8255283307) (lf 1044942872669577284) (lf 8255283307) (lf 8255283307)) (node (lf 3522875) (lf 765693306419363860) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3441021) (lf 882796792335859750) (lf 1335435)) (node (lf 1548429) (lf 138546787516432) (lf 1548429) (lf 1548429)) (node (lf 7583965201) (lf 9298276023513268551766) (lf 7583965201) (lf 7583965201)) (node (lf 7986667575) (lf 747678904554258440) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771370446980) (lf 837759151358033948) (lf 891810588660383794) (lf 85771370446980)) (node (lf 4362543159) (lf 1134990677303492632) (lf 4362543159) (lf 4362543159)) (node (lf 138003407855819) (lf 105012756414476) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975724) (lf 108857557303304) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429905047) (lf 119859854393408) (lf 8707746011679214305340) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 109955995140142) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 860261) (lf 909832140035276850) (lf 860261) (lf 860261)) (node (lf 3490065) (lf 8707709956493916209164) (lf 3490065) (lf 3490065))) (node (node (lf 778267) (lf 83570400100368) (lf 1044946171204403274) (lf 778267)) (node (lf 127556839325892) (lf 963880277192015936) (lf 127556839325892) (lf 127556839325892)) (node (lf 7584194667) (lf 1098987168514957382) (lf 7584194667) (lf 7584194667)) (node (lf 3227975) (lf 7674674278363839266836) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 10939662403) (lf 1044926379995103270) (lf 13221601413)) (node (lf 63225878470707) (lf 963853888912736280) (lf 63225878470707) (lf 63225878470707)) (node (lf 12470512453668770955282) (lf 93464864047112) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926620893241) (lf 882796790993436680) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 10035389081661512728584) (lf 100066497314862) (lf 9003056040948131495986) (lf 10035389081661512728584)) (node (lf 1531963) (lf 837755296893321244) (lf 1531963) (lf 1531963)) (node (lf 1024029) (lf 860285395295158292) (lf 1024029) (lf 1024029)) (node (lf 115457138689183988937637950) (lf 129749620555784) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715631349909) (lf 1117002669690388552) (lf 8560226102284798001212) (lf 101715631349909)) (node (lf 1026930679425286276) (lf 1135020364117164078) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 891817741928415288) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 7674755338759085572108) (lf 3178789) (lf 3178789))) (node (node (lf 1564815) (lf 113254932529168) (lf 1099008059235991640) (lf 1564815)) (node (lf 663627) (lf 1117012562409111616) (lf 663627) (lf 663627)) (node (lf 131407344877774) (lf 1098989367538212938) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342675) (lf 882786896731209748) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13745036271623) (lf 123156241842192) (lf 9002857878166480322602) (lf 13745036271623)) (node (lf 7852154901) (lf 927825091357048856) (lf 7852154901) (lf 7852154901)) (node (lf 134154513055892) (lf 115455096930312) (lf 134154513055892) (lf 134154513055892)) (node (lf 9445854497302812360888) (lf 945853783786012680) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161436819) (lf 138549404860462) (lf 8560172056890246201400) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 8043681221830785957916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589668560) (lf 945837291984273428) (lf 140752589668560) (lf 140752589668560)) (node (lf 8658067577) (lf 9002677717688710758412) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361547) (lf 117658683834454) (lf 8560199085085080240196) (lf 10537361547)) (node (lf 7896134315035445444742) (lf 927841584031465526) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 105015977639996) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522863) (lf 8707908114877520871436) (lf 3522863) (lf 3522863))) (node (node (lf 123156108116120) (lf 1008908577555300368) (lf 123156108116120) (lf 123156108116120)) (node (lf 565261) (lf 9150548940839411433544) (lf 565261) (lf 565261)) (node (lf 8255332403) (lf 1062972121699680338) (lf 8255332403) (lf 8255332403)) (node (lf 3539297) (lf 1062930883168370708) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548871) (lf 3342709) (lf 828753596807315494) (lf 548871)) (node (lf 58827831894059) (lf 981902372551442448) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465225) (lf 1008919573745631310) (lf 5436465225) (lf 5436465225)) (node (lf 16712114419) (lf 801717702841434120) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624270987) (lf 981874339165716504) (lf 7453331380370105925682) (lf 13624270987)) (node (lf 101717107957911) (lf 8265105198911463276568) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769417) (lf 891817738975625228) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298289549712696230074) (lf 1044938474622779400) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691175955) (lf 963872585778118714) (lf 9002956965054864048184) (lf 3691175955)) (node (lf 138551150198940) (lf 1134992876326748188) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892547) (lf 1004411579963850794) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 7453313345080875483148) (lf 3293443) (lf 3293443))) (node (node (lf 6936696433977169445004) (lf 138549404860528) (lf 8560226107782356140102) (lf 6936696433977169445004)) (node (lf 57729259970569) (lf 102262098100282) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 1098986074036666436) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 7231925398996240449556) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3383707) (lf 7453376409769309945894) (lf 1089541)) (node (lf 129754989936780) (lf 702645109048705048) (lf 129754989936780) (lf 129754989936780)) (node (lf 62128917192721) (lf 9298276025712291807322) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130743) (lf 846758097832804360) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 900827138327379996) (lf 8560199075189475590194) (lf 3154255887)) (node (lf 66524816023607) (lf 85766202310684) (lf 66524816023607) (lf 66524816023607)) (node (lf 1126021967331868826) (lf 1044912086343999500) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1139548161054703804) (lf 111056580591624) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 31337759285257) (lf 13087146048) (lf 891816086218522684) (lf 31337759285257)) (node (lf 614467) (lf 123151745286190) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 105015306551346) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 7674728317161321299980) (lf 3277077) (lf 3277077))) (node (node (lf 1319067) (lf 837755296490422288) (lf 9003056054142271029322) (lf 1319067)) (node (lf 6107553867) (lf 1117002666804314176) (lf 6107553867) (lf 6107553867)) (node (lf 16980484331) (lf 945866985240674378) (lf 16980484331) (lf 16980484331)) (node (lf 3424585) (lf 9002839851673342902292) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1006706695) (lf 10939121680) (lf 9003074048749571244070) (lf 1006706695)) (node (lf 133603213598867) (lf 1134990677302951960) (lf 133603213598867) (lf 133603213598867)) (node (lf 16309248211) (lf 101161445556232) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950812216) (lf 828755793682972680) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570207763) (lf 13086752814) (lf 7453331383668640809016) (lf 5570207763)) (node (lf 32439015923739) (lf 9150422815860589019164) (lf 32439015923739) (lf 32439015923739)) (node (lf 778331) (lf 860290892853379092) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 1099008059235991560) (lf 2105567) (lf 2105567))) (node (node (lf 101165338640532) (lf 963883580894396494) (lf 1044938474623008828) (lf 101165338640532)) (node (lf 98531217785703672605851654) (lf 1135024762163740718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 101160975851576) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 8707773006888699510796) (lf 3326245) (lf 3326245))) (node (node (lf 2214830097) (lf 7516569616) (lf 2214830097) (lf 2214830097)) (node (lf 7315480645) (lf 1135030259721961536) (lf 7315480645) (lf 7315480645)) (node (lf 13577380161132323242088) (lf 1044949475577888848) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3211609) (lf 8560181044298291658772) (lf 3211609) (lf 3211609)))) (node (node (node (lf 79791760533807327459983364) (lf 136350381572112) (lf 882798991359115306) (lf 79791760533807327459983364)) (node (lf 499733) (lf 83570400428056) (lf 499733) (lf 499733)) (node (lf 48934106488855) (lf 127550328922120) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410180968632) (lf 1098976173398310920) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1946329107) (lf 900819991971561526) (lf 7674737348549831868472) (lf 1946329107)) (node (lf 9224227823600260169882) (lf 9298059818845317169180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 1044916484390510612) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 7305658327697637818380) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111123) (lf 1135024766928781398) (lf 8560226106682844512324) (lf 14698111123)) (node (lf 1646665) (lf 1116992771199598646) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 1062952873400983612) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506485) (lf 6567788569145960087572) (lf 3506485) (lf 3506485))) (node (node (lf 19596607492) (lf 119852807749648) (lf 19596607492) (lf 19596607492)) (node (lf 100949364644900102929465358) (lf 9150566955237920948296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 127550328922200) (lf 16443662547) (lf 16443662547)) (node (lf 3342691) (lf 9003074038853966594068) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 7453331373773036159014) (lf 1138821)) (node (lf 15772115115) (lf 1008926169741606928) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192783) (lf 981902374027870294) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549861) (lf 891789696731021320) (lf 16980549861) (lf 16980549861))) (node (node (lf 7453250302387237781643) (lf 89620399128600) (lf 8707709977384637136946) (lf 7453250302387237781643)) (node (lf 135801968418983) (lf 8265123213309972791320) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498056) (lf 909804096918732812) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8389566525) (lf 909834881834975240) (lf 8389566525) (lf 8389566525))) (node (node (lf 10268893331) (lf 102265521045562) (lf 8707908139066776682552) (lf 10268893331)) (node (lf 516151) (lf 100063074762798) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1098971775352168490) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 8560117989505461846028) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 819738698689216528) (lf 1098987168514900038) (lf 846763051944411276)) (node (lf 57730333745161) (lf 9150485882748046737466) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 945864779774967878) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 801722103438393364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 9002902911963730853926) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 8264843990133075312664) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15034097870) (lf 105015709261880) (lf 15034097870) (lf 15034097870)) (node (lf 16577781943) (lf 936830091722391560) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 981891931620196380) (lf 8560226096787239862322) (lf 13892706439)) (node (lf 8120639513) (lf 981870486713909276) (lf 8120639513) (lf 8120639513)) (node (lf 8389402715) (lf 1062972117002059788) (lf 8389402715) (lf 8389402715)) (node (lf 1056879) (lf 945870276460675080) (lf 1056879) (lf 1056879))) (node (node (lf 48932092846089) (lf 963880284506996808) (lf 7674755365147364638780) (lf 48932092846089)) (node (lf 1663171) (lf 927851479636181038) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1062972119552196658) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 9002893890470824935436) (lf 3490073) (lf 3490073))) (node (node (lf 1826977) (lf 981870486713761808) (lf 1062963868517204048) (lf 1826977)) (node (lf 129206509461643) (lf 113257214492736) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211051) (lf 111057050468426) (lf 7584211051) (lf 7584211051)) (node (lf 3342667) (lf 7674692292762348781588) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617434119) (lf 10939269136) (lf 6936804527508742930474) (lf 2617434119)) (node (lf 1089973376418857106) (lf 7896026202248525037592) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443400389) (lf 108864469516296) (lf 16443400389) (lf 16443400389)) (node (lf 136905775554793) (lf 93464394285064) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10134659219) (lf 117653516083246) (lf 8560136028093227171896) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 963856087936139292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 891817739512496148) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 6936642381429482881036) (lf 2056383) (lf 2056383))) (node (node (lf 1946378259) (lf 1008919579315667022) (lf 9003056046445689634876) (lf 1946378259)) (node (lf 127007486189767) (lf 1135026961187029038) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 1062950674377728056) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 8707800028486463782924) (lf 3326247) (lf 3326247))) (node (node (lf 4362346521) (lf 981884780365135888) (lf 4362346521) (lf 4362346521)) (node (lf 7315480589) (lf 7896134315027861192776) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132188991568) (lf 1062972121565462608) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3244381) (lf 8707773011286746021908) (lf 3244381) (lf 3244381)))) (node (node (node (lf 9740205143287027277828) (lf 819744752580083736) (lf 1098971775352111146) (lf 9740205143287027277828)) (node (lf 1499191) (lf 7896107267041817853976) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 134148203995144) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 936849882931986440) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268876947) (lf 981884785264377910) (lf 9002902921859335503928) (lf 10268876947)) (node (lf 68723839311931) (lf 8043744272225569259548) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 1098983322371915796) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 9002758782482003574796) (lf 8657838145) (lf 8657838145))) (node (node (lf 8043618171440365453450) (lf 1117012565295038554) (lf 8560235113882099269700) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 9150485880549023481910) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016103) (lf 909834883244310596) (lf 16712016103) (lf 16712016103)) (node (lf 3506487) (lf 7674593213570546450452) (lf 3506487) (lf 3506487))) (node (node (lf 1324087980348203014) (lf 138546787123216) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 114912858300559) (lf 9298167929425630068808) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315731) (lf 134153237332056) (lf 16846315731) (lf 16846315731)) (node (lf 3309929) (lf 6789203551122010554406) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 8560136018197622521894) (lf 1138823)) (node (lf 1548459) (lf 123152819290128) (lf 1548459) (lf 1548459)) (node (lf 7583965257) (lf 9150593984532266614870) (lf 7583965257) (lf 7583965257)) (node (lf 8121147447) (lf 76971719622664) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957189) (lf 1134996726496591896) (lf 882803389405626418) (lf 1140957189)) (node (lf 9076653869361651925142) (lf 1008889886931681304) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987383320) (lf 1004417075508805644) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 139105067245757) (lf 1044942872669356040) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159251) (lf 109962102112320) (lf 7453367414664683094076) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 1008908577555300398) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876069) (lf 846774592856358962) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 7305757406889440149516) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 927825091356721168) (lf 936859779073704010) (lf 270351)) (node (lf 128107132035271) (lf 1008908578629353530) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 1044943972181205062) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 6936804515414115024916) (lf 3293509) (lf 3293509)))) (node (node (node (lf 172037) (lf 100066497421366) (lf 936839987864404006) (lf 172037)) (node (lf 3691405331) (lf 819738698689396760) (lf 3691405331) (lf 3691405331)) (node (lf 63228026183699) (lf 105013292728328) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528440295513) (lf 1062930883167813640) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 44531361882121) (lf 1116982328255512604) (lf 1044932977064869938) (lf 44531361882121)) (node (lf 16711622839) (lf 1134992876326207516) (lf 16711622839) (lf 16711622839)) (node (lf 8389353501) (lf 860278798225293332) (lf 8389353501) (lf 8389353501)) (node (lf 1007711) (lf 1098992666072973320) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252196339615170568) (lf 1008916280780783688) (lf 8707773033276978577468) (lf 84628054252196339615170568)) (node (lf 15369576645) (lf 1117002666804314158) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 860290895269298232) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 891789697939456012) (lf 3440927) (lf 3440927))) (node (node (lf 1826971) (lf 1134992876326060048) (lf 9003074071839315427408) (lf 1826971)) (node (lf 1053955576127045770) (lf 1008923970718318656) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960527) (lf 1044957722653294666) (lf 7449960527) (lf 7449960527)) (node (lf 3162451) (lf 9002857866071852417044) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208417415) (lf 113260637044752) (lf 7305757423382114566186) (lf 11208417415)) (node (lf 7852204083) (lf 837753097870065688) (lf 7852204083) (lf 7852204083)) (node (lf 16376283332) (lf 122609103093768) (lf 16376283332) (lf 16376283332)) (node (lf 141303956283577) (lf 882803388063301640) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013723795) (lf 123158389325870) (lf 7453367412465659838520) (lf 12013723795)) (node (lf 138001394393267) (lf 1116978477548437532) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288977) (lf 1004413777510744084) (lf 6510288977) (lf 6510288977)) (node (lf 1958111) (lf 7748299120674179547148) (lf 1958111) (lf 1958111))) (node (node (lf 6107127827) (lf 981902377450422358) (lf 8707755023276515573828) (lf 6107127827)) (node (lf 127007083520135) (lf 136347495825454) (lf 127007083520135) (lf 127007083520135)) (node (lf 15503777959) (lf 891817742196850748) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 8707809035685718540300) (lf 3326251) (lf 3326251))) (node (node (lf 6510092321) (lf 102258876825616) (lf 6510092321) (lf 6510092321)) (node (lf 893009) (lf 9298086864632337252424) (lf 893009) (lf 893009)) (node (lf 7852679219) (lf 115455096979538) (lf 7852679219) (lf 7852679219)) (node (lf 3440993) (lf 8707800032884510294036) (lf 3440993) (lf 3440993)))) (node (node (node (lf 5033271307) (lf 837753098071392280) (lf 7305739413381651562546) (lf 5033271307)) (node (lf 30239992635415) (lf 9150485864056349065240) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 860285394758287372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 1062950674377408520) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268876933) (lf 107214598438966) (lf 8707773031077955321912) (lf 10268876933)) (node (lf 4362575901) (lf 8265123215508996046876) (lf 4362575901) (lf 4362575901)) (node (lf 13060808272824844976194) (lf 105014501244966) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 141304157634784) (lf 7305712370893166362636) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 4093878293) (lf 123156241973344) (lf 1098986069003272260) (lf 4093878293)) (node (lf 57730333745223) (lf 1008906379606097974) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241481) (lf 945863680263340100) (lf 15638241481) (lf 15638241481)) (node (lf 3391803) (lf 8707610881700160389140) (lf 3391803) (lf 3391803))) (node (node (lf 15503646887) (lf 1008916274136809488) (lf 15503646887) (lf 15503646887)) (node (lf 113813078204559) (lf 8043744299713359953998) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 1062977070374420584) (lf 2007157) (lf 2007157)) (node (lf 3441009) (lf 7674647266661679644710) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 548869) (lf 3178869) (lf 6936804525309719674918) (lf 548869)) (node (lf 15570763942) (lf 1008919572671741968) (lf 15570763942) (lf 15570763942)) (node (lf 8781650092566125265038) (lf 981897975981359182) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389566565) (lf 1099008066416705644) (lf 8389566565) (lf 8389566565))) (node (node (lf 11476770955) (lf 927848735823216664) (lf 9002839868166017318962) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 9150512885654113337368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 882810539720867852) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250203) (lf 936852081955274760) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910023) (lf 900822190994817082) (lf 8707800052675719594040) (lf 1677910023)) (node (lf 16980091067) (lf 9150593952646429409308) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 882810541734133802) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 6936804511016068513804) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 1135030264486920288) (lf 8560199086184591867974) (lf 88521223348365)) (node (lf 44535120437257) (lf 927843783054721082) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742795) (lf 1062957277017636932) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 8560054943508725055508) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3473789) (lf 8560172046994641551398) (lf 1335443)) (node (lf 1941693) (lf 702645107840745496) (lf 1941693) (lf 1941693)) (node (lf 62128917192777) (lf 1008926170815397978) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130803) (lf 765693303332175880) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 89620667170844) (lf 8560181060790966075442) (lf 1171471)) (node (lf 3825655833) (lf 9298275989428408090648) (lf 3825655833) (lf 3825655833)) (node (lf 120410684874907) (lf 76972190007308) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345131196) (lf 1044943972181000200) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7896026202252887867526) (lf 123156241842240) (lf 9002893916859104002108) (lf 7896026202252887867526)) (node (lf 1597507) (lf 113254932676654) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 936853737799548978) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 9002857861673805905932) (lf 3522833) (lf 3522833))) (node (node (lf 188431) (lf 1116976278524854288) (lf 1062960569982320714) (lf 188431)) (node (lf 127557309112518) (lf 981894675969933376) (lf 127557309112518) (lf 127557309112518)) (node (lf 68727060930661) (lf 936859785985917002) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260743) (lf 828743701202665492) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 136350381572163) (lf 1062940778773020710) (lf 13221666949)) (node (lf 102816619585683) (lf 1008889885857529880) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698602707) (lf 105015306240008) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 891803990382395400) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10035389081661512712200) (lf 102265520603182) (lf 9003074055346641010738) (lf 10035389081661512712200)) (node (lf 33539064487979) (lf 7379535384781250838556) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567320846489042972) (lf 801722103908155412) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 2105595) (lf 134148203937800) (lf 2105595) (lf 2105595))) (node (node (lf 828750302635278484) (lf 1117002671837872200) (lf 8707800054874742849596) (lf 828750302635278484)) (node (lf 1630279) (lf 1008923970718318638) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 891813887665029176) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 7748542315054057996300) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140627507527822) (lf 117653515911184) (lf 9003074085033454960744) (lf 8191210140627507527822)) (node (lf 7315529803) (lf 1135026961187029056) (lf 7315529803) (lf 7315529803)) (node (lf 62129856946281) (lf 1099000918181838922) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424599) (lf 8560172037099036901396) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13745036271621) (lf 123158389325840) (lf 7305793452179133595690) (lf 13745036271621)) (node (lf 499769) (lf 963853888912883736) (lf 499769) (lf 499769)) (node (lf 16376168596) (lf 12818513928) (lf 16376168596) (lf 16376168596)) (node (lf 1153058410315284664) (lf 97862440861704) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7748434236364146507923) (lf 138546787147822) (lf 8707746009480191049784) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 8265042150715703230492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709957996704) (lf 105013293285396) (lf 123709957996704) (lf 123709957996704)) (node (lf 8658067569) (lf 6567788564747913576460) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550643867) (lf 1117010366271782998) (lf 8707773037675025088580) (lf 12550643867)) (node (lf 8486430125394151096454) (lf 963870381587300406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 103360469073980) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375413) (lf 9003056020057410568204) (lf 3375413) (lf 3375413))) (node (node (lf 1368227) (lf 1135009369000722448) (lf 1368227) (lf 1368227)) (node (lf 7315431437) (lf 9298122893429356281928) (lf 7315431437) (lf 7315431437)) (node (lf 7718199347) (lf 1098993770618060882) (lf 7718199347) (lf 7718199347)) (node (lf 3162467) (lf 1098959680724205588) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 9002839861568947552294) (lf 155659)) (node (lf 1342130966160039946) (lf 1008923970718318608) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 6510223439) (lf 9150593980134220103758) (lf 6510223439) (lf 6510223439)) (node (lf 16980549875) (lf 828739301008310280) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476885643) (lf 981891931351760920) (lf 7674692309255023198258) (lf 11476885643)) (node (lf 135802102669491) (lf 963853890657894424) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287234073) (lf 891789698409218060) (lf 53332287234073) (lf 53332287234073)) (node (lf 2072701) (lf 1062952873400696840) (lf 2072701) (lf 2072701))) (node (node (lf 3691175943) (lf 981886984287633466) (lf 1044936275599753272) (lf 3691175943)) (node (lf 1564735) (lf 9298275991627431346204) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1004418177033715754) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 7674674273965792755724) (lf 3318163) (lf 3318163))) (node (node (lf 720662262378037388) (lf 1135043456478969976) (lf 9002947965552190685254) (lf 720662262378037388)) (node (lf 57730333810761) (lf 1116994970222854202) (lf 57730333810761) (lf 57730333810761)) (node (lf 16846266603) (lf 1098986069003329604) (lf 16846266603) (lf 16846266603)) (node (lf 3473729) (lf 7305712375291212873748) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3408255) (lf 7674737338654227218470) (lf 872488965)) (node (lf 25841409253391) (lf 7379400274593406222360) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085573321) (lf 1117015860944175200) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880279) (lf 882786895388639240) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 927831143905607708) (lf 9002920932959310135346) (lf 5301739535)) (node (lf 66524279136281) (lf 900805692213280796) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331803290) (lf 1044957718492545036) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609204256956) (lf 1044946171204288520) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 48929945329673) (lf 136350381572160) (lf 8560181066288524214332) (lf 48929945329673)) (node (lf 680003) (lf 7516717102) (lf 680003) (lf 680003)) (node (lf 958565) (lf 1044940128856637490) (lf 958565) (lf 958565)) (node (lf 3293461) (lf 882782498684698636) (lf 3293461) (lf 3293461))) (node (node (lf 1319063) (lf 85766202163216) (lf 9003074068540780544074) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 1135017065582231616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484325) (lf 945866978798223434) (lf 16980484325) (lf 16980484325)) (node (lf 3162443) (lf 7231970434992514236436) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1543577607) (lf 13086605328) (lf 6789203553321033809962) (lf 1543577607)) (node (lf 837769598262853778) (lf 819738699360550936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698569875) (lf 105015977410568) (lf 14698569875) (lf 14698569875)) (node (lf 113643491687329514818043960) (lf 846770192460890120) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5570256915) (lf 109962102112302) (lf 7674692312553558081592) (lf 5570256915)) (node (lf 67623924949035) (lf 9297996768450533867548) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 846758100181942292) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 6124985642184786214924) (lf 2105535) (lf 2105535))) (node (node (lf 101165808427158) (lf 963883583041880142) (lf 1062952873400926268) (lf 101165808427158)) (node (lf 98531217821732469624815622) (lf 1008926169741606958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 105015709204536) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 9002920912068589207564) (lf 3162407) (lf 3162407))) (node (node (lf 4362346525) (lf 136347495284752) (lf 4362346525) (lf 4362346525)) (node (lf 5033730061) (lf 136347495825472) (lf 5033730061) (lf 5033730061)) (node (lf 13577312605488510992464) (lf 1044949469739343952) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3277145) (lf 8707754996888236507156) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740205138888510980100) (lf 138549404860432) (lf 8560172049193664806954) (lf 9740205138888510980100)) (node (lf 958525) (lf 1116976278525181976) (lf 958525) (lf 958525)) (node (lf 103367511432038939215151126) (lf 129755190755336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 846777889042399240) (lf 2056315) (lf 2056315))) (node (node (lf 1946361877) (lf 900827140072210486) (lf 891813887195267128) (lf 1946361877)) (node (lf 1548349) (lf 8043708243428550230044) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1062954525352886292) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 7674593209172499939340) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627467) (lf 1008926174237950042) (lf 8707800059272789360708) (lf 12550627467)) (node (lf 44535120453701) (lf 1135007169977516086) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196226605860044872) (lf 1098981670956818492) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359031) (lf 6936723450620822208532) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 123151745286160) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 9298140907827865796680) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 129755190755416) (lf 16443662515) (lf 16443662515)) (node (lf 3178857) (lf 6936741474914936373286) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 7674692302657953431590) (lf 1204357)) (node (lf 15771984011) (lf 119854284357648) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412305) (lf 9150566962934502342742) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135043461982863588) (lf 909804095508938760) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1155085) (lf 107212585173016) (lf 9002857882564526833714) (lf 1155085)) (node (lf 135801968320663) (lf 981868289167409176) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438467608) (lf 1004413776973873164) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389500989) (lf 936856480001851400) (lf 8389500989) (lf 8389500989))) (node (node (lf 10268893319) (lf 1116994973108994106) (lf 9003056044246666379320) (lf 10268893319)) (node (lf 516143) (lf 1116992771199516718) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1099000916034355242) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 8707691942095406694412) (lf 3211529) (lf 3211529))) (node (node (lf 846764701413179532) (lf 837753097467133968) (lf 8707908146763358076998) (lf 846764701413179532)) (node (lf 99135754527527676485877828) (lf 9298059835337991585850) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 108864469663814) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 8560090972305744085012) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 909818390100131878) (lf 1409392645)) (node (lf 91277957943849737030778894) (lf 702645112269930520) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123159329751240) (lf 105012755791880) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577650871) (lf 945837291111350280) (lf 16577650871) (lf 16577650871))) (node (node (lf 113259295359110) (lf 1008895937198424092) (lf 9002947954557074407474) (lf 113259295359110)) (node (lf 66524816023577) (lf 1008892084880785436) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510305309) (lf 1098983321835044876) (lf 6510305309) (lf 6510305309)) (node (lf 1056863) (lf 114355115524104) (lf 1056863) (lf 1056863))) (node (node (lf 84626873552489231146975240) (lf 981894675969933379) (lf 7748542341442337062972) (lf 84626873552489231146975240)) (node (lf 1728707) (lf 981894675969933358) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1098976173398417458) (lf 15638241477) (lf 15638241477)) (node (lf 3244315) (lf 7453376395475658784780) (lf 3244315) (lf 3244315))) (node (node (lf 1269911) (lf 1008892084880637968) (lf 1098992666073038928) (lf 1269911)) (node (lf 129207314768011) (lf 1117005965339246656) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211047) (lf 122609103208522) (lf 7584211047) (lf 7584211047)) (node (lf 3359055) (lf 846758099712180244) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 13086752784) (lf 7231952432688632627242) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 8264961083723387158552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14161584277) (lf 108858027065352) (lf 14161584277) (lf 14161584277)) (node (lf 136905775554745) (lf 1098971775351734280) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403094675) (lf 119857706909742) (lf 8707709980683172020280) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 981870486714056732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 891794096455729172) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 7231790286609372577804) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 113260637323342) (lf 7674737355146901635140) (lf 3959660571)) (node (lf 113812943986823) (lf 123152819290158) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911015) (lf 1098983324787834936) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 9002947933666353479692) (lf 3162411) (lf 3162411))) (node (node (lf 6509830169) (lf 1008906378532012048) (lf 6509830169) (lf 6509830169)) (node (lf 663621) (lf 8043708267617806041160) (lf 663621) (lf 663621)) (node (lf 1990771) (lf 1098992671106433104) (lf 1990771) (lf 1990771)) (node (lf 3277149) (lf 9002920916466635718676) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1138699) (lf 819738699561877528) (lf 9003056036550084984874) (lf 1138699)) (node (lf 31339772796967) (lf 8043681219631762702360) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 860268902083624972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 945857082320945160) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312403) (lf 1008906383028650038) (lf 7674755362948341383224) (lf 10537312403)) (node (lf 4094124061) (lf 8265105201110486532124) (lf 4094124061) (lf 4094124061)) (node (lf 942183) (lf 860285396503117862) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 6789203536828359393292) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286173) (lf 1117012567442522202) (lf 9002956971651933814852) (lf 1286173)) (node (lf 48933703852103) (lf 9298059833138968330294) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257865) (lf 1004413780731969604) (lf 15638257865) (lf 15638257865)) (node (lf 3522871) (lf 7748380189865518874644) (lf 3522871) (lf 3522871))) (node (node (lf 1324114368627269638) (lf 927851479636181008) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 131405666967751) (lf 1117002666804641864) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 134148203995224) (lf 16846315699) (lf 16846315699)) (node (lf 3342697) (lf 6936777503711955402790) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 8707709970787567370278) (lf 1204359)) (node (lf 1400973) (lf 1117015860944044048) (lf 1400973) (lf 1400973)) (node (lf 5436416017) (lf 9298167937122211463254) (lf 5436416017) (lf 5436416017)) (node (lf 7986896983) (lf 1044912086343319560) (lf 7986896983) (lf 7986896983))) (node (node (lf 1946296333) (lf 1135014318682636312) (lf 8560172053591711318066) (lf 1946296333)) (node (lf 9076653869361651826838) (lf 9150593950447406153752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 945860934504169484) (lf 1794139) (lf 1794139)) (node (lf 141304224719085) (lf 1062957271447273480) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642899) (lf 113260637044800) (lf 7674728343549600366652) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 102262098051118) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315726437) (lf 882810542271004722) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 7674692288364302270476) (lf 3375377) (lf 3375377))) (node (node (lf 778273) (lf 963853888912556048) (lf 8560226109981379395658) (lf 778273)) (node (lf 128107132035269) (lf 9298167921729048674362) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 1062958370959122502) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 7231952420594004721684) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 10939293760) (lf 8560226090190170095654) (lf 4630683653)) (node (lf 7717969971) (lf 837753097467314200) (lf 7717969971) (lf 7717969971)) (node (lf 12470512453668972421186) (lf 81370235961352) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077785) (lf 1098959680723648520) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035172900632860393480) (lf 1116999920441557020) (lf 1062947375842787378) (lf 10035172900632860393480)) (node (lf 136901614297241) (lf 819740898383806492) (lf 136901614297241) (lf 136901614297241)) (node (lf 1024097) (lf 747678908379611156) (lf 1024097) (lf 1024097)) (node (lf 974959) (lf 1062964968028782600) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107210760) (lf 109962102440008) (lf 9002920938456868274236) (lf 84628054252200188107210760)) (node (lf 13490495621) (lf 1135017065582231598) (lf 13490495621) (lf 13490495621)) (node (lf 1099008067021611204) (lf 846777891391242296) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3473695) (lf 8560181039900245147660) (lf 3473695) (lf 3473695))) (node (node (lf 1237135) (lf 102258474074128) (lf 8707908153360427843666) (lf 1237135)) (node (lf 1053962173196812426) (lf 1117010363385823296) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 1062960569982378058) (lf 7449731119) (lf 7449731119)) (node (lf 3195219) (lf 7453367392674450538516) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355901063) (lf 117658683621392) (lf 7674692304856976687146) (lf 13355901063)) (node (lf 499763) (lf 8264979098121896673304) (lf 499763) (lf 499763)) (node (lf 14094467220) (lf 114362027737096) (lf 14094467220) (lf 14094467220)) (node (lf 136905641238713) (lf 891810587452260360) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161207443) (lf 10939662382) (lf 7674728341350577111096) (lf 14161207443)) (node (lf 102816351084699) (lf 1134992876326354972) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288929) (lf 936853735786283028) (lf 6510288929) (lf 6510288929)) (node (lf 1958079) (lf 666609716570521612) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 981902379597906006) (lf 9002902928456405270596) (lf 6107389979)) (node (lf 127008023109831) (lf 138546787516462) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 909830485197799484) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 1044912086343942156) (lf 3359023) (lf 3359023))) (node (node (lf 10805813401) (lf 900822184887795728) (lf 10805813401) (lf 10805813401)) (node (lf 663565) (lf 8043744296414825070664) (lf 663565) (lf 663565)) (node (lf 7986896979) (lf 1044950575089516626) (lf 7986896979) (lf 7986896979)) (node (lf 3473761) (lf 9002947938064399990804) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2885902347) (lf 878304192119652376) (lf 7674674294856513683506) (lf 2885902347)) (node (lf 65424633258023) (lf 9298059816646293913624) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 801717705861644300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 1098979471933243400) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312389) (lf 1116992774085738550) (lf 9002920936257845018680) (lf 10537312389)) (node (lf 8389140541) (lf 981870488190664732) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 1062940778773078054) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 7674647252368028483596) (lf 3162371) (lf 3162371))) (node (node (lf 4093878285) (lf 123158389456992) (lf 8707908145663846449220) (lf 4093878285)) (node (lf 48933166964745) (lf 9150593966940080570422) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712016073) (lf 107764958036036) (lf 16712016073) (lf 16712016073)) (node (lf 3440955) (lf 9002758786880050085908) (lf 3440955) (lf 3440955))) (node (node (lf 1035927981061849222) (lf 109958679560208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717199) (lf 8265105228598277226574) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867123) (lf 1099005865245966440) (lf 68727597867123) (lf 68727597867123)) (node (lf 3457393) (lf 801731999043043366) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p36174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94a229c33708a50da6199836888ff135c23f447d89ae11f223dc4d708f50a6618d8298853b0c6c14e425783d6095a128c1eb04a109560f58254843707a410d436b86660daa1b3c33306cd0d8e199836286cb0ccc1b243bd866a0ef21dfc335077d11de26b847688f3135c23c44b189aa12c2256c4d5095912ae26a84aa895f135425744e789a6139a272c4d309c94b0e19992c2a57f0afc95f521d89ae48720cbc1eb032d489618d9224a3fb01148fe52d78a6a185a96ac13b25a71f74399c8150e654b460d18180a59f03ec0a452cd8a16185a3e4c7e30f911dce40a8772a597059c0c652c983c6053a963c17124294b1603083a4a58701842ae836aa58307ac340867b04ad0cee194833aa57f0c6c31681190539477e0b791dea57b046c95852bb8d020b9a270c4cb09c14ae618d811905314ade3ee8813902a204a95ad2b502fa05fc70452b59c5a05ec70852b38d921b4435252b189ae18cc1ac847ca55f0e941d483f106d54ab619a859d0a3513a626981e30df213a2174c31905d14aae0db8146a553078c274475d8f0e1d722adc55b0aae1b82953c1df028d4a9634082e8a5471514029856d00e24a863fa871b8fb21c6a906c5d30ebf48343af47ed815a08d22f0c5490bc209fc27e81f90e261fb2175c31905d54a7e18c868105d54a760b38192a53716242c59166893711ac24d529980f6084294bc3a9074a0fdc1b55295a52a45e41c09158a52b0e341ba9190a527124c5f05291891612142448bf2a51b4a3409a812f1da54a36789812d1dbd4a2e945928d07963cca947c38d0a460cea946c3d125173d341f18f2aa5131b44363866aa50f046c23d5285835a06dc0a45283863217ac2f782e6a5030204108527f8bda117a3cec7d90f3949f60d681b7029d1cbe3ec872ea4f714e435186168e631e1c398527987c60f9471052778a02140c34652758b760c5c0568232a4e71ba419046af81421abc02c802aa4e31d5c3a2526fa4a61bdc370526d8666136426b836aa4d704d40978f9e8cb3196433086e0a4d314bc295918282a3146c30585b0829b05340d78150a4cf03942294287862a0a1a932c7170f3149061889240a4c70f8c8b5424b805647cc125829ca4c302241dd525f82d205941dd525d8f12496e416875ea4b3046c0a752578de2132c2dc83ef0ba6495690687b6a4a719f433d851aa4a316542e2524d81120ef27aacf5522de49348b04f55a4a20f3c1e68f54a4a346841f38f44a49f19fc355524d87aa0f34796524b81120efa924c683089a12b2923c30b0d594916922916f07ca3d52922c3e307d23cb2921c7910fc31f8c3f0524183ba0c9291fc67902be0b5291ec4d309d148ee0238344a473184435441978bf203941294195832a06b40cb52378a96015c1a7523583da48a603787470e2f207438b47018e02443c29b90e30a66488e1f191108e1f0f3c91947019cf200cc38090f924461c3a913c12900e11c3e73c90e3071a00cc38090f9065a1474913874b0e1e1e7419d52279cf200cc913466d8f2e0cea334c66d0d9219a2380d2350a0a140438083290656438c877853b22220ef41f887a187ba440a380d2351cf214742828501246e438c29d9111077a07b43a287010f420f74881922907e20e048775237a46a39e41c692370f2e1c043d085050a020ef491483d7220548de28e833aa46b39e428e80891e2600bc91a90e306520e3419d8e7901123c4c017851d245948d60448f130a760fa4888523384523c4a918c3e1220548be1f38f12a45b1e74387922b8e9607b2914c3eb07e243bc2a280530699489e28e81eca44b18dc092829ca44714ec1e89110a4430fac219403b807614c40f6521f8bee1a2c12a521d8c6e049423d472d8ff21cb290dc6550cb61b8290cc0450689485e39a87e3102d485633f84ac89d7134c2755211866a4842909d213028a0402909d205038e050c08052118b3a024c1de52098d120b9a902c0d701aa071a8e7c54724121d3e2b692050e9d1abe0c181870142071c06a91ce8d5b1ab436386aea39f079c052802b0306473a8f6d1f1029d473e0c391ce8eab07ac8f6440589b21012389c7130ea91ea63ec87a8a41f1b142e9882b241b20b43fd47af90361eba905c7010f414826000854703ed481e3d0920590361fba3abc81b0ead480e08d81c68f871fbc40392008e171c2c3e14007800e00043f8c54506991c1638287f0a40315b427b8608a3fb14dc8fe47a38e0a1e8a8ffc6e70ba51d4640e8750a3fb0cc41cf83448eb31d4440e8758a3f7206c3a751f98a8e15b28fbc7df0e47200439151f5823e048c01551f38242047401551f1822e045401551ef8cfe05a42564b6d815a0312191c3110645296e06c8252949f296c5b682b50552293a5b6ca5b16da0a9c5374a5b85660a941588a5aa3db03642f78252a3d706bc0db8192a3d30f4c1f290dca3cf06c40dc8192a3cb0f8c1f28f24a3c30dcc1c683891d49476e0f3850b049207fa8ecd1db23c247628e9d1d304ce096484751e39df2098c79351e184d6096484b51df8d9e1b1c10982eaa3b7099c8ed51d9a3b647628eec0d90056145c12a51db84de097c84351d9a0f2098c86c51d797e2108c4ff440d8836107c2068a06a3ab0ac4159889aa3a741fc12f90cea3a301648e7c05d038d473615d81190299472e019803d007238228e4c1dd0641) (ReplayFast.packedGroup 6 0x29d29ddc483090a29f2548c48d09022a42071c61b0c99037e07180df038d4ee62418a30a76f469c7b083cf22f52c0e25f84c109662c0a9dac44708ed4ece0ea82ff0dd20ac419053b18632059c0e3441782ce0baa20ac415185e288c20b8c10882b10542168419181d105650f841514154dee089937aa75f062490253ada71247629a4c30926914b3e0ee92ce93ef103c211841b13ed4eae9d58a1f0842288a952c16725494eae2118425185d4ea615289daa74f076493a86f324b61e2419253a5839a1b9c04f9354a6971d049a553a381ea03f4015534da69a030a9d0c44708f54e569ca816d049d4e7e29c8616a73b01440fc539b80d204fa9cac197272a09429ccc0510e794e5e25f84c5160d4e562fb84aca7271b4490f829ca7230a643188254a71f058c07b818ea71b08ec91f538b84760b529c2c11327094e2606c824ea70f049423e5385899e0c4c312823b050e1ddc3f55383815e02b45a15381888e1b44256537f866e0cd4255537d890a305a9bdc625050d4de60a7814d01fa47c29bbc01f02011cde39b87baa6eb044c3128836a6e71b1c3659371895e4dbe0dc84048e531ccc394536d823620ba9b5c1b9095d4da638284fca6cf111c90e475b84220144386875aa6cb078427353638d120854175533386324cca9b0c7330f1a0c929afc6f909c94d7622d86aca6b705a40c9535184264d429acc7c70fb948d691a83eca6af02bc0615313a6260cea9aac5ab26494d4e37c92eaa6a3091c015534f82c60594015534d8e461cea9a5c7fb0ba14d260b3929ea68f058c07b8190a68b13849698140a687158410353418d921b44355533f843608b299ec6e905ea4c0299dc3ad0f6e0fb299cc62f0dc14cde1d693358b7e0fb2999c68505d24cc62f986e0a65f15b4996c7050e8d4cae3c887e109c14ca634482eaa64f1be491e5325815a16ec41a52ed86024bb291ad23501854c8e05680c2a6431a0498fc6f90d554c761049274a407135c901531b90161e2a98cc67f25d103ce07c80f300554c5e07d814ca4af495c2e853158816139297dc6f325f54c4e3a6879ea623496c38f530fa3e60a7a986c0b107dd4c2e37485ab25f54c2634584b0a60f046414e52af8b724aba982c0ad26014c0e02180a4a6030c8c96e80c2a5ff1a140b5824d05d94bf62dd92fba5c24be693985d0a5ef492492552f5836206fc0a452f382320a7a978c3550a354bbe085813ea5db1ba419152eb83c213aa974c169095d4b9e22384a8a5cb15741b452e383be03ec0c745d582e61a2c25745cf8baa1ad42e752e1839e4b7e3798322a5bb1c943c852db89ae111c8f752cf8dea0c8a957c0af07d94a8e39180c4a51f1ffc2e952738f26201292bd23909c11cd639a8790a4731f8440148339066031291ac7b70e3d48062df8234a3bb1c2c3cd51c9837e053a5b6d1f701891cf6386873c906f06ac3f3483581861744419c727100920c60ef92ce905f0d4c23e482d824a18dc90e84490542039412a482b81ca17e412a46af80861aba336c52d0cd9208e19a92ae84970c6c12541518a720542410c521240120761c092a2903700cc91a47c38a421f0a40ac41524ad203e0f591dc900300d494747ed862e1fb23f8c31124e51f8e19587f08fb31bdc91c432586220c92119c31704650ebe19683ae8f7307645b6434986560d221a7c32b069d0a2618a8288846b0c5c11a4285862a0a12141c31505050b4e18982d2846f0c5c11b479586224722190c31106410c7e188831e863b0c4418e4443865e110a1a5c32b06950d36195834c86a30cac1a8443f865e10fa220c32f08810fb626883ec8e6f1e5439b47938f2a1e4a3c2c7950f091dde3ca87768ecb1e543b247278f2a1c9a0d5c7e303551ce63f187388f0f1f8c3dc47258fc61c9239ac7e30e6900463c380108e9b1e1c3a6471d8f0e1c72386c7d90e191f463ec87d08fff20043ff476190021d823b5c8150ed51f1e40a87c68f5b20543d640d39046034a405c82310411df6411877c8ed3208c3b44741905a1d02388c82d0e211ede41687b68ef720b43bd476f905a1dba3fcc7f910151f5e3fc87d68f9f1fe43e747798ff21de20b0c80f02c11f5640787d48f63203c3d847cd903a1f3239fc81b0e7d1bfe40d86fe8f7b206c3de46c590661b123f5c8370d891fa641786c48fcf20d4362474390621b123a0c82b0d8913f63f484fc8e7f1f9c27e473d8fd613f20d5c74103551cee39f81aa8e6f1d0c0d547298e7a06aa388c73b0355058639b816081a71ca406940118e220042386c70d00211c2638480108e0f1c1c00847038e06004237fc6ff00210b5618982d485af0c4c16b446f899e11ba238c4cf08e10fbe26883ee888b0cbc22252c789aa4b1a95dc3192575485626a9214a553134c954528789ae4a1a956c1e925594a9618c92a4a4831bd492052818b164a0292fc33524bd498619a9260a4cf17e4933524b866a492a96cc1e12479487e0f5921ea47f0c4c91f524d866a493291bc32b246d48ee198923aa4330cc490c524989aa4922904c3192411102626c8408868b0cc41a244a989aa12a21e0c33507810eee19a83ba87730cd41dc4a5b83d6296a201c4d90805100626c8400880f1364203429b86360a6a14fc31b053d0a8618d82a085db0c6417642e786320b9a172c31905c907fe0f381fe849f07ac127425383d6)) (q (ReplayFast.packedGroup 6 0x15b46cdc20128553076915839f0e32014ca28836d0d9e06cc22a9433247a30746cd8ca51bd6353c3d587e307d650a46d983d1045237ba6a7c03106361c74038812d0586353a6cdc03100a604bc038871524161ef46cd8ddf08d603346d6c34f09ee110a6cdc5450fc60d3c1f5846b285236b454c83ad09062a5260ec6db285e070423e831b19d6339c671846b183a191c1618cc88e33014c1b683190d9e0c6c36d863b0cc6183422a82510e3233ac6738ce3198a151423580d10bce0d3c6cbc4431a571c2c3d3471986da1c641308d2c8e3300c4029812f00e21c643e7849b04c234aa6a2cc41285e1b3c0d98d9b18aa33546cb944d247a3514306943a9a8b50bca19812f06362a6432382c31a892a6654c84b3153d5136620942f19aa368c230940504ca348a6edd43119b20d14a28836d285e116c22b944d1bb6368ca1783190636098c9c48d229bb706cc367923d03761b5425686db0cc60c6ca2a8deb1bea376c2a285db28b25176290856d0fe61fe430484bf28b712e4614545583661b3c91e81bb0daa12b436d8663285e070423e94551bbe11ac60e86cf0db6198c18d9458a8ab014c36786db0cc650bc0e0847d063651546f3846b183a5166161942aa8ab1514290863f0ada1fbc90587e3069e0fac23594291b5a0eb454c8485185151360d986cf247a06ec36a84ad0db6198c0e0847d18aa31aca268c66a8a350bc0e0831903660c6c094814908b6115c9c4944f28a20db4a2a94579bea098c69654558066514c6ff82631a5d514e02980710e2a482c2a29445069e11ac6f3522ba85e080c1d34d4b988248ac22d943119b2080c22b81c10366352c100814ea8a331cc1318c46a89f348c1318da29a9706ec36a84ad0d9e352c1e983e91b6637bc2c885b1077e1aa4011830b020151366398c630c7e512e2358c1c9a971b3c36d8663036648f40dd86d5095a50bc0e0847d06360804a158c1d149e35142358d4a983b30742598c16a893122c2488a0ea88f28444d38485143d48ae620943119b20d14101836d188250bc9158ce719d6335461e802f288e04d41008cc8a88f014c2a280710e2a482c1a7846b19c6115467a94458a4218fc40e522b8db63104a1781c108fa48ac6338c55288a04c41008c4aa88b025c0bd8c6b18ce06cc0e081490d9e06ec36d944718c611540c78c730cc65112a23c1b3037611ac0c78a30a45748ac620487d89a202c40d5487781960c6418d80710e2a1bfc43b823b10f9511631f8a38a87f265415689989b4f0f4c6d3522b86da50bc18d922b03fe012c00f943f288a04bc18c831b04c2093c69654458a4a00dca21c07128831c5c3a381eca87f0c6418d8261049e34ba915c36d0a8248ac6cd8deb025e014c01b80710e2a482c1a7846b1bbe5014a1ec2611a5d48ae285803706da1494a1d943d2456014c19580370e3601c4037812f01361c340658d2ca87b0c6418d8250a8770c6418d826104a2348a66cd42f06320c6c0098015002e00b40238045067e07fc284850b0a82154c12b943719b233541308d2299b333646758cdf187a14941c0805303da1d1490592210699336618c831b04ae3364a1cc261188d336618c831b04ae50e41df83d319b150e60e081b32866052413086cf0db6198c6978d2d1a720e54097863f14f950d62978dfe9a4b01ec068943503d9336666c82611a4950de63b826118f950d6386874aa863102c0e286df285e101c36781b328620cfc27589f793ee10345ec841313f950ce36a81bb08aa12b2a18c345040650bc20583a6a85f0c6ca16c55d00c207faa15d42b285a37d43208deaa85b191c3218dfea857353c6a8863f1aad50a618d83b90776142400e81fea84f164492554258a6e0e7c91d5423803a0292a10c13500e1505e2a28348a8132c441578a40a80b0c6418d80e50bf2095a681c5910b6133f65e782af16d51d963b287ea99f317bc1284cf78b124a6265ec31928093106a048cf704c6340c1308cbd188200cc67e874b03da14c422d8cf899fb31040198cfd0f3a505c67c8531283d505ea048cf704c232f41319416a83f0e2c19d541d8c760b0aa0dc3810a8a5066029834ea82f116c681541580824f32a09c55106d150462f380d10885503e0e081b3029d503636786db0cd5502e36786db0ccd502618c831b04a24e242f78cbd04e2340aa03c7f90e915016308830ca80716ec2e853d389164f4aa00c2ff0fe14ffe18986770e814ff617c82ff17094fee17a81130c4a08ec15282870fe24fe63b78788a7ef1bcc980c1d926014cc62fb9330a7eb3e941389108a7e714f490c53f1a47a4fbe364847ca7db16ec21585d2a7d706c420253e98b2616c29f3c1b709614cd60589334a7cb046c0a453e382e61a2c25653e18dee184433353df8df6199a9a2c1d700d210a49a253dd8df64b6296ed2dd06494f6e0ab867705a94f66183929ea7af18d415053d58df648f29e9c10b0c3611ba9e8c7730efd4f3e3be87e8a79b14c419d53cb8922121461253c98c3a0abc32553bd855e0424144c61d05114a4e94991150c86471a949c63f0c8e4462948d291153e29e42438a8ca5234a449498c1c95232a449de53c7891e123451c53c582fa05fc76f53c3a7864f142418bed096a2fea9e2cae309862f9a9e1c48d0902305c25a8c249523123c54853c1824a11fa9dfc4b514754ef69dd8be50922) (q (ReplayFast.packedGroup 6 0xe64a258d90a9270f7c6d547378e6e0fb2a48c78707d9523e1828192a91b523466ec3d319b9523622d8d7787a60f946bb54838bde51fe06c82549bfb015c2a5834c8e131c2c3844dbda56e1942657ccaf1bfa0f446de4cafa8fe520c657547f9bfa51faa45c4d709aa13641dd83b9004614442294dfd89aa13646fe9261195d522626a84d9012616741e054878bde09526fec3e928e237f2a42c42115092a6e2598a9aa90708a46fe5481a6361a62a3fc3d31b794efe9df947f152a130c54d547f896e12f4550547d89a6136421a547b853e09423ccc4970f9a1e62a3cd28f064948e691c85d2a79f19e49e7938ca8ef1bcc18f528fa51e1e3aa3ad44100e951ce3fc87f2a4cf0cdc933547189aa1364a37c591077151b637c92d8a8d71a2c0b982eaa8d30c0417d8a5ca5cb018497253bf94664efc51a544985760a7aa23d449288d519e3be82d4a8cb098c1388e28a8c71d140f646598b6214242c7858d0cb233baa30c52b03d9517e2a883668e571ef4395545d9a5610faa2cc63f0929515e33f84a8a8ab14940f654538b220ef2a28c6090b5615a2a27c59d077d513699681ec80f30cbc06780790dfd50ee16c8254a86f15141c08053069950ce1c09192a863151c9ce542f8a8a0e042b6542b8726172c2b554298ea21c0a72bc26104da39b47488255058a0b649388e56a83b0a2c12952718b1207b49389298a783024404982eaa6d318dc9e0533d8a0213fc1f88367193f00741de4c93807200cc70944318d9e06cc63e8ca5247a10c422c8c9e886314c40208431191b14c402081ec886303442f387450e961ef43ce844508860cec250846b07ae0db46498c8d19320fc421852358ea21d1a662c465246a331412f8ccd84c23332627c38b189d4c4e1c4838b18d53316662826d1a354a862498b06a46b11941129436a45b485c326444581a2179c222522b825e01c290bc793103137d6377864d1bd720646f3c7930649377e37783249b6702b40ec933c9b1b0fc42194d11873a1602336d1fb03ed119611c84650a6214bc68844658cda338c6c684651a9e32da232cce308c936366c68db304e2353c6ff4db3840a09c46d94ddb8a16140c2c04db386320c6c13482510bde355a6c6cceb1b1a08146644d8d844a099c66644658bfa50142324d83899e110a677c5330b01338e18c831b2711330615682b7147931de2d588348cdb0c6418d93891b06363463b8319063619b467c8cf48cdb501467180410652088c2a383190636176c12782510046144410d8cc11b6619b439f8589045233ba6d9c38919cd366e00b8023014936366c180410446151ca028319063609c412782510192008c2eb85110bde086c65b8d131bce07b419487450f7a1cfc22285890b16127c70194271b85360e11c8319063633469c48d1104e233426bfc38118a135ee03792a10ad535c601981ec9abb15142b54d51807a00cc61e4c41858e341a111cc410406088a6a5cb63055e2eb2122d20b0f2e0cea111c245044614942988d829a8b14242d84223988209141114d3981a21bfa692c10b01c6337e90b813a90ef500c3af87ec8447088c43b4c5180a601c25cac5110c2d088ea1783191a722e546b88d1f1a8a0cac12f82611b1a356466886a3061a314422c818b044600cc0298d7b190e34946834c47825250725cacd4b188e097c1138041285e35a46ae837306762e546274c479a7250bc66f8d2f0082311a6a5cd3904c609ac1008d189a8b098c68f4d3986320c6c128824f0a16348e00f81fe9a230c6418d8d8d19f2347a66fc3190636348c67c8da290ef21dc6c183e31bf121de43b8c51008250bc62a8c4786e6311a43bd42f10ee35c41c68cd98082311e98981ec988714240ff45dd806a0f641f383cd0bb921de2a2838100a600cc43b81ed0e8a1d2c3a3920b0e361c141a780710ada122c6bf4b95806648b243bc033065648b440047198e9a07b22eec5450702014c3a2874b0e8e482c38d87050fc601c4037856b03a602bc2e3923484af1674049821a848b1c6419e8c410e32147429b853d0a760c6c27f81ff0632140400e8503003e095c02594570632086ca17824518e631bc62a8c6b1886311c2c4832b0a8a0df431f85dd103b4da42b64245a85e1b6c0e0847d289e366c1bf86cf0db6198c18c821b038206cc18d8be5167a2e545ba846b048a377c6888d2f0066115c105814919d604bc43b424586fe0cac18c821b0a8a15b43f7881d1a72380c689824518cf162439f481d863600cc40e8129026a098c1618d1898c714241de4c1d82f6337a38ccc41286233641a28d4b24560e7ca2886db285e070423e836d06321b3c0d9831b1bb6351438c8c3d18d6319c2a28c1d18e61154a198c63247a11ac0668d510c7618341288c470bce1494221856d0e0a1efa6a8cc3d019a11ac2a28d4f188e179c22187bf0f460d241f5942918b212845458c170922304a6a7c319063633e260ec5450a4218fc2b687ef0f7a0994623940518c611ac06685db08851c66195943119b20d14915839f1bb651441b686d50d9e06cc0dd80530e3230746a78ceb18ee339c67a85450a4218fc2b687ef24161f8c1a783eb08d6338ca028cc5247a1774a2e873f095e160c9264d4f86da0c6c6a78db305860c6c5278d509b6700c4097944528a650141308d389a9f014c1b68deb1bea15146a785210fee) (ReplayFast.packedGroup 6 0x7ac491950d12095606a5488eaaaff040c150557d835e0a72abdc7c90f210996084861d04c955e63c38790aaef00841b35575839e0bf419055738a1614442e2557183020f7c1e99334aadf185c8ec522d856e4ecc301922c8893112423d556d8c364ffaab5c1b7242955a623b84550749559e1a98476aacb010c08054a983ce07ac14d454d8a9a1602914c0332452371a969c5c3295104e69698138aac71134a6a522fa22248bc8714c2d83aa03bc17e8c2caac311ec23b812306cd557e19b833308ed55760f583370bf2146aaadc6cb0dae15fc335404d809a01baa76c2ad29d955668fa847c8ca71124943464f8ca61acc3275557889211daaaac0b7038d554e0e889aeaaa3046c9d0554f87d23cba169c67705a553de15b94f6aa9b1dcc1434cdf99be19329e7c4cd279d552e37684e0aa93049415054bda97652f41c09464a79f0c549e7413b81de04eaaa3c2631cd155160d684acaa870adc1558b80aa8306dc150553f82125362381c7170e0554f630d8470a52b1bc427051e1a52a4782a9dc48f09222eb2a3ac03328e91ca6394813a8bb3176439f55398a960d42a9bc0331b8e0e040299228aa6b049414f466d8cda1d12a99c03300723882a98c5e50e7d54be764917f06ea465aa96c3090d5554ae0d7847caa5346ac7b283cf22fd3ffe7bc82611ffd549e7f182612179542e070950aaa4b073c18087f0aa4747047af952187ce45e2a8fce3d04c239aaa8ed15d1d8a3aa41b88e9ea2bb54748ae837f22f554761ba838b232539061308e40aa3703bc09b5465a8ca38fc1308e6c8283050471d5519807a07b20a0c2611cd104f60a0819b0279545e6178aa3090a3082a8ac2a913a5544e53682b5179d544641582a0aa1f1bb46de4bb59792103c5da550d82e60bb29dec6ef03aa4ef2504ca09081e28728f0cec323c23a6a383ceab1d960dcc750416182c21c1aa85c2db04a9541e0eb84910c3a04243769506aa13111c22e550789c21f74132c7330ee6204ca6c813b04ca1932a82c6e50c061932a81c61d021220daa80c6ed03ae124427054ff8cea1d023acc75903ed53f63a987a9246d53c61ea83eca5df122c97753f983ba53c29ded3bd27f20c82a7dd20b069d53de0ea94f6a9f310bc27552d5a5aa1382a7bc49129e153d69028100a9e70e041c6915ca9e31bd49958794a9df19048e24dbd891a36f427054ed8c3a194295bd2b709c153ae40987fca8831dbca2054e981ba094aa73c0e104a55106408864c8d5f079c357406b806601aa692c48b1a49092e28b824aa8570764a20443188ca10c2661c5271985177628f942a8a5314a42ee5345891e4d1243bc5bb10ed4e9621293a4a5fb1bcc97e530583b24c12a64c54d299152de07094b6a98300e40f6487d862e21f299bc0b1266d4c8e0ec9322a8930484a6053db82325122649c04119254d6e17d93daa5db073c976525983c24d6a400c1e324b10ca619488008f2b1bd43ca51ef89aa47baa72d4e529ce246c17988c0a9cf0bd418088a4a9cb241449882fb114d538e0b382eca9c3162410754df8a5a507a9c3c637270d53762a6854f0dc1536e29b9218a9b3187414354d7888e53560b484aca9a739cc1348e30a9a3017c1b254cfa99e0e1c1bd9158a99f3a941b78e9aa99b06dc0d7818ea99716541e054c98b1a14cc28d54c78aaa0d9aa62c05b038d530e20d841f083a2872a60c1fb053d52e6136825f1f29510618e925d0fd94636a609441231a0e04a5c5441a982510474b83791d395306a61918d298252e2a61d4411d2553068c6839322ad52e6a5c916ca31b0e1c8c654bfa97e098413890b6a97f3f7c1318f92a97b52f413182611fa152f67c78271215552eea5d90c504e23e5aa5dc26304c23faa8c6c38d06ea4632a5cc39306f6456aa20d4411d720dcc7515441870a0dbc753406ba88201aa218c431190d52de0de81bb296b4cc412a54b383aa04ea445c1e70666157492948899112222c28d54b1839e07640ea8990a93f120ca4f54af92ce12144c054ad96b202b450f54ab847609caa54c5c10a35529e369840487df02bc20c85b907dd529636586d30d49528e37b8662a9430ab41558a9ea93f1bb4071549d8fca1e4c920549b825e2a32a4cc4d309ae135457a84b315ed525e22d818ea92b11aca0854938bda114aa46c5ef0c2d522625e8af6a897000419d53bb8c22198a703d4370f521d2a6e3c03328a936de0198db19b621fda69ac03300a2510a68bc71d0f55343614582509a0314ec90c4c678a3e319a66ec25305d930b609d87350641168e2598c2c8ad3168c2b44cc38d261822366c6cd195e36dc66183e919e6340466e948b1bc9340626b84d90a8e15146804cdd89aa13642928cdd1a1a160c1dc4d0f80460402686c32f0eae1cfc94c85e70bb60b1469a94831c0d342e028881a99bb00e4292946299871b34a448cc3291232bc29284d509b2522c1dd83b91a1e00742c18509065e49b4686854519ba1d1439f85db07ca345c22d8d0a9b6f51c43664db18a4a1c626c8c0d9020134066d092c31a0135de2ed858b0e7d337601c945498bb09d40fc46cd8d9a337236ccaeb096e2fca366d48d1aee0f4c6578dc70d9a317431f8db68d9b1b3436c866298bb32bc6db84571b62524c6c893bb072a31729ddc4d309ae13545f68bf317ca4eec25b80fb15d5364626984d709aa)))) (q (q (ReplayFast.packedGroup 6 0x2ee2586c2f516195a566138c31097a2c12a0fc031283d584e0e99612889318bc22455d38dd6574aa9fc2af2a7d555e3179556a61b16fc98654df806a537aab1c6832ac5194e3178652aa6b18dca9a52a586124a9272bc0391cad1cde26887368cb314cc32c5355884a4d5294bd637252d5986b309294a98f0fdca63569387c20f1c7864f558aaa146a7a6cf551e9a0f641f083c71e555a46b48969307b20f8478456939e1e0f9c86f5691a20e439c1ed8f16ad1f0f1c86e413983ae04e2b46c3e507ae3c3aa57d167295e22628b3d1671122122c4b051678922120c4444f4d9e9a0f241ed91669e9b3ccc1e18f4cab0f561c90e568ba2d65a261f28f50ad0f0d4c9c347358e6a0c72b42c6d30dae11fcb41c1b709593d161e58f4482eb02442538174ad031bac6925655acaa2f2ab3ad6752cad379e6f38804acff0f841e38f48acfb15541fb85c4ab7f570cadf567bacea4b7ab3cce1506e6387ab3bc38d06ea4662b3ad2732ca159ce9639452ace3015c39e566f8a4a471ab36c5250a5614c48bf566b80a201aa20dc41b083a25f2b34c02703d64aec0ba5667acce3a3474083851d0d599eb338393071a447ab33d123070e4512529c2ad14a549461fd9250accb3f1409690e2acc7014c0288eecac6700f471755a7ac66569ab30c6f124715926b24965f884210745d4528f8de64a3c9704b65855e2d92560cf17079243f2514ca291581572e0ea82b72cad569eae595a68c9f1bbc327832494530adc514565da52a159c91c565b8ace174aa50c1dd03aa2242587d4a1161e0adc52b565983aa073c51756578de60c92b2acbbd091629aab29c47d1521594637985d0ac9f0dd479f564d8de2495ab25c49109262ea2b24cbab08362f22b23c1dd2c8b1bd42709243259d590e3ff85ccac831bcc2e6563f825e3e72b1ec6f30b9a58ee93992deac732b9c2488a2eac6f0ccc19883a4ac6b0ccc19883a2ac67572c0ea81cf146958c6072846295832b041558a3897470bc45d14b0fa9422dfa566cb0f05ea0c045664b0f961e0bcc5d154f983c653e2b17c5392919539e17594e705cd58b63b594aaac571bb424192b7293d58a64d689f4ac4f06dc0df809523e1519e2ca83f307714e5ea3394d88dbb1b7c36e859704364e5c04581c68eef0c4c30e82a904761fac3bb87852c4b5364b11c1a105a94a2e94583d307d20f948b35491a9221e42327d2170c9d04f6249813c8fd30c0c4fa477d84761fa43be935a985b015c0fc413d80d204f25c6c2ff171927762458c2c935b26b44d782fb13b9519ea338770ac4306bc91e561f85ee0be456f561d85fe0be45c7561b8e621fdab0cd559152126b617a8301135930362098c0ca803180c37281d905665004b0bd21701c558561368fdeac2707540e589aeac23441431f9108ac1f440c8db8641236558362c685b0ac170aa45b7560996660be458d56079f3a098483c560583ba13825c6c2f91719580e2d7851aaa730ad4531552baa5627cc15a8998aa570ac415989a6aa2b0a9458b53a9a75254544f953a985664ea28c5c119231550fea9584ea93b7015ca9c49d393b650fc15b82af13a5276e4f989a70556276a6dec1db0dda10a46de560185fe0bf44de55ff890a2d2aafec49109162d1aa23c129288d57ee06d845cabf320aca41845eabef006401280a4abeb0d5c03154238026508aaf9cf3d07023d7aaf8c1af053d56e675b95b9220557be22b85fa846f02c411b4a29945a0ab4514546180725182af6d0ef221e0dcc87155eb85d60952af4c2f7171d579e17b8b84abcb084c04a55bda22a3c541f390e4a72f023cade45a38b464e5aaf1c491092624eaaf0c9451302123c44c55df8dde0c82aeecad909762f0a9cbd3971865168e9cb85a2abb7097c85b55d9a11e098c8a4428382120a0aa8bd5172bb6576454e55db8922122c60d55d989062a3aaebc55506d557568fd9430ab3b17bc1294adbab3a2e3417b8adaaba71bb43778bc8aba3098c7cc55cf805e00c476f554394b20ab45364cfdaa8633f28c5c05d2b2140c6029805120613a968c595cf07260de475255cf9d860dec8c8518b9d6e462c1c091b2ab9b2eac5fb82b714f52bfe26084b315fd572e0ee81d103ae28b2ae4d15d1d89571e9338460aadb133cab655c5a2fa098c84e55c3ab860e241ca8e80ab87448c1c58e8cab830c0c5e955bfa29a44841c68e8aab7b165c10d54cfa99e3adc8b58375231556ee75b916b071a46caadcc12d1fb156de9c38a90ab6b14d42a655a389fe568aad9c021003a004c0fd91f300c556c65e88adb05f62e32ad7ca2d060629c2948c6d30d96183c3534a9195224a42125d44904955566aaf9558959f0bc417e82ff159d56b62a39030ab4f29ac0e58ad8985b042c616493dab4e24f4ad684831269569ead38982ab5b123449e55ab85662dd294bd2970aaa0e92ad4c48115f5569e4b48481128d24f64b1848712792ed65da842108222ecaad2c5330a99568e28085c4ab430bf417f8b0eab3f0bf41788accab3b0bf41788acaab370bf417f8abcab231b7c36986dd0d965642accc0850106071aacbc013002a02daacac0e105b6093aac9c23b26f556462ad81fe98435644610848117ed5646246848317c5563e13190beab1b117c23385ed0c2d562e19b833108b95626aae845cab0f0494aae82a0ab0b0e3470e558383d2) (ReplayFast.packedGroup 6 0x33fc2659731298629e45b8858117e249bc330965f17ea340c1558d54ae67132c08d8a7924764864a6b8ae713fa027c6538c79025e30e2b98c4cb08355cbe205972d06be0cccb1e8cff099611ec368862f2e5e10141d8851b00320d1449d972b08165cb41af8cff08f618ac2c0572f83720ff4258572d88f211dc0df86d7080d5c9e37d9314982b133c2668c15084a2832b92c1af09cd58f626684cf08165c94b93963d26be3062b1ec40b2e4a133c266972717762534b7386c3033e30549b28af506021a4cb1e5727ae4e102cb92972d06a61344266972f26be302ab97c4d12e4e102cb92972d06a613349b284c515dd5cb626884cd26ca5cb427593270d921b2c23e81bf080e2bbc2628c0aae5b06bc23e86c909c935562d58d54ae572534b955729ae5a5ca45f5572d883e107450b572b9bda0e0c6c25727899a5c9c20e9729884a27eab93c4cd17d6107c50b57258996133450a8425184d5c8e20084030dae06fc23f572192fa1094432536b8802100c369936aae3f12a425586d326dd4c260b99308ae3b12c40dc84028d071a0c343851aae37283c2128c1a86df36741b78d84ae27014cb80970b9a560d2ab82cbe12de7107c5075459984e2fa42158a14a7d71b5c1fd847e8837106c49d52958a9e18bc28d494d87ba5c2cb82971307be2532601c0b5005525361988cff2dce102c94a863f28b21f2c3de97012de61184650971b008e48ec9f5971918060d5c1a98355129a146c34192490952035c048802a9807300c92684a909561b440db847aade75b9c94a863f0ac233fc20584572de609c463c56f38662011490c83a72e3a4fac227844d088e300c1ab92d32de600aa601c4d1099e132c6018bff2e1b1bec27253eb89a21334a13970d09ca1b2c37d93eb18115c7626884cd129a0d4c2238950929b134426784cb129a2584b588966a52b0cc42b08cff2dce133c265840b194e31a40229219074e4a541e28db5284e0224a29844f088e0d5c015896126ca029294acddd2e024a543e2571ba4161ef4a0b97011b295c662c7859109515c5eb7c9700ae2b164428d57139be25b9cb8584cf099618fc24a97050f961ef4b808de308ae09c4678570587ae5c12b88c67f2e1f1be4354408189a21334040858b075d5c3626884cd099e132c609835318095c2e1c9838f18d133feb8385370a7633fc1ee8dfb071e37c2699c045014933feb7397072e160f7429d85030a3a37c431f94590f9e1fcc1388cf104c609ac2b68d331aaa151c52d828b19fd5c2eb8385370a760f746fd570984de356aa2cc4cf09965162b83c3d707ba5c166c483df04523222b81c3d707ba3622b80c5db099a133c21f56ff892e014c3e5920b06955bf638596eeadf7133c265812f092e5bbcb7cc7bd0f955bde69596eeadeb1f3c3d356f381060224202541789a2133ca0b56f18f9e125ab77c4cd099e033422056ed845232e2b75d20b28355ba6029834aadcf0f7c65c822907ba3812b72c75700fe08440ad86feadc7191c1ca8570adc3007c0fd824ea6b31eac94ac74d1b8d11c694a935908e15b7e37d92a8ad3302c4b4c56dd863618b4370544f8126513ab6cc0612db14fae9f584e6adb7078c27351d1a3a207fab6cc55d06cd5b5e319847cadab4cc412845f59f920f2c7ea45f18bea17c437056d38a760d12b68c5eb0bd21b82b0bc1d90dde585c19256cf8d020bb2925d24b2d9b1a242ce82eaa40302c490056cb8c52189c28d56c9864a069c3c687332735580e2d69602ad8f16e420c85d0ad7b0764b5e56c58c36122c32856c3857e4bcab60c62b0cc55afe1a9882f037e101ab5ed2dd01895aee11e8286aa7b042c245953cad730d4c1d3539b83a64e6a2b9c5732d715ace37896b2ad7315e492956b78dee1a92b5ac6bf0ba55ace0ed842d09c101d615b924080e742041319112800301d40008072ad631bec21784e4ad5f156437056a5a9ba16029fed3fd2d495ab6942818e966b16e42dd8b34ad570764b3d549388ce524c22f56a98b76596ab53c1d906455a965d782f1172d1d7e2dd82350ebe596ab51c5bb0ba21d7c11a565b8dd6596ab4cc5bf266a5a6411a476589a20c5c2df876504695a7696e80c2acbb076432756238aa21602abbc5670ca152de2879576a77703ec0c853978b724be2983c41927ed28662cc83b893ab11f4a23419b833606649cb49c98f1a1e243b9877b2c460a1a092c67f024a27b24dac6110d59218e37584272cb9049633f8125136a0c2c9dd8a19142e1bcc34089e30cf61b4c363866f0da20bc4159831f0f124c1c05180a110c652dca3f819103c2077c50a89a1084253da431c9c9142e16ec189886313aa08ec68e877690c7272450b85bb10c2218cb4e91f32d414c1e33f8a170de64eec50c82b30d02278c178831f0f1a1dac3c48125136a0c2c4e485bb062619ec33786d10d5a47ac0ca85fd01d251fca5589d52d425a72092c67f2776286450b86f30d02278c33786d105e64b840ab87890ef60b5411c82b30476275498389a113ba283409292252d430804150530785764c1ab4fc09704595a7669f92250e82186c50653bb8cfe218443193bb0af615d492953bb8d8e1b449dd569b8c22528a995c6ef03ba4904246932aad331e1c3b1569783c61bec27552f98de64be418f5195a3860e048ca4f558a7616c25c3c3331ea92b4e5698b8705f6)) (q (ReplayFast.packedGroup 6 0x207ca5595050c961a6428f819b0efe4d6c16a81a502b61ddc2e38543007a07b43a587470e5e1c1407884930ad5066e30186770dca08ec154876f103e1a6430e88110c96147c3b394ab2a0a00f407489c903361fc43b982852a7e53642a38103035204343bb85c713aa2f245368aef83c605224eac4c3091a03c4b0d856a83370aa411d819a8edf1dbc3bd96248cc358b43bf45cd8d321aec2e644c9ad66490cb2b447f82d207840c844758c5611da1fdc6130c1a146a1d0ce0d04c6388a1b7c55106c505b61d0816d08165c1c1b784e7035a115423a436f89a20dbc266840b07422ec40b685fd0d7a067c35b96db26ca13945408aef0df61be46048c0707f6302a23ac4ad0d8e13921d0c36f02da134426784cb17fe0e8423a847f06b60d644ea84d1099a132c602895512a61a0c2678bff0cc22a0c2648449036e4922330c44712aa254c256817127464a12264c4cb09a2254c4aa851b099e2ffc2668c05088e48745bc85610d0617f435b8bb30992303c9e488110ede54fc330817304762e62330c95512a61982264c447099218ac32f93a1186a06dc90d859509614bc62239683274127561d0836f09a213342658c0512aa254c2678bff08ea11fc1ac868306b6111c4ea833f095a30560b893e693ab11fc20583a88cc31a0c256447589a2132c1b784750cc22f6223ac4cb06de13441d0895512a6133c5ff84cd180a275419f847497670aac5d949d588160e8a4b0c11b1053077c0a443ff90521a621d0c16d0a7a54221b7c36f07fe102c22683a108ff132ca61847e88372c1421589b687ff0e8497843fd8d3e358a1fdc2b706020feca4095de87430e841b786f90d8e05b4205937309ce0ec40d68d63095a1154b8143a1874230521fdc16d0bfa1b040cf86b70b9627521d0c36f099a102c226972886df4dac98a84cd09960ff41ff936b02da102c1b785ed2e590dbe20584cd262a132c1fe897112de4dac1b792d3080e06fc1fd816d2e5a5b5c22a894d2e050dbe0b684cd0996102c29e853506de0e845f443fba62a132c26683fd12de25c49b5816d08160fec20d9723080217b4969441b89960ff498a84cd26d60ffe1a9945887fb4dac20583fd088e5c7a1fed36b262a106c0dc83ff27020ff220dc3b126d64c540b684cb081625849b886d30bd6101c1a9841b066a05b428d894d0a7a5c0a9b8c40b26d64dc41a98407088e5a129b8c4c902da4dac9f5840b12c20ec419a963d0a3614f49b8563d8032141c1a29370a7d717b425681b703764facb685371a6d605b42648447095a06dc0dd93eb2da24dc4a84c5392e054dc69b5840b080e0d4c4b083b1066a4c54265841b0a354dae98a92f1899e132cb8d4d638a7216c26aac6830a360ec42574d4786a65cb267fc4cd099e2eec15b8a8a980717ac2f694d4980305cc34582e8905320a43c98322940b18ac41749d5864a129690b864a88ff27f42128bf087fb07140df84c908161b8423f833306be0ff41a984cb08360fec341447f88fe129420049618b860d7c203436f86de0e141bc8d72929b0cd429c971487f705b429c853d12c236fc1e18d8882db102c0b684e507f605b4b1e840b0d9225324b0c3c707b235d24a6d7252741113636586c92d7d0fee26884cf07f630042128a0487f70fec0b6963d19fe102c9af958b09ca4d942739373035a06c41d89249080e133c226841f084a2f8c4b292f0889b133c50984c513650fee0b6840b0d9613920b6c3fb02da11721fdc16d07f6102c1d183371aaa0fecb1e8cff099e132c205835306aa2584341844d25a6146c1d8937082db35541fd963d19fe133c265840b066205b44a6835306ae2584227844d067e00ac96983b3016610124a6c331099e132c2238961089e113419f92d326d6101c1d98c0282db35541fd836d2c7a253467f96e709a2133c2059509073605b46348ddd2e2636620b6d6e702da1efcb8083dd07be378c650822b04de358a0b6c4cf0996102c6aa83fb19fe2534b1e96e72a120e6cb96836d0f461f3424a84970c76190c0b685c30a9e101c60d81bf084a27520b6c4cf099625841cd83310d065c7419f84cf099625841cd833106da13441d883b30a3605b4025834b040a351a0b6c4cf09962584198802b02da4922a84c33106da133c2658ded074e31b46f096fb06a60d5c1aa8ced12c21a0c023971f095a0ecc9f34d5587f658f467f84d1099e132c5ff895312aa3554a848447067e11d41ac8683095154266aa84d1099625544a984cf17fe0fecb1e8cff088e0cfc23a835b06b21a0c256809127cf05b40154d55ac7a132c26884cf2a122ffa23ac4472aae4ed423c86d10c6606dc8fa851b076e12c21fdc4d109960fec5ec84750cc319841bb839118ad19866cc837b18d111d626584d107f62f6423a894d0aa237b41c88c6c88eb132c26883fb17b233fc1b38013068a11d21fdd63d07f6111c26784cb17c2133c26596f287f7133c26583fb2e0911d623a8d81070e31a223ac3910706314a1fdd63d08165cb423a86d70da60fec9f3847a88eb102cb96835f066658f467f84750d0600641a2845c88eb58f4205972f037e10141d9811f2e5a0d84199894d19fe5b9c23a8de11bda5c04385879b0cc231b41c897328cc32534b7384cb2e56361449d852d067600b4015447588165cb4b9784750992070437081bf080a046c1af8333243a) (q (ReplayFast.packedGroup 6 0x219eac585170a0a216e9ee8616857f0afc129452d879a0f9c7a4427784ee14b2193c757250109de42d827506620ccc19391e10406081428b802910ce0dd4871902504ee094c84e485b86620ccc19391e1040614b443595c910b6219a435c52d06620ccc19391e1040a219c11383752242099c871485b8a560cc40198375204a22a48fd94628a5b0cc41999159066a461419383cd079e57241148f3c894307fc10343278a5a0cc419983372d063a6c2509369126a0cdc1989173066a458c1999159064e215c4a1885b11a221ac8bc866d1b8e14942a282b32c2e1d146bb93a690d70cc4102820310d6438a250c337066245cc19a91630a2e00a44778253213a08ec250890890d70ac415282b3110a23bc93f8946909f1b4436386668a5b215c1998331074a213c435852d05464b2408c857f054a0acc480486b86660cc41d2857f23aa14b61998331074a080c102852d0de658d4205836d066a39e480690e321f243bc81880350a9614c41e783cd050a342c0ec93248a5b0ccc19883a50ac20db4435885711fa225c2bf820513160adcb2e90e30a5a336247ec33306620e94427886b0ac2215c0ec857f25c2262c47e86ef055a37aca76486786620cd474d8ead079a0f3c76282291c39213e42b833306620e94b1a884f12fe102c37a96050fca1e4c920857f0566262a427c84f0de6215a427c33306620e94b1a8561109e219c492840b10ae15fc4c188dd0b76174c40287930566595a492c1d910ad213eb1a840b0de2213cb028856909f1bc4b1a833306620e942b0840b0fbe1c8c3ff85d30b9e16cc2dd840b06620ccc19a84350812213c05381db01860f541f391629153152c616485790ae24cc49288a91251249642b893328ae12cc49248a9a8ae249437c84bb25b222a2466c1db0185230e04b80c290af215c454937f0972249242bc92d119a4e9442b48b5916a25ec4614959a6d6425a4a7c491090a2564b82894e927315fcb1b4909866a0cdc484930912715c56b8a89830de2262ab8ac6eb0dda25fab89c5170a0a0cc419b861708b925ee4bd8986ae171bac071570780520cc400d83370202117a4bdc4b712f5515e19a833728ad22d645a84bd098625c245ac8b9096a22d2b82c62b2abd218e2468862ae070ccc19b96f3823611e2b78c6112b155b9e0db81af03214dfe0b4937eadaf521c41580e124295b0e0ef93b0ad7f44241339148ad6b09bc84b568b87e2514ab44c48d05664fe2965c30525955a161fc9596abcb05bcaf2458d8b1a163c3705509aa125a2c1ef8f2ead0714c466c567f86b2561e31b9586ab6309ac1339150974318b49f04b0d8dee19aa565d5b1161a2b2c1808ba0961b0bcc5864b958a022e52b2fc0e52439586e1e690f6a5d71bec9754a5994b20a9cb0d563d823e5172b16c6d70d9619aa1dac0b3076953bea7791c0ac4b1b2423d4a5d94e20be452e561b854a29b2ad1c3031721296652c82b116d555de0c59564878314241e0554b8c5a0a82aa4c1e309d554261eb9688a9a317b44a643b5876a1012a42c82b2449520608d945d8c5611eaa2cc1db2a9551462129402a85318dcaa453d185f208ec9c693d126f5508609a8c50a7d70144a105373a8ba506a68bc55d040248940ff4c6387e253423e2c3f12db11cc6b7887a68ad302341fa83ba8133345c628403788d61514195863f0bb600dc005834f0f4e482c3d187f90fde13f42b4860880db4cf41f88345002600546318366806f176c2a2852708d618fc22187bf0f7a1c144039450802304bc066832f006e014c1bf846b0f8a13dc1a787ab0e621c7400880f1013201b23e2c12f019a00dc029846b08864dcc3e253e787e20d9a9e4c39f08714e06029837f08d65c2c22053738e621c74078809f00d94dc61f59436a6d7098c13782711f15425e9b5826104da425a9b5cfbd04be3e6a970c1e302320aec0a7527f8c5a5b0a906c61b090e55da6f7c1cd013e4c926b2c5bb084a483493a4d2d85e64b82673d27f0c2d32966738d65194a089c6f74ca599ce35941f482251949339e696826d19cd2b16567961f158934b618c831b2712097c69653618a6616c299cc23b20f14cde26b933898ef1b9c63b532d8a0616c20cec4192cf5031e67e8aa2818303040ce80c695071bac3c6878f10261ffcb5a8650881f103c54e84111505103e2079484a60f06cc0e08148a4ab02bc98352438d720b520cdc2f9033548e692a93369e6705a49278d878452064a6acc62d0cd5347e24784e09a0f16ec37896b3085a48e261acc351ed23cd41ec8f5699a307549b04c8787be0f747994c41ab46583261acc3507b60f9c8de4c35a3060f848b84c0f8b220efa605c5750af6146a604c1e90459301e603967f233a0f547a84c07a36a3d841e491a6980b145428385b0976713fc1b44b798a1214042c041f7a85207da4eacb7913aa097c6ac49d593aa087411282271a0e321c6c38bb199ee1d5c3a2946093ab2de44ea8c8704be356411383e91b0d275610f822513a92e660e081b3063605241614b7986320c6c6688d1e93ab31046ac456b8a8e15aa40fc33907ae49123bbc1d503b2268a3b7c07b0dfd1d9e1b6923a8eb311aca0d44f58a76340a277c4f509de13b43ac820e89eb07b4142874509ea1d5c107466d8a4a371c996942e850b19b40f6419b855208ec30e86770dca180c3b787671022) (ReplayFast.packedGroup 6 0x228445788c1114e16ac0cec1d90339228604f81cd114216e4057925518ee24c2450c4c512b52136177884d10c212ec425484d909a027c0e688a109762542450c5b9015e4954061892326761c7a426c8af1166229c2dc80af075a0764a4892de90771be433f928b0952115435247f18822109442e424388524caa0fac7f1048607d44508901048607d4450830b11be23240ee84b311ae19fc96d87d911a623844268483099107d646482fd039e237c37987f106421e243bd824310e2231c0ab883b05aa19bc0fa84c111b121c60f581e9060e4aea41dc24303d6079c11d88c50982236437c81f50da2588415041f59076090c0fa86f9044e1a9241dc24303ea130425d88d92e22235a121c8e504861314450424384861fc646481e705620acc152887111c249fc462424384861e2c40588e5041e231c46f87f1097e23623f8c67711920bd437993dd11c2180c3cac5ab0d31090e47288c9041e231c17a947711bd07d60fa88e5119214640f5850703ce185c3ca88d90df64f7445081cf04861e243bd84bd11ae21e4463923d26b608ec0d7954b11891e5625f88e484ef0af4477424391920bfc0f581e70fe24ecc15182a510e24ae4462420f83d607a418288d083eb232446f86f311c623e40fa88a1039e083c18386a1118e48f446c827710e21e5412188ce8f2b232421396890f29090e2fe81e70486238437fc2c10afe081a121c8c903d6079c15983210f1a1dac409949f11a650a49f288c501d252aa107c1f511be213445081eb03d24aec46381571192073c47c86f32d4e1e4439c95f7013e3be4130818083eb237c47188c9109a23e437996a70f221c940f592a5118e0c2c41d84251212302404b93f7018202a40558033122616a42d2946303d6079c0f4875723f61bfc1078fef20a2090c0fa491383ce07a480f84ef20c52426185869f1e66235c2598901a8da236247cc8c903d607a417792bb05e2231a471c8df119207ac0f481ad2d9e231c47188d905e2232426088a103be21c4426842d29ee1e5630888e084ef17f446481eb03ce0ac407787950f1a1ccc3b582772956234ca1488c491c707ac0f481ad2d9e231c0e488c911be078c0f08871114221340ab82f31a5a1e4439c80ef013e060246ec1eb04c63e2245fd243050d21e60b9887891731bbcb5e48b583c2063a2b9c01b0c221b442b994a284ef121413b48b181124c0a456cbf515ce12f45f4489f8a8e14942b6489b8dae1b2c331488f8c52157a1bbd4cf06ee223c1c183711d45225e10e82ec9127152cb384377911e3a4c1bb8e96911f0dfc1c8838b22ad221e78f817b1f6921fe0e881cf039a27ba43cc1eb03d21a2c1764873839e073442a486ba9620c72433c6f328f1215e212841113391df63be8e810702448a3bec37506e63a3219ac6f506691dd61b684388ee316ec91c96508ce716ec33947698df610e23a1c7b926221fb2381c6d30d5119ce0f782348ce318b414f45178ce619c427e450d8da21aa2282c70300e10cde0ea9656866b5274b02433383ae4b52198c30b062b08a40ca4277821652ca014c1db16d9006e13b80290662006c19b850d2e06117c080850d2e0a5c4c28697032e0a0ccc19b93690a2e00a412992a5149e141419983370a1a11e40d7955f0d9248f4b8186d7066a06fc20488870da212a408186192e0a4da418a889b120225dc48c81d702be08ec14388e30ee90c562828333066e143423c81af2abe1b2491e97030dae0cd40df8409110e134436884a9020618649b484910dda21e4447887f062a19e411d94d90ee621cc3a1450586660cdc2868479035e557c364923d02061b44b81970526d200a4198801b1126260c47c82af08ba117c2fe80e90eaa14144c38101254a244c11d94d90ee21da4a5582ef0d5608a48f54505866e0cc4286970508ba145c28285138d1e185a286c50d112e215cb6f897f112e143442b96df2de2261c46e8513117221ac267851700520cd419b892d0dce219c98484a91226095433792bf11f218943be48678a1a215cb6f96f10a2622d242bc86b113e186c44b85130a1a0cc419b845d10ce17f445c893d2c6e1584b8a8857039e0bf415984a52bbd227e44b850d10ce260a44bc86b0a26145c2828331066e120c44b88bf08ba185ca2b84b712ed225e43584810a26225c49c88ac912f562c308886b0902130c4a54889aa9a1dfa435c5130a1a0cc419b88b108ba219c4b1886b0c22130c4b6486b8a2622c4286886712c60cdc198845d0a2e141430b9457096e257a433c3370662117428b850510d5144e289850c833b16e40ce451386620cdc07d845e8a1b143428989632e0e51b44334513ae0e144c4aa946d2e25144e9bf8331066e11749ee8611112d1436198833709b611742868485129e5c1c308937f113e12d4484450d866e0cc422e85170a0a144c2868889092225a4b83861126fe25b425a895e92ab224c2458982929f120c242889a910f25544a7888692f7102421a497183be4aac0c6494b9272252a4a3c49b08d603442f38943adf2110a49ac2c10299237618b88dc92671bcc2e9492d8b762372439c5bf10e524a61e7913e924b10946f748e390fa238a484c88f090a25c203ec07d0b16084247ec1bd0dc123be316829a91a3059c1724897930e12e44b8488584de09b47f3452da76e14b48b183d51e5d21ae27496df0c2d))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc42f88532ada21b247ac1990dd2044415183250c0e1e4410288f5121620e43c4877b0332044410282ff12c6214c43c820f12a7218449ec4bd1095242e192878903ea0c5c480879502da260c3a0490183ea02b41928791062e225408481ab10fa132c267816d12ae25f44b296bd12d201a449f48f583ea0c5c36185bb10d2225405681090355181e3c4877b0332044410281f503d607a40a982e50c0e16ec48a8869108a225417a883d12c623ea41ec1eb03ce50a413b89651312122ca00460783d607a40a982e5034a068c3c5880b0f12496c0cc86e9022208140fa8317046a08cc3a0854911ea20f4312861b05fe23a41668e5b273a48d430348e991d209dc48b46078dd200cc0f682ff0a56181c34c483d8f12496c0d181f5046607ac0f4815305ca217c4868965107a1e5247ac78903d607a40a982e50ef6079ca1489011072214c47a8850920307ac0f394290f1207d418b86e9034a1d040f4815305ca1dec41b88fb122a211447ac2f512c520de3c4925b034607d411981eb03d2054c1728795085610642168837107a241c4b4890a907b0bd41668e5b212602f42e58ef90452425241bc1eb03ce50a40f4815305ca24ec4a9891111ee0d4c17a82cd0c3a422c72d866d21251e563c787ff0f221c940fa81e92ca224249914199822207d418b81eb03d22154495827f0b761b9c0cc8795034a054c172890502ae057c4538923120208b492c85a1124e10b40c9934b24ae077c30c899d11ad1e56088819912561b9c0fa85bb10aa02b413f831703d6079c3ca88eb285209dc15d8921125e2204267861b021620da3cac111033224ac0fa8855015a08143ca88a7060620f44828879130d20f613f883f03ea0c5c0f5819b0476258c4978d1d0f060b040d5810911011e56373827f107e07d40f581e9041e2404482822d05f208ec2d089631cb63be43c080bd0ffe500a0ccc85510e6074c4538881041e0aec160890511d6066c497411183ea0c5c0f581e711ea24f408888551256248405685bb0dce47644aa84cf11de23ac3128113033209fc41b887303b6229c41d892684ff19bc33a86772b05066637381f50b7607ac0f4819902a60b94482867702ae4e1445382a712024b8c4404111927a0bfc37488f503d6079c8ec89550bfa23bc5b6879502220a944af831f1a821e443c4897704fe073c0ec81d5036e06e442588532d862122088c6e903ea0c5c428883d11f623cc05681d92d4e16ec3c887890f1606ac92d880b022249d43f6896b12da083c474496b8ef616ec33b82d527fe083434c85a70bc11e560f381eb12aa23bc5b691d90bfa24f417f86e903d206640a9832305ca1e243c5880b04fe23a447d86770f2909fe0f581e905ca476437481f5062e079c152895f20f2401c82a9607046209fc22c87410cde19d4256890e927b23d40fa831703d6079c0f48931131a21bc4b58955015a076426788ef12060a9408996570f1a1e443b981ab2b26054c172891a91eb07ac0f381e92852262c5b6893d02a60b9447a890312360bc44af48f583d607a40f3942913162db449e815305ca06640fa86e905fe0c8c3c4925b12aa302442888e911f649d4166815f20f223d41588447290221d2604c1eb23b21ba40fa8317004e079c0f48019054a41e480390552c0e08c413f84590e825204604810096db07ac5b682ff1a3a096469f4b6d899a132c0f58903130a25e48ec82a5107621e4a728d3e927b262c0f581e7285207d418b81e9127a263443789030b761bcc0ec82a52cae1e443c4898312ee1d04178866f05ce246a49ec98b03d6079ca1481f5062e0bfc49e81cf25da1e444aa862b097a25dc42888f5015a4e8408181aa92ef07d418b81eb03ce07a41529079200e415413e822f035524f64c582ff03d647644c581eb03ce50a40fa8317127a212c4518977015a07641528791035641e413e9006927b17f437481e9041e20ec5b6878b1016302434c85a1045a025c1ee893c981319bc33a867729ae243a5b6d2cf2d4e21924c5c1eb1262215449591d912aa18ac4c588a71076249c0ed8901133b12d449191eb2741262e0f581e7285223ac013801902ee0c0c4c5811b11020404153960693174e844c3c4bd1245260e3c4925b0f220c5c05681d90fda25fe14081aa92ef1ba4b5392ed109525b648188a311d212f443c88f492031b9c0fa809726a90b5e16a890105ad24f625f893c92d310bcb5c496383ea07ac0f381e9047641447fb909305aa396c10681f11b8e00ccb72874492bf0a9499c49558a3207ac283956e84ef07ac0f3827692a305b46b0494f890a25aa4a5d4a1124e075c440493d83ea24446d988649273077c9dd492d8f221e1c99a491983d6079c0f482e705ca1b44aa049138b4208b2484c5a12d3d240610685e091f357dc11648e5804a14541de84b3098212fc4b988bb26322632471c6110cd123869a185d28dff079c37f48df859e09f413f883691b3076443348d7924e2204242892091a7215442982f31095233eb20927328ed23262298460918f07ac0f494e2918b159c947485b83b2595a41dc5190a0e216a35ad2e90d8e4b621f6c1e9045a0bbc28a8025077a23144348957125622ec05781d9013e030c980871f0d6a1ba43db898d07da20ec1d68972918b07a411682ef0a2a00941de884d1076228442e886f109621542dc930a9143) (ReplayFast.packedGroup 6 0x2154035946d124e074430380fb10725ad44908611090624ba41cc11100d64b6c25989228c0f249c44088d7092224bc315969a83a3076c0e8427989d204420e8c1f50b7602b40f4842d2d6659343ef85a10e46230c116406b83a2212c13c811100d607d445d85bb114e076447892de84f307ac0f481112576074445282f1114d07460e881eb03d2044495d885310d22154696878903ea1bcc46985bb04f2055c41c806b106e181c43dc027003213a4080483781de13a442446078ef607d418b81eb03ce07a47c08ccf1f163dbc7dc8e2d059e149402882d70e8109e60e8806b022207ac013801904f213a4424810101de3e2c12c82052c0d09e60e881eb03d2044495d88d283a307d430381d1039a02b4088806b03d607a495d831703ce09e4a14887b106e24544b28157099e237c388878911e5237e0f581e72852259408588b789d2225241bc1eb03ea0734056811103d24aec18b85bb0de64b7c3c4883724b649d43f688b70e22055c48788430b42237a45bc1f50b7607ac0f3942904ea0c5c0818299054218643a088b703d60b3c10290931cb650c491a8dc6916f07ac0f481112576243408588f490f707ac0f3827928520c6c0fa860703a20734056811100d61be426981e925760c5c0108025093e13340ac9669116e16ec37992df0f1a1e443c488130356040c14c82a10546186431687410cf2245c486810b241a21ec48381e329f2555245bc1f5015a07ac0f388b711e75a9c18e86ef054623bc4c448b783d6079ca148965099a07d418b87910356040c08582990576225213cc60703a201ac0f581e902224aec45b827911e6245447d89890cf21bbc156861d2d4e08ec4e448f3839a23ca47ac4e910f523ce0fa85bb25be0444478c6f9262a1e5213cc8b70c0e074403588f10de609e2478c1cd02221be40f581e92576245447d898912e6055c37782ad0c3a19fcb5386a90f1a17f4409864b0ac248f40f18900916f181c0e8811100d622dc2d084bb11e225cc33f87d891e307d42dd88dfa5f6102c9af48b782221ab4308811090871be4927483783ea16ec0b687948c0f07440e681f5015a044403586f903d607a495d89091256181c11486ad0d564d042fe866f0cfe248c266883711d6210c308892e9087248c26681f50b760c5c3759503107b13a4440483783d6079ca14883704ee0a6c9ed8921102e24bc151888109165c2a303c1cd03ea07a411685a1124a027c21286b70dd6181c497881184ee23aa13cc1f503d22494afb891283a307ac0f4811125760bdc17e8904821f097c7b6406b821e229c03581eb03d2044495d82f71209068e95c8880821f01ac0f581e902224aec08782f11149043e17e806b9022043c03584c1114501ae08781eb03d2044495d806b09822292035c1eb03ce01ac11d8ff683334b3c92e823480d706640fa810f03a208bc41e88f103464b3c3c881eb03ea07c40e884cb062e06ac084827920f2210c2d082052126396c29288f500d5210e0f488f8907b07d4117823109960c5c166883d11bd07460ee81d1114d20f637a86f11255043e40888f7033207d40f581e902224aec488820b116e20f40ab884303ea0c5c493886510fe25f469680ad27ee1e440b6842b0e721c940d58181017e0424087810d0062141241ec09f10c9204640888651022249c45b81eb03d2044495d8911033207d40f3809f2bee3ba4118897d101634b241bc11103ea0c5c0f581e70356040c41b48119022068e0f581e902224aec48486f5034623cc2119301013e0fa441e4909920a055c45348f588461bd4980809f107923ce4798157109523ce0f581e902224aec429481183ea204405684c1109520f60ee883d03e9204640885a103ea23c40ee84c1107b20f445d48f18982229a408c277099607ac0f39429022207d418b93410d5a0a8414d93db0bfa040c151894b0e221e2440892cf1242527c497483d8b761084b3d4837a6820a82303c1f5015a0c5c0f581e71dd23be413e934c833306643038927116e07d4432897d24ea4974696460783ea07a43038855114e24ac05681cd0de249d4216876324b61c943fd80c31212500a303c1f503d20774260884b117602b42dd9275085a1d8c92d87250ff6030c4849650833307ac0f48111257607d44528911120a074442980ad122a16ec93a842d0ec61e5439292cf02fe030a088c19902222634437893103ea16ec37982a303b2202c19241998222066430381cf03b207544258849041e0aec160885310a2066c436460783321ba408882a303d607a419286070cde1aec33b82e7122a214c405c4250f29181e0cc86e902220a8c1928789040a07d418b85190a0e181c15d82c105fe185c40588f1106e20f443648f183ea079c0f485bb1312180c8328231204120de3c486e903ea0c5c41b8989107b18743018d6f0e8120de3c486e903ea0c5c3ca816d0e82260c30e8625106e259a405c78b10161e2437481f5121623ec47f85bb0f2a180c34c85cb22a9181e0cc86e902220a8c1928789040a07d430388f5121620f42dd81f5015a0a8c1928791062e1e5448c816d0856106415e81ab10ea23b4478810302162814479483d912a20f447d491983ea02b43c48791062e07ac0f3879502da10ac20c842d0e8206ac30c8103054223fc47688f111ee186c4b488f2921707d40f581e710d221442dd94291232)) (q (ReplayFast.packedGroup 6 0x4b64afb8836907716acb3a48378df6015428380250a2a006496c83450c220c3443c83bf25151fc641b8611106e102c1f6805503d6009428a81e90fe21bec41d830d09d621e40d681b1077e529c176483788161464283861726be1fc6b908423084221a23ddc6fb080a1ad60d884ea8b7f214421588ec87db1ad42df83ed0826255a35ac8690b7f1fc41f6c05505de07d42df85bb07da1ad40568727106e5aac1f493f68e4f076c05686f10f761edc39387fb01860fa4a0148378d6a16fc48f92af07da07d4378883710060f44a01483783ea247c0ed80ad0e4a030c1e992ae8d6b215442e83ed03ea16fc2dd805505de4b3c0ee967b0f221e1c1e8933487db07d42df85bb00aa0bbc41b83ed0d6a2286493887d13091ad61f688370b7e015417788a107da16fc41b86b503ea02b42dd805505de256c49886f32d564fdcb5383d512591ad628a85bf004a0ef441b88af09721ad449148af83ea16ec02a82ef10fb16acb5543ed87da015443e830b115d21f60fa8837015a16fc1f685bb00aa0bbc47288a70de65aac9fb96a70f221e1c1ea92ae906f0fb42df8055109620dc426c30b10dd20de42a86e703ea16ec41b878f0ffe16acb28483780aa0bbc0f581e7063e4ecc15182a510924ae442843ed83ea16fc2dd884d07da21744328853106e21bc373887c9b9f122c30d82b52a0921f60ab81f50162134402a82ef03d6079c439885506461e443c4887d24b64ffc08182350c320a041508850906f055c0fa805505de21cc42a86f3064620dc3c887390f0e55c21f6c1f5015a16fc02a82ef07da027c9fb4c478ada311c03843ed80aa0894113817707da249a419c1f5015a16ec2748611110220cc497483d81de20f2426c5bf10f205dc426805492f321e4438897891cb0c2c02a45bf8b7e23944be45bf9b9e16fc4c688bb00aa0c3443c84bd12e516fe4ab8dcf1176015418389151256055c2748869117607340fa85bf00aa0bbc44a82b110d650ac3c887250f0e21f43dc930d0216042403485709b9f1454012805506160ef44c686b5097225ca6e5c5bb10cd37264b18148889f113c07b845e9b67017ca624da98dce180c1598699263651da46cc2b311b1364e1e8913a9af3509c1df85990d5501d63f2879300e91986330938c9aef02d40154d6f834e04fa49cc16912713586223956b2741355629b804507360d12317c477270e18bc1294d418a1e154c2a88d3f80c600aa696c2bb29e908de2df82369a5348f40d793a09067074c03488332cb5347e18581948ae353f4454456f8ae213b42b74d1d806248aa68bc5552d5d114622885ef01cd006e00d96029817006c60543fb80360fea670c01b1aa91a0e00d868299b3006c94a4c1580363052667c01b269d326e00d96ca98ef006c9874c61803647b2616c01b2c4d302600d935096db006cad949dd80364b4a4cec01b299103ce00d80f29317006c9d1498780364de2357c01b0d5d25de00d926e82a3006c0a8496d8036494a4b5c01b23e5258e00d91f092bf006c8fa402b803600aa28dc01b0a3522fe3c687890ee61dec45f49558036486c2cd83fa929f146428385150a1e52ba4a5c94f1309229602a887106162292499c055061a0b144b641a383d6079c0d188ea92330c140804911a42a0c3247ec1bb11f9243637393549217076419249078b7624ca480c1d71a3d23e6205881e91ef018468b48f58dd64832479c67f0d4913260ee84c8821b0434b5d42c98dde0b22125c519049523c637a96048eef07743bb48df811234ca1dac5c1076901b61cc806c91af05b467048d382da35e2461c16d18c120e60b68dce906b05b4694481182da326a405c16d1ba51e560b68da88c0f05b46e445a982da376216bc16d1b250b3e0b68dca8597149472b426585520992164c2b713b9092e318824a84fb1ba4916427985e2587a0e8c0b52be9049615593bc82230ad4a83406b897e24c202ac2c900d604440fa805510d221542dd82cb10ca10840ee96452cf612cc2d08861024a1f64a6b886d0906217a02ac05503a20b2c0ec82c900d604440fa897d08461bd4b2293050966025c4b9867f02d2535c97187d92a2d07460ec82c903ea16ec40592de80ab24ac02a81db03a609e202ac06b0222146428385150a1e0154165892709660744491867f02d21f64a6b92e322ce24ba02ac42503ea02b408880970452030c38f877b102216a413e8055099613344938843124509f63ca82c900d604440f5923f1246491c8f783e308aa422202ac1f50b76496c3f692750ef620fc056879505920c5c16682cf0e22015413e82d711d61d0430386f1124d20460fa85bb084a02b4061871f24b61fb493a879505920c5c0f58d6d212a20d416686eb0e2224bc13e8810906b109441a479583d207ac08892bb0f2a025c0fa8853015a0b2448a842527ee24123cac1eb03d2044495d8853059207d411685a1122a16ec21296ab120909e64408279124d181e0fa80ad00d6044418b81eb03ce4d4c20593412afe4d32164c2c9059701aca36811085930b2417882c903d607a408892bb03ea214c48a891103b216ec21687952cae0acc15288e885930444495885500d6181c164946d124d0b262b081f50b7602b40f581e902224aec482831709961bc421681db0ba6200c3fd925b24ea1fb416582c9241e06ac102861905025602303c1eb0222) (q (ReplayFast.packedGroup 6 0x51dc9d3942b0f1a07cc0f8877302b6245c106c879041e25d40ac88bc82b701fc0d081f503d608ec0ad820d050e421c77b86210a5e00e439e420b834600340fa8021015a0154177831703d6079ca14822504ee09ec4c4884712ce24bc2dd84cf03b21bcca3b93a728561e343c8878904160834399876b04fa06ac0a982cd02ae056c16888bd0e8218642a4861f27b60a8444c81af031e03a413981370a5e00cc9cc427d83ce07aca14827712ce040c08582990576226213dc27503ea09dc4748989041e21c445e93a5131d068e00681eb03ce0a8c0d188ef25722264158892e8347068c15382b111d5068e0d182a3001a0084035805505de07d4113827d0a0e1bfc28c85bb09f20c2c2b288eb123a24c411d86e704fe19a42b093ed0ff6496c3bd87ed05aa09ec0d293fe8acb07d42dd82a30042015417781e703b20a9437992df0b7e1e3c3ff88e08a3324ac15288fa8a0f2204152887489f30154162830d001a09f4151806b25664f8213ec8ff054a24ba0d1c1a3054a0a8c00681f5004202b40358317125e24ac48285bb10f2083c4388923114e24c426681cd02b21b9c13f9375124218ac9ef84b7124d0906315866683470034474820f10e224ca006c00d05460acc15482b5034500360fa8021015a01ac1f6805504fa081411382250a0e17842dd86eb001a181412091c309f253ac28c42418dd607d42dd81eb03ce07a42b285670ac6090431e90751ec647148609049047f014411f460583d61b1227ccf67017a174a006c1f50b7602b402a82ef107e50ac302800d1ece02f446c400d89f213cc00685670c99181645c8ecd0b963b2a28cc6eb03ea16ec05681eb0c0a146432585650ac60904362c3a107d23b32120c2410cc30144326424183ea0c5c0f581e703d23fcc802904d046a34142c48dc70ec21d14a9886c4847f00bc03d8589048250c411e823f0e7909063a987510e1a090427e464d9b8e00cc3a2874b0e8e47ec38d8705286209d4623451983d6079c0f4863d20ee471c76590c50a32412a302c6eb03ea02b40f581e90856159c3af9077238e3b2c86285190c9517860fa80ad00aa0bbc422892b0dde5a9c3c688130bc21814325864d127e0e541c788b88c9b19344b2848b090622544be842f2db5193631d81eb03ce50a44b482c3023620c4419460583d6079c30e861b11f650a44b245e183d6079c0f490751d8e471486090490c9a1466295858900a21782283c05504fa0894113820503d6098c28383e91e0618fc7804507a18618fc85f427d84fa01540f58227044a0a0e131908507d23bda13ec06b04fa0fb402a81eb03ce421c8078227044a446478c94610e8a1d5c8fd8cf707aa08ec87f88a921ea0fc41f0910884fb07ac0f4904f04c6416a010c1eb03ce141c010886d05062144a14829b2572217c30c884909160ad413e884a85070a0c4308869004221b437581f50b760154177861d279e214c10788710fe10a0e010886d0a0e21e4141885284fb0154185885504fa21ba141c06b03d6079c14188490a320ad4428942910be122c039428380d607ac0f3812925722144154823b210e3fd4302966b1cb10086283806b04ee2144141887910a6146437f8859109e49f40a680210a1e5b7c256844708ae0da421c83768a3308ec035805503d62124153884b210e089c18590850d2621ba141c50710c21464266827710a201ac02a82ef03ea0c5c0f581e9109e231c429823b271a057c3bf87830ee64c5c42482a702120a0c72c904f210208bc09981aa8a33218413b88510a0e01ac28c884b109e1982425c84b00d6009c00c8849020203bc46e8fac8cc3015417781eb03ce07a4094927d029a0bb407488530476198472c8ff50a5e59aa28cc27710a20a9442a450790d2015417782a3040a2154a3b82270f1a1e243b9850710da09dc16088510a32214c43c8871060a21843f8c93d10dd146642481090f121dec3c6877300d60154177823b271a564c45f886110be055c4258515ad821b1ca6b450790aa1bcc15181f50b7601ac02a82ef0a0e0aec428861d0a2a217c28c886f060e214c9e7886111e61b246b0451980aa066c4298879060a254a28ac1f5062e133cac9874110a621e443888610cea21ba283c63b10aa01540f581e710920b0ca14885f0c36122c164827d109a212a035c0550a32141c03586170616141c28c806b0c2e1fc41f68515106e20cc42e884b0982219242ec85d117a13044c0485d8dd607d42dd805505de217445788a690bb07d4056805505de130404f93f7124d20de217935e906725f426088ba8a2b0154283851900d6185c35087f103ea20dc497891d1256215445385bb106621cc4318514906f015417781f5106e16ec379885d10b222beb5588a187d24c1242ec1f50b760154177885d10da2314425485d8de607d42dd805505de5a9c3c8878f0e4a1ffc3dc89072cb601a41ca88992c8e4aa428a483780aa0bbc0fa8869131224fc05696890dde0accb5e851500d222da28ac1f510ca26044be893b124e159c2dd88d880d701ac41b8055044e1fc42838019068a10e402a8225248901ae41b87f107da009428a86ff10ba18440358a0506a62284315955b276a06fc1df8408914315fc32b956880d70154177806b2c8e12fc4a5889c90bb20dc4be88650fe218440fa85bb00aa0bbc450483787da5ac437d8055044e) (ReplayFast.packedGroup 6 0xaa45dc2150b3d22e634184a8818f33f4aa180c6916f2edc1558b7a916719c414f854f0b0122be34b86952379229e295852f1fd922969f1825691475bd424a48a18c56558233ac3fb0ce90b7e16d82df045922761388fb4913309c48a848978ebe094a44ac489183d223634184ae910320ac2ea926690fb21f413482591f2521f67d2826120fd21ee1308269210121e67ec8261216521d626184b515c921ce0b7816b005521c67458375225921be04883be90db109c4784869891e10a419a44b1863604640e34171804605c490f84b080eb01d4a804865816610da430c2c110bf078c08c814e90bb120c2488a8a90b30fc4961485580ba01640e3407180a60e0403848538a4247e2038c12d006201c2428d3d7023a114a426c1cf0562546a425c3bd07761664256483f838e333c41f41b5836a36ca424c1b51a59211e0da8d16908b06d44aa4841836a5b5241fc1b529e916360da858c907b06d4b614833836a52d23f8c1b52d491e160da95988be306d42f84783836a5b423c0c1b523a11dfe0da96dc8ef706d4a6e4659836a19623afc1b526611cf60da93ae8e5306d49d840df836a037a37fc1b52665156e0da855a8d5f06d435746e1836a25da366c1b524351b160da92128cf306d49024677836a1b820e3c1b5038d19d664d86668cdf06d40c194f48cc306d46d983668c5f148c19d46258bde50ea311c491177d00de1be8521006d187e3a387051ab91816235834a8bc32e942428a628b7f176c63345a780664f3493285068acb51342b6454987125a0a28cc38b2d05141e019805100e113e61bf82d489b30df416a44d79346267c24189a689ab004c9bb44d3932a0a944cc446d84fe5bd424d43ed855e3142199c75508b90bd62a8836a85ab11ac13f8d2b28210b4e44b830c859b2fd413d8a7e85071b645f642818a4a198213fc46b246d09f6011845284f712142478be684ef014468e423f8fc206ac23684e0841f057c39441c382160cca0dec1d7056a58aa0dac1bd036a083c1e983c528fa070a0dec1bd036b135426c9471036a0ee20dec4d309b210d40de420f89a6136421a81bd1b560f7c1148c96838708a464e41a180a606820dec1bd07ba0f446d541bd9b820f146ea41b58a02142426a84d9291649841dd823f002a00741a2926d06da06d40de83dd07d2324465d8c9d1946149c1cf8caf006e32a20dec23f196a0f7c6ea839f0d9a03a423041b5847e06d40de845b031e070c6f98cf31bca32d46d0846b02f652620e1c1bd036a063c0e184d309ae0fa46488ca918f6328c23581491876083ca4d423f847e362c1f48c8a847f0f8c1f28cb4841f1304a4c420d8c224aca105d46914560bd451641f588224e5a0f8c2712ba1068e5ea8bdb091629ca0d0c46b025e033424b87cb24161ef46d6415b816602d44c541138c5e047c23c406b83d6079c15d92b880433c641318ef6801b0084089815b1176082c47d81a103460034035805503d6089c11281f103ea08ec141908683eb245443c887112e612f44c641f183d6009c00c8205058222540809465297601a46db856e82b7082c08988fb108a06840d1802100d6015417781f512560894182830b03b20c7448a898d27f61e343c4823b0cee25943b9877b13920b4c9c682d50d7e188c4b9942b03e2056a0f9c2711f11044e105805503d6089c112811303e61bc437986e7124e23ac498823b0616229c43d883d1f320fa476841f3822601540fa82270b76068410581a3004201ac0f581f311d608ec107830b126219dc2d584b9270a4214491820d1241083e1628055061a1bdc48488a711e60734491867903ea02b402a82ef062e0b543bf87830f021e143b987610fda083c0d486c1050d083e4bf87ea83e7015401081a305de51dc3c787ff03e5056e0ad820d840a14520f9c05505de07d4a2884251141044e02a81f5044e16ec0d081a3001a008403582ef02260c1c45286f711d22414379947703e623cc48741f38f1207d418b84cd02b2260c3a0866f0d49044e0fa85bb0342082c0d18021015a0154177831703d607a408989311206246c0ec86f328ee083c4bc87910f1223042668159130606ac3a081090cde227417682c124f9044e0fa81a3004201541778113120a51dc3c787ff034b1b9c2d594508227082c0108879041e07cc08981a51246056445341a58972069445941f391d606944514113841e21e40d081a3004201ac0898923097a229a089c1f50b760154177947702261b044c1411380aa0bbca3b878d0ee607d42dd942b03e61e243c893a70dce02b408981a9099a05b414388b310824c14b55928f2d7a169c11f411383b21b9c0fa85bb015a0c5c0d587410212044c33a895d111a22cc31582c109864f7c4b741a18416068c006802100aa0bbc0fa8317131223fc2dd81a1041a245c43c8975099a24bc43886f328ee263c3c4898329fd08360d0820b001a23fc4c481a3004208ec0fa85bb00aa0bbc49786f328ee50ac3c488bf03520a049ff898f061622f40d2c6f300aa0bbc0fa8425013e4c120d0c1f5001a26242dd820b11fe068c010806b07da015417781a1034a054c13b892f0de651dc3c687890ee609ec4b3820d122e08ec0ab8287117a1864185936d131e2514215887c84f707d418b81eb03d218943a095930cde0bb448b427783ea16ec47f884700aa0bbc112892f0586)))) (q (q (ReplayFast.packedGroup 6 0x120c53752d58db61b3c3314b698dae2da2966c4ff2599499612a95731065404e06e9012a4af445c13190829ab31bec6ac51e9a4ca0fea786d1e924ae0f2c7865255a4aa57b2969cfa904c2420a2b2c5250ac94b262c68956a57f16541dc4da181c203746d08250a55f0a84a4392ab9056117294ac595077d4a3ea6a830ca51b33f42f7887c92af18446b145958b2a255a939cb951ac549be79683d322c136c66d8889ea4db0364b1846dd880610040d881bf0db949962cd85971289497618d862d0b19351627f8d44a4271974909519d9ea20f4c8ce525989ae1094a8b5257a3d23c2292ad25521ca0dc4878525586fa0e2486d52539dce0fa4801524f89822bb2921c6f70d5148fe0d88408931b0c6c4c652398b5e3bda91ac6d10d8e198a916c58911253bde37b8ef6a4572774203521b8a224cb2849d09304da097c7cb5093a12609847dc5053a0a609847c352138cae16341fd421983d20862907c37f2841070e24281c28ee310443b8520d88565aa2393c42d0e4d396e2fb8e5aa40b106495751f9801a00aa2adc1ef0ab50b2e13882ca9107220cb0c51f5acfe4e1a8f9c1df2d5930260f58c08a3e3440c78983c921f147b6136826f1f590f0e1e183d92c350f0e87e83c3220d09360b5824ca3ab51ac93351d19ee209847fc5081a2f60f748b54cfd99fa4fd283ad07505fe42028d7c29d295225aa4b9c97303ce0a628b9c3df07ae3c6a8b3ca6301de2b428abd5c115b908de92d87b7046e4cd410483ab0b3d415682a83d707ba439a84bcb1b16660bec556508186062b6283acb0905fa2f3263bd4a918ed4196183882b08bd418e1588a7c927b24f415295aaa0b70dfc86d5055a20e0f8c86f4891ad1a0f7c7844883abc2578c448848d11052c3eb4190e292472c3c491505184260bb2827c2a505622942126c055049a0baa825c765038d404e07081c6989f329462789d4a00f438c91d8fa699bb008c0b78cdc95932b2417e82f717152b2656c82f115913fd61e991ae9fdf52e47db826121213e2e37286030c953e26535848917793e0651a848915ed093610a824d05d109e613c95a29e67257c23d4d05aa763414531421b8436385c1e68e2084370f9c1e78eb0811f023c10d40df88be037ca494981930219da795cc9b2d353bde64d8bbf0d3619da72dc2dd04a1396604883ba9caf0b744194e558da61aaa6f9c015181d37be745914d0726450a6f5c6ef063d31ee3688c7a9bcb3a341be8e829bb30fa478c455b8446156a6ead4cd01fe374a456c6e90d324c6c9d94875915a21d457684b717dd374e0db809512d53706175816b112e0b9a218c431198921be18d896b0056071c07082a08ecb305443740b181621d926d9c3c922750f161ef83c507ae3caa6d6c3a72b6d36ae00e836a997718cc2af411f823e32ea6d0c319038d362e30896b69af70d6c01548938656224a560d6931581352e29e83448c73153c31c4a3b841628ea696c063199d2dd65ba8a7d14a20ab45314b759a960aac15b8b749a4729acb258bca9a2f29fc51784bd14ed34162468a6e99fb09a41358fde92e718c414e496592e62592679c631054133660d981c1028d32ee2258478996b291cafe8b588ca31bac3284cafab1e47124bbc5350d3a1fc2342c2ed0d0a25da654c5350f06185a651c089081132761e591a6992f1b5c365866699231a143448c0a9917597c9124c7b8b3e3362623c68505d930ee1c5839121bd2da63688b68977f326c3314b7b8db60704b298ca496d3167c3184b178d165432545c62903fd29ce5d7860317592956a42921c8c833d7c3208f6294572c0cb4a4a0596062adc2628b5a939306d41b4499590964a2a4c7cd2304a526363188676930b2614b3c838d2c9d254e4a98faa93133b148bd838d238126167948f310702384a089c1970225039e073802a92ff25fc5e649838b1e1a1428d4981a66e18cc28d48c7918e2f2a25ac9f513da12d44f7497f94e212145e0497dabe63872491cb6912462f2a4bccba900d229aa0ebc1d7133125de344851a825b04b471e81311d8925d694994ee92e74a3470481311c3925be78b83d11e19259e7f48fc9071a38f24b2d28d1c1d2576789863f1e2918d673a9105070243b2318c6350c62146a26bd44709ad256e30e8a5492ab10844aa49578b3219da4aac423141104e609c890092a70984842494b8dd61bb45f849458cae197433b473d872a0df470a41278e7a06240c28126927f1d7c52d45e18bc22ea249ecb6305522eb2491c2af14d524864918135124124ce73790c90716434a495c92b12664554321914c92671904323915092632c5c1558a4a925f0e3472a4909aa5e53cc74f83731d511df63be8909223524b67af95851e5d24ae86c90d50c7e434a493c55f12d90cb6195832d225104b609a812d1fc9248e71681311d1524860968fb6923f39bcb1f90d2923b07bc111875f052a163428d491b856e2ed248bc6f70d4d24560dc81b10321199636886c70cc9049e09381c6921f151c8094909a25e0e347414905a1b209c47ce424d849a146a44ec89d2291240e64d86e091ff1a7c3c148fb851650b2478c0510a8e35ea476c55b03fd23ae06c802a91d314942958f6491cb521c128811d116523864b686a491bb333c0c848d988aa11e210cc247043200aa463c2a916d1231604881c69183305425648bd812a) (ReplayFast.packedGroup 6 0x46349e889d529864eea4efc2bb02d64aecb2489df05e245ca95dd2bb2865537607d8d1ea5772b242608ad1158f0bc4563416ba5764f640b5959c82eb4fdc9af8174a9b308149fb83a8a99f46ec8b8838d1d794f6eb41826f22e12866564842115b505d69fb82050402089c114850d08ba119c06d81750d5251a4493867f0cf6114c1af8a19078905d611493f729225424233845d044e1c0c28682010b5a16bc02a82210d9e4f6c1618197257605d44fb904a82eb03f407d80db02b61b140ba8404a7b74f6c54894cf26ce51bc1e254cf952256dc1af9586a98b2274a3f904aa7ef16b42d7822700aa5314307869f040a4fdc27482c306364bec9e889dd074a10ca9fbd3f720d953264ee8432a7ef4fdc21c54c5844e53243ba94c4a99313a437c932708ba143416186a9035e1a041009510a98b081422e85ad0b5e089c21c93f72aba4c2eb41930b28991c0e3658702a96b475441554afa61652ae5cf8f1aa6175a0c985540189662eec0e18a6897170bc419a9400841f27bc5968bbd171629ac5e18317015a042c1075401963a50045ce54a7abaa1e5a78dd6831e351436364850ca9470f9476854a1a96259d2a4ed67328dd32ee1af8cbaa937156c00d531393aa4c4c6524b938b764be24efc9df08462e4aa4cc143038d24a64948f26a097412caec438387220e0c1c78e9ca92308141d4548b83a65a02a42cf211c22146478d547dad062752a3cc435117b0d5c1fc83f1117951c60598094850b151c142546980aa16bca2bc96d0d5151368448263224d511e9c48a5b287717dc20b492780aa16bc4935433ad06447a171c1c705c64c224b5c96b0541249e35486d3124d305633f92c7242a12a44b58c1503a2514aa13c5310a5e14948c05421940610945fc52b785ce0b9436381ad247945ce95b917307ca447a90fd57b2a79447690f94d4973f0f4c1f2911c97370bc45cd42f985f20bfc1788b9ea7ff1b249ff54018b7659d29fbc3a927ee0e929ffc6d10dae26029fbc3550869045652d8253022a05229fac195253a51fa9f2c09f01814f46307869b108e006a8a8c6572591118e231819712b1412e13795da9e8b3d14137825f21813d168a882632121368636886d70db62602546cda104a5297e2c883f5209522767a2889c94af295c5468aa114be4f4454a53d7943e027c58345998b324932953cb31056a290293cd2791d3e0fa4709515f81f625c695389708e0f1c1cb3b915f07024602449c5e711254f36b058bd2a77b03ec4b853bb98be0e346e652b79e360f5c78f51218c86191c7b34b7f876218c2324c6ed256e1bb432446ff8dfe44849a74661836a071c33080b30055231e46382a505662dfa9dbc96300c54ec631892f2a0eb41d421487e8a54f028c0508963254d4d3e37f934e993f036441949858c5619aa484c90907d226121b2c36306ca142464f492d925a4ec470f83891c254ec61c583951e6136ae1da8daaa75f39fc1c590e8a74747ac696c19323ce34b29bfd05b135f39e44d790e2a09f007c05b9012854f413c53182a716c547962028401016a0da2487c545121d1a5e34b869522310aae5d78a7f05562dda1ffc6e907fd166e170859aa0c7479415990629947020c6514a2984de43a24d7c37521dd1fa6b0087e9135d0abe5148abf145a0abc56e51e5aa722eb2840c3d72101374e0df8dd2953f479454f8a6aa3cb0ad41588bcaa24b4dfc1f283e31e2d43768f28f1b07d2449254fc2b3153d299e53383e321b93e2607b8183036a00aa533d0e7079643f22f0c5e11f12123c2408a66a7332a4c5508483154d4e5e4219492a0e7366cab2506d8c1e185428d492fa0e624bc8364c778146028463b538d871a5a0a86ec3d121b94e163c280a4a6ff439c1f48f08a6f339fc1388e2aa6ef09ac12c8e6ca66341ec13190e8a243085428d505ba662416c738487190e244829bacf8115cd34fe04a8c2d1a7d4dae8da83e91ea143de88383e91e1d2b3687b83d1220d0f0e1e190e72d1e437a51dd2670531082e1058a3b14e20bcc53042fb959a0bea9b4c3d521ed1a3673a812f1f49166e2cd868ca6b75a0c8645109a21241fa995d5b126553a4e1ca8e9298c3011c63053558aa21022422c1e9108947260d891c8a6a30d6c0314ec38b9615ba1c3c631053d0e16add83871d860e1474d438787260e1c8bc51c1a38250cc762534fa652146a9a5c1ad26514cee318829a8b2f165c2cd86cca67330cc2458c1e92bb257478c533784de433a999d11904e2098c7d58a5b210944261319108a6630e2c1b88e72a65b0384175532ba1a609bc8895309a0260952691c253032e58f2600d3e3032e3002682cd051a452246448968d21bd10064ee8400971f595c19295d3185d0bee9848b8f05f62f4a5e6cbcd175e0c0c568528fa51e3f128acd1591bfa4092947c261213949be9f1928ea16b098485a4bcd85fe0bf45764b17962e087460042f997160be45e6457188d615c2922d14f248a4532801cf7d04c2400a85fcfe504c242fa847d08f04c23ed2922c5cb22853d161379614990f491447cc8f9190d30362128c0c878b0f147a2926ea64b16349b0531ba94a249a98cd5e500554c569058dfc9b6736cc79153118b7616e4558530f851a0b6c0e3530b84de097c85052398b5a48e2984cacd15b94bee34f869b13194bb637e858c9e8b0f947a252e994ce)) (q (ReplayFast.packedGroup 6 0x35dc01584050122477c1d986c5032603ec0e49259041e0f7c790420f8ee2083c1788b9d084a27923b8c771084612cc4f6477185e212cc21189e2864f089c19387030a1a081410085ad00fa14ec44e84610732157caae8958864f089c3818205040216b4347836d0442003403e85a10546011c42482bb028a050c07d80f51716297c1d391f5058a0c64340946b1b82477c4c583bf06ae1dc4a7c9135228a452482f83270f851dc69dd95dd05fa2bc455b8b050ee22bf29ddc4df15fe130425993112cea2b5a8fac24f2095297e381850d001a10d41cc93f703a2249c3678a5e971700346529505086a4eec9fb484980fa14ec22b804701d2089c3818205040216b41108229001a168415182c3063647d44248c1501b2364414691e7269220cc3718b8b2a2e32d426b9403100a1e4c48594012ca92e2e02380e906da00341519505086a0e640e8883f0392541c5c5912d20363a2c8a695098a8a014c3265507a802083e10784cd178554168db826f2285540eaae8460913322647db54ff91021182a7ec4050806170c1b447bb885e1eea9bace0904e2388a7c0cf8126ea2b8c2428a2ea9f3450c8a2863f229125ee4bd8438a0eb41d45e654f79aee277420254bfa97652fc1c994649417282c21284131821282e5118411141553d60cb8460a9e712ec2628bc6a9df3c841e9913890df4ca490481ad037205bc147806310dd52be8ef802aa8af20ac23052ed89722b5a957d2ed0b6145a637c94569617530c8b44887a55e221a579c399270d06764dd8add1616067457953f7801a0e649fb8434a32b2c2c98894a115b927868ca8ec693670b0c90e8a9092f70e644bd48498636143400682a1136606dc0d781bf295e064c42449b38e0653ba4cbc997091626cc4f582f313c1265e4cb899905e62642a77c50d0abe2b3aa76c6f92a9153ae16d830c946712e451954e5851e0b7433b4c31986210842118a24a9c735dc20354d99aee10d2a67c319049d52be006907301423e22a26cfc704c2427aa19d4a12ca94f4634f93d086e70dcc72f51d788ba475c2295427932626944c892fd13314f6e37c93270cfe06cc3bd53b795a212ec5d353a3955e12ec59b532f836648f2985cb6d10dd3e260c38f88a0c312ec6154cb5996a4c2c8308a4aa61732d4afe95fea593479c8f580628dbb095c36e52af82fa05fc76d529d8d361a7c3f851d7abf6119a847d3b700553e4e847826d04be3e4a8b4d1d722af109421089fc8ba31bac2e850618906124452249b1938627fc4f492fd136124a64949126811f07840c9929d011d4176292932f1b8d2146285926710a137ce90d8d450a722534b0684089b930284051802a98bb028405181df01e63722231d21b1a8a118a569d2e5140f4874a16495592aa281a567c01b12da17ea544cb9519e60b0a530ca89135229c40ce8aa48e530ea41fc83a48c9b1494326465190560f3ea41845c870b159c2e794eb0ca1036e0ba809f146101f606d8205079e0e0c113822900fa4f7496c81e123ce47ac0ca80f70e521b2441882c304024aba1c1c385070629841c483951d2d29861c1916d07163ae2518c493090e28c20bac493090e267a03ec175040a0f3c989822700aa351490d807d08c7484c9cf407d844e08840ba80db040a0f3cadf8279256e11740cb946b24ce4e1c1628229125a0db421987e907e20274a1381ed0e8a1d5c13783e500f90f3e1e780db02ea298437d93dd08c64544562c31904f12986231817524e528262dc85bb15a64c441808b4491a30d1c1f7407da0e23cd403e916888c705d490d83cf044e08a410084628eeb56848ab446388c609bcb41918088c7324c137826d2d0651549858ea11f9640ac3a28a5b0a8e01448fd8c5c879f081406d84630df60f3c32b947d2591118e102817524364e7c1e7c22704025a0c504901100a23a0206dc3cf040a118c113966701b605d402a838507064c4c6a29213295d118e06d8205079e0ea415e81750442089c1148463179a4ff446894470329118e06d83cf044e50cc1148f1b28fa0af40ba80551a8a486c90983db08c6296ca2643cf8eea0f3a52eca5d05e20bfc53043cf887251f406d83cf0cba45421e7c205074a036c15e8175044e08841149235079e486c21a846706ae015452d8df305ce09e21e7c3a5243610d41f8846314b60f3a13ccac5159e09e2727d0611c9e19b482e512ba28a3a1c336912a9f033e042478481146145ce3aa819708bd37ce07f80f7199e22f21e7d1e3289a0f3c494826321192826a1396832246404474085470c99036e0ba921b273e081450493a3044e08a406d819501f654246828df32986508417f91729be737cca5796669be74f6ca1940db82ea486c9cf8a092746089c11494cf0586486c9cf846708ba542406d8a91078a04049b38df2a99f0aec2338a5b2096530c5e69172a95f09bca6753f79aee1022606c35f270d28269d18438940f3034503841114114e8e9d19490986328842128c30a74710d40ba8205044e08a49d153bb83a2297a9d1d21b06da0e941f88353273e117444094ae9aef02cc6bb52bba74603fc0ca49df8b1a59f433b4175840a089c02a85ad0b5e3cac9fb935f29b205d434f822700aa16b430793f70b5e088411492bb13be0b0c18d92fb040a4f444ee8dad13ee5a0c8b549dfa9ba277a95dc22700aa05d434f93f7040a) (q (ReplayFast.packedGroup 6 0x67408f82210f7653d48ec47bba3b21eec0cb8d91008e11723ddc14d24fa1eea424c43512aa33f23ddca5b27124a7c90d459384d2099c1358fbc8683340c1e242fb801a0e94a3c83a884174b140ff419d8f76164c08a819d068208a417d8221001a081c0fd846709ea53fc90e8c8b067e20ac105802a8b271eec2be8d03068204540ce82030b261fa614d82990f871b24b104593aa6a53fa1a0c19d29ea0bea126c253049a094217dc11523b10bce1d283a9085e0daa105d1df28d648f427281b1085e51bcaf2419d822a1f0c3dd8d4509aa0bcc17d8221040e067427a882312d24d9ca37419d83de16840ce86e30d92082c27383a9035e011c6c8829c841741cc1b6820b256e36440238593295506768398d4506da1684006923d09ca06b4205842f18821fa44958849033a476404f8d91123a0d0478d47e9801a09e49a7833d0b27099c78642fb89aa04546a284a085e71f0c83981150f76486c2be93611a06163c2c982fb04060bcc364829f053606dc06a95ea85e754d413a923d09ca06b40d7839f05e612bc51d42fb9a0641cc08a921b14b6293c95b8279219a0f4c78342f386da0e74179826704d624a2179d6830fd1082e205842f04160bec0ce88492706027c7908f071c224c04262813514e1082e49582f31596082c50488770ba220143c995cb212d2216101953490df499c22e47e9a1c6436c804857121c11f0e97081e30f7604548e4940f029a19e490d825323b11eee2d781150df200348ec932722d21aa40d7850b0cfe1a04958947f2b8d1eb60fe829e8ee315dc0fe820689b3221444c43c986a649621c2c4c520c10c061ac8476822b047c08a8227045201f429d832727ba0c02193d23b03290c0608f8115044e08a4006807d032a07841138229008e03ec8f3819326ca4b64161820102ca0e64364930a85e758a44d689e705e626f2107c20f1bdd045603e84d90a760d1400b923b023e089c08a86fb060216c490d925d04a62562180c07d0a7600342d687c2822b01f426c853b068a005c91d811f044e1dc490d830103c6052408c811512b10c0603e853b044e047c26c923b068a005c3b8921b1a8a16c4b0684f5040a004c110822905860804180840b064e50a49c3825506ce4dbc9944327864e102c00691e507922262193c7e9083e2f32180c201058601f429d8227023e136491d8345002e1dc42d8858f09ea004c110822906721684151889d28524b9c9c38327068e1b8c18088990f5a0e14424886f13c61eec0348e1107a63a123ddcaa70f762a8a1c2c493284e0e1455284c5146d0e162b38385140a1afc46747ad93624e8c9db9305013e1dd6576839789722b92180cbcd0eea1fa418087e90ace0e142e786bf0ffa52843d695af09260e5a44ed21b1a8a16c4b068369113a25642198255081206e499447718df21aa499384e90ee21b440d789bbad420b0a437d613039a28e2424c9bb1446273c97e89f286030c0403484931c3a0f4c75647bbacea13142dd8aba86032a9451b830114d90e161c285670dd628142e794b11bcd0e1624983848ee3003437c86a922d24d7c33f92c108c210cc606926689b31dc415d84d88793282c79383c9227d1dc6114822109b2003403e884909ea0cfc6168205023e078c90d822704022bbc08a8457256e5b6c13c839914bd1366424921b00fa14ec2d8960d09ea047c1108227045221bc37d925d0f761dc413c8251040208144ac86fb0cc618ac6a284f508ae1354a77836b09b121be03e853b109216c408f8221044e0b0c100886f243a2bcca1484e7269620aa437c221058608a4006807d109213d4113811f04020cfc6e9820510de139436482a11b2253fa437c00d09ea0cfc6e9853b0b620e64437827914c21184415895894c313d422b8d9114bf53bc26cd1e307a644a489d9137211a136480a4a3384da3f62515c6bb25f1282e505863f1b6528165208a2d274a29c24f1d4f325da2b7a493ca61098a28ca446c9251481212608f86f9044e01f4354935f0da20e7c1cc8201124d12d629d923b1a3d047e08f8b0b096a047c21c822711391f0e1028f2a896b01f408f82bf8a7648ea107c38f07223a3208fc2270452047c0ca807d0a76083c2d8858f0442089c08f841724360cfc25a84f5001a03dca3f94f712aa412a08fc11f044e0afc2308959057a065a15fc07d044e0884107811f096a0cfc90d853b0b6208a43e180d9057e36423e1d20904f21f0c82544b5823e01f410784f50442089c114800d0a760a8c20583991eaa10d4b068d45243610240dc9329057a0b04128833f111a4fdc4ac921b04a2168407b95a704f228ac5028b030b7659d48f18ad9013e12d208fc20f0dfa0884113807d0a7658342d8921b023e1dc44ac832704a1047e107921b00fa14ec2d8960d0dfa13d411082270452003415180470ee2047c07b93f729ee2554a62411fa43651fc29d85b108ae5c642c78d452c1a13d42d08279023e1f0e1ef91e2823f047ca6247718b1e0c6490483271b81047e023800d086a0e644bd93f702b6093408f827929de545c65a8b030b7650ca193c31b051e1632107c00d00fa14ec2d68205041e1bdc5df420f840a16b4113807d0a760c9c2058955074e0d54107950312b1083e1138205064e102c1d3895506aa51a4367835706a61c0c2868229001a01f429d82a301d2011c22b8acf01b2) (ReplayFast.packedGroup 6 0xf4c8d34a838ace2a0a583c63f0c110bb60db830d05da07a410989628b4737941ca837f225d121e43a85a32786121c60f948918251dde5f88c1b090e30ba36cc6d9091a120c3bb46d9960e1b6425b95a8960f2fb42408c168eef2b8c25b8bde83af1ddc0eb4b038eee2c0c0e989ee96071ddc0eb8a6a92b7186c4ad4b019fd20f9c7704aff9efa0f9c7674af99d3e0f4474a4af39d3e3a541ea8e1295bf008c2258f3282274e1c0894927897e249a0ebc1db03ad09f613e83be912f533c44b4adb909612aa56bc18502012b56a588a2c959f1a141864a5394a62992564d27d23920252562c17b055d2a5e76382631ccd2a067b182631e01298626584cf09a22ffa519c22700b1288635181149437156c0ff40e7999e039a4cbc4b91785249e2598bc6911b0bfc5ad4385870a2c0c58484b915f902fe0ec92dd017d1c0e51a93b91471118e2318a15097228822e8c0f705f5118e25f84b314350d5686483e51e0d0c06519914283eb16b448140f986aa48aa02cc05900fa045422d853b040a08a4006819508c616b479580f9074e2e649e8419da60e0b0a07cc059022a01f422a800d040a116c114819508c616b483683010c1e14ec795869b0bfa080415182210b420db42058399033a0b0c070816b09d24a1425681f501f217440bd87028ba31744446947725f21e342dd881315762adca4f8ab2911b2bfc58245d195b212cc56b41f5a9722b2426084df09662274b158af4833b016403e83990816045422a800d040a116c114819508c616b483683010c1e14ec795833f0bfa080415182210b420db415d92fb033a30542d98435293a4c9c0e481ad27b21744a7780f9111a12ec0778a81152e07d4534488da32a2b7c57c848b146d03e607c8fb88ba32b3c56d85d10dd652843fe8813124e038c2458997111a2b7a231c463158a353c6668d1a924f2b5417b8b888e07098477c40f99f6238b4a848f6e80b3003402c80f924e616b48368a290aee081a02cca610a7608a411085a1001a15fca06962d14be4a24103923908b613d422a8d451ac6486c0a6833f032a22e45798703285a07fc1268059241237cc13c891f124d1c0e0ca814d251258b4316877f1ab251243818aef04f2247c9df4af394c215fca06800d2c5a48e427a853b14be11546a288b90452116c0ca814d2436358c103928904421684580942d03fe093402c92091be609e45798926960306546ac93bf15e70ac44f14aef848e52ba565cf1307ca438a530cacb14c2003493985ad15de2bc62bb906c95df00345308acb24e628a41034adfa62259d4516848b15a92b3e8ca959f2bd12b2e2bf962d281a003491c8a61045214e46818f0d04ce2e7ca424a6181f2297e2bf8668947708a41a04a298c1e1a6c34f949a9263099c51448b7926222da337c1bb0cdd28669d6824a870b13041c24a0b883a455a4d8c6c713610c0631983009413170c65d49858df62612475c1eb11d523962f788e4847f132c11f4a05837e37524f3c6d718f525de35089768273123c09c491d83d62472337c1ad0cdd277e0448d78937b0bfc6d449b18da6395a456c2ff115925d61518974935b09ac86449838aee146a4b8c24b1b2247624b4c24b14b64762498c2b716c924ae4988b3092530054687490581fe03dc015487784a64cb4128486f9f3a05ec783483d856a2992381cdd305391abe09881351c690386129825101c24a7a198c1ef040d0c56a3f8a5b023220f207cc11501f10bee0f782230d5d047e205936481f303e490d831523b251fc6a2800d023e088420b89830a761b1c0b3932926c208a496c91d901b203fc17d4315862a047a125c59323da241207cc11501f105963648da081f3047c00691d902ca25c41108229269203e20b2c165023e102c9a991d912524cac110934910564eb490e925883272a7c211952a82cb047ca36811f10de08849a482290b424764198863126564e2407c839f15e60c6c3818207196a545c26b8c9f03de1b8c43b40f981f2077ca3f9389049605940c949298662047a437c11f04424d2495591d88c6318c413596be9093130451c47bb960e12ec61446ff873a1022171d60f05c65842318d3372d7d0b8e321864723750676318851b13ba15dc0fe83550abd047e0ce811f0f76476417188492d0e0884a5a846085c7067408f91d90dfe07943dd831b1b22011c43785030afa16bc10383a9074a1bf41498295086a277c1fc82e290df1eec0ce811f23b21dc437f8d91008e0c6c494921b255e51fc110863728d621ba494c5ad2b11203e0ed95528dff1eec0ce811f239a49f4110822923b2036407e892b0f7647340ce811f04424764494880f0ee208a493e800d0dfe4a7c00d9249113a2b249eb8f06901f1eec8e6819d023e476406c8229044249f407e880f125715f429d82fa901f1eec8e680fd1252067408f91d901b21dc411482210232053c0e4927d2392003437f85ad253e006c9d8955d2dc2203c2eb924904060254495946f04de2b2450c8e7f2d7e58ac8869117117a12cc9b990f492531eec8e6819d023e476406c8229044249f4494857d0a7603f417d49298f7647340ce811f23b21dc4110927d001a168437f85ad253e006c9d88203249251a43718929113a099c4954929959224ac5ac8a1f160e249461746ffa4361bf4b0686ff28fd227626084b31601226604f93228f77)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42f2225c1bd061651b432880a301421bfc391805526825564799844b00560d6c21c472381ca06f407090548dff06f418593410dfd1c8610f859e8dff03940de80e100b251b45868a9114ce41542e884348ca303940de80e1224917461d283f1075103960728a4f096b0c2c0de89b481cb06f4070830b00aa1ab430a934128920e1c0fe896d0d5612d405180a10ba246bc01580e508bd138695382b30562292a25ac30b037a4d0407080551a3e47ac07f829d15de19421c3cc7723d60a7a0dec30b00aa0164070807d040e51b45198b0b087228a431840e181c228cc25a40e186160384b7388310616038492383870a7a1154b73934108f6184490c85fd00b251b40de839909c21bfc10f934906022a7c9d5872118362f24b0b8a1c8e43491421289e48dff491c1c38611061651b422a80e12dce4d0423d91ef012e545c26b842512c513861c3830b248e14f490c861108aa0384b73934108f647bc0de839928da21741808421084612cc50b41bda48e0e1c29e921900b20e9c923838708aa47bc18580e12dce4d0423d86110bfa51b420586ff13be1b8c04b89630e42075c27087df0fca1c8c3c981bd119a02b44f5924109660acc5a949eb93d627cc953962a93e712cc5e249eb89662eea0ded52b066a27ac4f981bd13311c865818a9f0e422a6450f89a3141e04fc4f74a999606030c0568b2d148e52b409f8b468e431c8439188130f1e2e3c5e580e31779258e26b8cb5015a23f4391878f10ba2c0c54f8b8f2ca92176259885d26fa2a6237fc30b01c2245472a946d12f516be10f9348870f347c070c45b248d0166185805901c21ab20b1c6ff0809038602c830b01c208b468f845923de513c02c80e11a3e116c94540e1840a0c2c02c9341040631dc1c3853500aa058c2bb896d0d561b8c04b857f0ac251b4070845b0b5e293c85e84d72a2e109465a85bb015a174c401872511fb030c4668b028b5f028405184591e65038618580592682080c63b80e1070e058c2bf836d149e16ba441d55915be35ea2d7c5af08aa4d6c4a983e304be41ea2d7c95308be47f41ee887c81c3080c02c830b268217bc10f820518ee03821c3c30b00aa0dde05080a312c620c20b1c6110a6a16042a885530a9e2de402c830b28da058c68f91eb29ba116cb298055040a0e1c52790bc82c751b4585843929b6028405185350b0215442a9854f00b20c2c10285af18ee058c07d837716ea41520b1d6e702c606422d7c5510a9e077c441909680b30c2c02a85af0b5a333c34f869b00b2182c67795a50fe2153c47e81b31b0d182e3058c0a999f333c05180ff1a3d333e696830b0b5e15d46674d2d84520c2c02c8e6b00fa33bc2a8855328da10e42d685af00aa47ac1c38d2d03be293c44844b59a0212d26a0c6ef0c95058e0dc81631a8127964f782f113c93efe340952c8beb17d41f183d11f7d45a65b682c2a28716e48a15163a042098c7fb516186364b541615137832e4f8c9ca45bf865e16fa226d1370899455e247886c9beb10ac8ab44a38866139a1d6c3ad24090b463ef81a7254505860858489273504fe0ea848b0c360adc6fa40cf856e1bac30d848b0b7602b40e983170216133cae593a70f1a1e443c487330f8e06ac3a0813f27a601fc25180cf05a2019403381608d6b1b9c2d596c6889b10bc1a9844d0d6a101a41dc5b9082220ea8abc1d300d2124c37782b72d925af28a1c0af03a6104415b95cb227f59d43c887250f0e53c40615137885e0d4c36586d7287d44d61ce945ea21b52a414d85ef0a3508462c48210a1c358ec4834cbd812e33140c58cbca17b44441f190e2a14b45bc1e891609cab1b2c72a4bffa8262ffa830d0612a9e45ea84bd263236942368fb80c098c305340f18c60a0c30f941f18f60920714cc4818ceea0bf15441ce93e69a53111c694923d0da25512420c677051e2102825d2cd19dd4116019944293db27b425c89f49bcf379cad69190a02b0d7c23e4ea787163a9a7ecc48915f53ef61e98fb29d4f0dc47534f5b9eb60df41ca8eaa9f3b58e45754f5ba3320dfc7654f2b831641ca793c0471cd523b633b829111d90e5e26283968d2b16ac34a91c49e374f147db817b1e413be635f950e9cd714dc1a24e5787a2458a5d9cbb3068915562aa925091e3172c478489d85162a323ddcaeb15c6122c517475f913a1eea2cdc75f0b3619da6f3c5450a9641126f2c6a525664c6a6eac54703f1374e70683e91cd52dfe5bf8b689b670614a4c46b98d72192a6d4c6810d4f1be43534c9d908e0da2563cc9d05fa2b1a579c26324a5086e10d8af2922f1a0448b4da19eb60fa48df4d7984f21df20f8c1f1218e09847f64d638a6249a2687c1e700c200aa667c05512da490a666c5ef01c132ee1b09386993b579c568416b82d64a0c30b4c7b84be09bc7364c418706504c1bb4b81854a0acc5c043c187c632721b1c3c106c530b630e82f7279d305660a8e50841b0834b4d4c15872a41ba606cc0d1e620f8c7b24c0d87d20f948bf4b89837606e4809959c92234f8c4884b6597122d92250c50b0a0616042504bffa5ca081a583c521160d2efe1458062973b39ac1318ecc97132e245ce837f17312d964f08b6504c6399c1c090a4973f00bca224b9daa8e3b2a5ccd19904c6429a5c5cae9098a2fe25c4c37d072a397c1318eaa96cb098c85e4b0987d2) (ReplayFast.packedGroup 6 0xa8c07246338c6640520b7c16f20a12c0e0d68b8883af2c0c26d81d693631b544d8480f83ba203a544d48d151138fe02a92ba9be727748f24b8fa4822e3a472c53511c937060218f889b6f30146f94db386323702193d219064d2e8615e8ba0951712f45d349838df619ac6ac8a8a8afb15f44c14d878dd61b9c5fd484d839607340e7899886f30de4878837b1cf50de61bc83931ce515668ed851b03fa094a1b3c47b08f215641b3473583aa0bf439a884c83bf1b140ef8db28af3184c2bc86688fbf04bc3ef4d2d94f2266c2168a7a929705ec7c046f592962fcc37a8bac99eb09c48c048a78d8e0b4a2c9d2892c5a167a0fcc1f91f9633d41f18fec83f307e410281f91c7e164c1cd8fd100a63f9c1b68fad026a34b445390449a5b34b40fc859307363f447d68fe71c7e00cc90787170e8e51845608fec9a1700cc0f68d0b0e8a106498a4d7b840a053269dd24919c1164e67a8fed03f2536c1f48ee483f307e471f42e5a6ca25520fccfeb05ca3fb42c981f91f5934de1c088f087db014c1c092210fc50b967f58d3b1dca07e47d68fe71a6e04d42e582e507da3f7a69dcfeb03f2089412541f9840207e269bcfe71fd63eb40a686690c8e04d45514d2d84523b92478c053006641140f6881b0cda187c0e987450dd63494b754769826a41120fccf7f11e207e43b48ee5271a3f2c1cc806d1a023f5c1e88fec8ed33dfc0fc88f10ed23fb41f683e71f950fb603683d51fad07e62a38051006651543a291fb03f21d2c38d920b1fa20b941c0866d0c3e0d3ca9b83ed29151da67bf88f10a4a1da47f348f19fbe0e4c7bf80511a5a23c47724d2d9fbe3dfc2a382291fda349e6db85dc9a3f09640004cf5822a3eb42c9c2270b251da63b485191f951da601981ed0e961c6c3b493eb022a3eb23b4c53b19ea0db41ca837f068a3fac7e8801300321544a0994c719de18ac37087692649333e66784c5097e2b9a667d24f17e911d61af8474989f06e40d8818e989715349aa85808533048414c4a9b897e2a6a304d4730c111c8622d95ee8d4f4d0472a86e08bf7333c112872118961b5411486a70bf60c64a3e8279189d333e39086cf25b132f636781b309d51c8662585fb13aa025c3908439129f0db4b41472193aa11941eb8dd704c6349a2fdc1b30d9e333c275894f0e4217ec62586d50376115c65e84ad0daa1b3c51986a50709333e39085fb0dbe071436781b3247a32f4458897a997b070418d88310585253e36781b3247a34043908c4b194a070436a86cf03761b6c22b847b0d4a12b454880fb090d1c862fd8c4b0d9e1b6c10286628bf7312ca05822303de081c29b81c10366053c8fe86cf09d6329462586d50dbe07140dd86db08ae11ec2568a91129e15dc1cd840724c2338c2fd851b0daa1b7c11487209897116c66793131a3e116c4ea8ca5199e0e2c1b8845903661b3c91e81c10db611ec696940f152232f46258267189d34b60e086db08b211ec18d865f0586315441894232825347e1b68ccf88b651f234bc69721b21a4c86b474f8e9e50c262ec51b03fa4ec25e5c53925392f160068c5c85cb38fc3f28fd08323077c94281908297077c07d82c105ca052a5ddc4b917750b9608b81df001a3174965416782ce511c1724ad781ae2b5a5bad62d1ded2c3601c8db09583089c1254a99a90e092a48cc0d912324e2250ec50909fe4bec96648c583ce404c4629319261127ce56089f2918b079c8098293118a00aa50bc873253d27ce88393691e1d27ae364828f112d1996605866493cb025c104822c92c7117491d846092b34ffc23b47df8a5634d2038c8f725c9015e2a38280800300048028057216e01c48628e6d072601443ef8f0511e302f491447df80ae23c485b47c9844e4762038c0710fbe42aa038c001200a39b4028803300e2015c85b837b0f924284860895900de1c54905827f08ae42ea4acce6d00ae42dc05e8f0511e308a41ee90c68fbf1f7c3e490a08fbf01c429b839b24751f2602b83d7216d01c67cd820504d2421a02bc7c9218e015c1f190a080af015c855806d215e1f241e890c680af256478291fd218a1f7c3a2920b00ae23c47cd4057800240143ef874523f622a402b89591e0a47f4862874b0e3639b433683810fca187c03886eb0c3a3474a20953e92b31f241f490c691e300048028457218242ec1be827e8f931f7c3a288f11cda08a478287c908660fac4ac90ab00da0f4c8574959800240149058dfd06fe43023e4cd3b1a6e0e641cf90ab218a1f2430f48f191e208a478248f187ca42823efc7df218a23c47829461218e3234850839f057e089c4ac48f18fbe43148fe8c8d21411f7e6e38e6c800339b43ef8203218a34ec69b88f10f9242ac10088f725ca421c5198001218d1f266e38745241600cc02995370cda1f94a1b941b017602e4375861b0916042c237880307d25b1a237c7c9035601e423748f184023c1411291d88fbf080c8628201210e39b46e387470e0a1f7a30fc5251b8e0e0430f48598a4a187ca8c47e58a4a0e04391c0532089000647b8001017a1c8c85b4001840643146e3874b0e3654dc85588f725ca0db4860813500011f7e10190c50a4a5b8c8604723a5ca21641cc90af079a428237fc0bd11e119463288ecb1d420e2476346518ca20e2c1c691c28ca346041ca917c889706f4072844b01c2)) (q (ReplayFast.packedGroup 6 0x536c6aa836d1f6207b440d84eb8e8a482c2098dfc88cb3b5418783e91f7510c61988faf061e3eec71684311f6a13ac76a946107aa1d142328fb3241601b41f68fb089d710c47da8e2d00660c3c7dd83311f5e51543a284652416486428083d11f6601b492693711f6111963a387050e961c6c3a2920b1c5a00cc1878fbb0a560cc47d783991f6e0c647d84431861e0f747dd4331861e0f8c7dd431b800a365a18cd41b1afe122ca17430f861e3ee47168dc70e961e741148ed514660c6418d83df1f690c6e7dc8e2d1b8e1d14905843307d650dc7d8806d1f790c661948fae861f0c3c7d7822907ca3b52187ca331a023b541e98fb306072dec27a4231808e3642117c22f06060bf45b7422f957e0bfc56142238d721a620e0c3071b5106ee2a3874e83671c8c8e3419da4e604520a3cc8b1a1d01be0a38331033a10c4037853d2432088c61b819d086206cc22d81bb031e1b6c0e0845508f6088c36781b3247a329403781c1187a05244a54223833a088c6a7843100de116c0a381c10d9e06cc36d8455247a11ec6528149152218ec0e2943d19d5071601983951b6106760e2819d18e60c642758e03045e16242c38d1304ae370a117c1471bfe371c3a387050e961c6c11185470632177418d8cb707aa370c11782571a2508be1118465028e37fc0198051050a08c41178dd71b8e1d148fd9431241610c41878dc300da368c19587e52a6e50dcb72810903a61cda18dc22300a2051c6ff85fb03f23abc652419d838a051c0ce84eb1bf2051c1f48263195634bc2fd940508c106760e2819d063630dc27583e918dd193666894b2863700cc11180510a8e11940a3831b194a4b541ca863f0ada1fd4161871b244d06762fd814706364b540ce44eb80de5b4c2184465828e1494a1a41c5838a1b3c99741c58862011c022814700de07040d981bb194a052496a818f038a09de7ce93c7254228d20e2c431008a32940a392d50db607040d98047029201bc548847b088e06ec0c781c5161610e460e41c5828e32dc655863f0ebd051e0a3840b00de1b3c0d984eb1615051e10281c5036606ec326818f0382051c13b85a108621b5418c86cf06361b6c36f84550d4a199c18684648dbf07040d9864d028e07140dd818f04ee1684218853700de1b5418c86cf06361b6c36f8ca5247a11ec5488f811b1618342ba830d04f2093443782591a351b7e230864d886214dc037923a84ef0714037843104ee32646e8822716f613d46d3427780de1b3c0d9923d08710716218806f29b502f645b8a53150d01be03785fb06da07040d980bd02923b941028cc904e209846ab8d4f1a3102f611181ef040e01bc2fd8d5106da088c18d80bd1b6218ec0ce40bd80de08942fd8ceb04da35a2037ca3304ee01bc64c897b044632c405e8cab0a8e349a05ec06f06da0814640940f1dc901be4bd822300a20db40178a33038a081432680bd00de1c5c3a386df28c237e236fc22300a248a2326c97b04ee0714102822300a20db46e685470c9907164bd82771466088c02887df06da10c436f81c506620e6c2038ca512aa37446a4852b0ed125ee13b8c5f186e28cc1f08c6e8fbf09dc65e4465949e09e469e427784ee08944bd87df08ca1b6c218839f06365a6c161497b88621f7c13b8465073e0c6c1618431063206cc0dd92d5292e0c323efc431073e0cc213bca3308620e641cf836d194a10c418c86df038a1b3c0d982770bf608b412b923d12f509de11182771bf231ac3ef8cea84ef3544111854728aa15943a2874b24161c6c4ea848b246e315413b8cd493ab354411185470aca18fc2928d35187a31cc6a7943888cb10c40e0839f06da0c640d98129029217ec5198465045a095c56a89d488cb06cc21881c10292116c2324ad58446149469a8c3718b20f5463749d59bf232ac1ea8db888cb28cc218940f036607040a48ce3073e1b540dd89d508ca0b4a4eac6d50d9e1a92426c84d2c262b52232c1c110624582198c331044510c666289d5086232dc232826318f927561f289d49dcb0c6c527857f054d331604b85fb1989365e6cb94189dc71dec3354ecb822652d20bec17d1f7605fc7714eaf872a34720bec17d02f63c920fbc54703ed33660e78dde977f44bc31f9132846b16ec11a46b98d621ae25bdc5330b5a015491d8b7b040a092a5bdc5332476255c8368bbf040a15440d98cd9264e2dea5dfc95717951aae2a2837d0ad9163628d896d0b1a1aaa41fc3e903bf077c1ee8f528e5702346bb83bc83bf32ac391806d0e563b84023845b1ece098c135826f1e063c5479181eb01b2044c4d884571d5e14440ef9249226e23040db81b9177d077e06c81eb0ad20efc00e80910d8a077c0c48127051a20fa757c0d91362296ca85947f095a15a43628189261d1cae01e872300da3cfc2d0872b04e23d9a1a6c05306fe0d32395c4551b423d7c066846b1c3e04bc0d084b30982110439580f08e470f443914e6dac7a487412947238e460fa47a547238e460f8c8b247239b7201143918fd308b646b473680fb01ea4c0c042808304d61b1487d4e6d88b646b4795826f22751c8e75783dd233e1c8c9f9827123591c8e295836d073246948c3812f0e4524fe671893e942f015450b4d39865e34e256fc01715bd28a60f38a288cdf06e433741a186fe06825c4c6f911e527ae36b89ea81cb) (q (ReplayFast.packedGroup 6 0xe2431744998076133c26584551942329cb7787bf0f9a1f0464a83d1196630e409796fb09320db41ca863b195a2dbc82547c1994e201c40845a98b1e1b3201dcc9d101600ec63c85a919661f543e08ca707a23254403c06d191e1cc461c403b993a16a44058cb30faa1f0401d88091942176cb808ca70f7a1a4c4038b07284a32b2405c8a3101632e467448a38faa32ac40587c10b5200ec4518cb919e2335c1e8806d19b532e6138803a9957202c3e087d523fa16a46fd8ced1bda0f446dd806d1b3a25466368731899e132c097837f0e6232da405c7c10faa47f4022803b101609ac1378d531ad6062c7958821814a050c0a2878290171f543e091fd1016208401d85db099a133c655895126e636624a8c43b072a2542655c7d50f8216a401d806d2e021efc3e68cab1b6a0f446f84cab899e132c65548218076176c2d48c6d18d231c431f97010f7a201c661480b8faa202c9058457104132de26884cf2dd120863e087d523fa16a42678c651bc63784a0d8d9500da0f446d7480b8faa1f048fe8745101231946e38de09013115c3eac5a9197220243ea83e3101616a401d88b1031609bc6b647d59972208401d8cc50faa32da662c5a9197b0f8c6784cb9807616a46c483d11aea327464484671162062cb8448219042314a65bc5a907c637c2410c5a907c631c2405c3cb1b7d202664e85a907c632ca384c089010e1c2201ac035007e30fa3eac4cf0996537c097838b0f311f062d4880b0f820f8c46947c18b52202c01d8c9d10221f0446b86930faa14dc41c82cf1012230a3ead2190faa230c41c869310120b3a3eac36d09a2133c265839b059e230c16b812f2dfd1f0664e88110b52202c01d8693099a132c22b86072e020f443e087950faa022426381772605202631f84cf09960e5424a87cf0f9a1fcc4048820993b32742d48cb187d2202a655c63f072a1252654c5370aa61602652d3b50d9234a264fc1e129aa1b1c91e47c388f21f0c23b4c9d87d232724edc4d1099e276a64ec5a91be216a464e8c709147133c265837d114532762d483e51b1232746cf803b09a2133c265837f00a60d2c3d387cf092a125c31f812f1bf650946784c9d8b520f946c4806d19170f4c6df4c85888e2f5a4a8c4d1099e32143d38c8b12a23672645c4cf099618fca0b84952e2e3652642c4cf09961c2c3e79701092a18fc6f04c7587320e746c249518696014c63648a38c7e228ca0b47099a1202046ba470787a6316a2d4c227045200ec2d4870704de3212383c03b07a609bc6af45a9844e28cc114803b0b52089c1378d5b07ca32122d4c03b0b5209bc4a845a98a760d1400a8c0f08725c4427a44a78df6090201dcc8b1c0a5bb401d8d1519160884702403b87a6371463a8c9f191638142d4803b0a6614ec99e8e010e0e32746d2403b80f60f4c6e28c75094e363c3848da519321eac3a6803a8e1331d464f8c8b1c0a16a4b4583f1003a517c9c68e00894f0f4c6e28c75005e327c6458e050b52134426784cb2da60afc0368015003207e46d28c0f28a60cac02987091bd2129c69d8df70a8204bc1a6837f0e611c26b7780cd0e11327e6458a331c0932769ac94169917322c1f18d8e99331344267805306ea0d2a645cc75006614ac6458cb928c616a48fe8e0109a2482ca1b8da500da0f446e24c8b98ea13442678c8b1b4a014ca30874524160d2c1bf8df6991716a403683d51b890f061e08e5722f53206112847e98fb216cabc83ee98e703ec0c84c6f83b25a72635c25910f63e525e2c0fb23e520a607d882923e6045c5e246efa3c21bbc1c48ea68ddf1bbc1bf837d1d391bbe749915a894b1bbc2528cd898bf34e48614c598cfa1a7499f48ed83fa07ec4b688ec8b1b4d042af858c946328c43dd4c55949e07ca61ecf65072a3d820f9c1f303f230de130800083e7098c0f94c1d9fb228e25e5c3e7208101be0378ee28b1b01bc2c648c580de23125bac06f16e91a9e03786a696df01bc5e5495980de2562481c06f12052106037884095ab01bc64e4ac380de4c3a476c06f11d9166e037859a957f01bc8f44a5380de53920fac06f03e928d6037938493ab01bc6e049c980de4f424c3c06f24712606037915092f701bc64f466180de19824bbc06f2611211603788448b2f01bc2cb494b80de4a524a2c06f24c91656037859491ff01bc95f40df80de037a45bc06f242521c6037898090df01bc4bb486380de272242ac06f1951049e0378126908f01bc4a2483380de23fa3fac06f10a906d603781b48fe301bc42347df80de20ca3c2c06f0fe11e0e03787848be301bc2f8478180de1e0a3bdc06f0f011da603792028e9f01bc3bd465980de1962370c06f0dc11b3603786cc8d8b01bc362467980de19e233bc06f0ced071e03781c68c6b10b4b23437986f218d239bd0c921a61464737471784b209a47cb46df84d607e236dc06f24ca008c82746d583b216e4057913f10b51abe35795b8816702cc48246cf90c6159c2138ef8850b149414246b98cd615ec33a469983c6261a2fdc62b2741177600b8247235d0d961f883648ab714e40f385ef2c5e146c34d869f0ab5161ea16921d258511963068c0a886342941f183cb23410cc6438833106fe0dc47404331a2360e2c741430f88623ee410184311f720cc47d7846523fa3ed41878fbb0a563dbc716803300a2) (ReplayFast.packedGroup 6 0x116c0c7814d0932036c0cf817f08aa133426792d9098e5334364847b0352305c67f8d52831f12640b686c301b6067c0bf8475031d067e0cf82ce88eb11d435bc8c3072a20e223ac03b08aa0d9c90e84750d9217a691e81e3058511d690e928705850d9e1b681a918da0dfc1e98d9d06ca36ea0d4c36d072a0df462b83650e0d067e6348ded07a60e046da806d1b31063e0bf803b0d8614f422a8499099a133c265819f1826063cab191ef0c2d067e151817f0d8600ec29e816d06da0d1400c801308aa116c24c84cd0996067c36885e902ca0d9c61481a912c2065454a927b092621c21b3c4ad095206dc1d8836683531334265847515f9067e0bf86c3007614f40b6836d068a006400a845508b612642fe86c1099a067c0d486b709964a1c23d8477036e533435e8c29152a2bf4249817b19bd1af62568adb06be1a0a23ac09f142905fe01d86c302da0db406d845b093205fc0a686bc82ff1b0c01d853d02da0db430883450032005422a80db08b6126432b865d130205fc3ea945d299a0e14a2e81b725e21a0c23a8ada8fab133c2658c1f183621c42d58dfb072a31c20bfc03b0c221154b8693d527ba06b40d7847b02fe12ac9f1891100da09e42d18d668d7b00ec29e86110c1a0d1400c845525121f5428486bd2e1a26149ea93dd086606b4670817e8d7b142435e88b90762228453046bd807617f435e84cd0996202a3eac03b0a7a18441a2801908aa116c2fe86bd099a132c1fd8c9b00de1bec3ea880b9856309c5e18a950b5622b23eac4cf09964f8ca6a92f124de0be457b817b061d036e01d86c302da0db43ea8e6b0032036c32d86550c1a165460540db82da0db436184990faa39ac00c8015007614f422a880b08b6133c658806d040a16045bc8959029a0efc4388a91193e4f6c06d8c25098a2bea438c3e91be1202e2c884f512ae2dba3eac7d500761b0c22d849907a6336c1368d5e8fab12641f4822719151b0e0b684991016361436188710faa089c6c447d58faa003445147d5840633ec2a88d7313b61f543d548a3807614d41b685810cbe196c32a85950ce921c601d836d00aa054445147d58e9a51820a8c5350b221f54681865b02a21a6c3a7480b82da36041ca8c528f631b1c978417f899a133c57a809f141905b624c816d129a05fa0c7caf7013e283a0bfc17f0932133426784cb031e2f7c5f089f9013e2b8c263c1691169063e0bf816d19a6202c24c803b09a21334267818f02f62b8457288ab07a60fa46ba8d89076214e4681869f0cfe21c20c7c16d1016126426884cb098e063c3d88bd8831f05b4405817f0932134426681e1031e05a45eb87b187e21b0e1e98d74898f05b40bf84990076134426684c728da07840c781b902d22f5c6db88a2898f05b46b9817f299a126401d84d1099a132c5f48bd91276300c0b484c70a7214d43d844c78c6633820b6c80b02fe00ec26884cd099e132c29e84c70d8623640b68be917b22f8449d8c0302d233844ee818f06be48fa0b6d4cd00760e640b648d9898e533426884cd099e07840c7816911b20e6421792d927de2ff246cc03b099a133c5ef84552c4a4b62361c4c7299a00ec26684cf00da1b0c0f0818f24be05a421788d917bd1b0e263806d299a00ec0b6c8d9032a0bbc24c816d0d86133c26583e91836283cb558bbc898f00ec24c8ae707320e7c61c8455098e30fc62b8c652dee1f02263c4c70a2636643ebd6fb1b29144e65b87310f4e5bf46ee44c7807614f426684cf099633a466b8ced19ca32dc9b987a70bae1f3c3eb8495098e18ec2894c3989322b9c24c83990076134426684cf099611540bd8c3f19ca33a466b8c392702331c064948702264f8c609842f17f92b9e01d853d099a133c1a28455002e0064573817b187e33946748c39198e17bca43825327c648745ef4c3989a21334068938119ae01b41e98cda95cf00ec29e84d1099a133c2658ae115ce2b8c5728ca506be01b445c480b82fe234c40582ce8f4b1e94461480b9186235c01d87a5adf61154303417f80761e9424c803b08b6202c451803b0a7205fc22d83d31aea0fc468194b71391202e24c817f101600ec22d8c531b8e31d2405c03b08b61d143d7880b1aea228c1f8803b0a725a2c681946f08b24b1a4a6ca3311470fa46c4417f807605fc419c45b1ae505fe01d817f0f4b116c469417f807620240bf853510221eac3a694611b121e946ba8d030d361a8c34f80550e9e53444a6949d07e620ca408ccb718a505fe404817f0f6320446c4417f90123614a0b87a70fae1e940bf8d748f4b1e943d8880a82ff00ec29c84cd0996340c34786a31ab605fc2634871887210cca3683f310e22b8a408cd85282e1eac3a6851f2981202e04083d51a1208846c4480988b600ea3e0d417196e31b224cc03b093231e43e0845b19111f064058c8f0f8220246508339093231e4408803b09a2133426794150f2e1ebc3de8445087e110463f84fb001e520c8b983af27c6487464a83f117f9202e405920b0f2e1e9c3858ca706e2126463c803b099a133c22c8ca1087e110427880050675202e64c8c388f831f046534809893231e4403c45900751f362f380d11b05126624c8c89099e132c1f18cb3100e1f3c65387cd092e01f40988c82900f126464487490a6254623eac59116de4d823e6c49919121f061c58c388c5f)))) (q (q (ReplayFast.packedGroup 6 0xebe1f4896e86bb442c8798e7d03423eaa1a8d1111e260f5487c434b89c254ac05687ed0ec61c9406180c5013e0c5409a8b08862b28e41598a2c85af17bc1838251290614f4350869d043207ac16b89dd0db60c541cf86110f090c5635084e5239a079216bc5ef060e094434e86a10ac2520c11282190efe2104437839f029a4d7c415921d05de213416b8cb50516545c26b842521c10b5e9b5819307ba4442167c41505662ed210cc30b0c2a18442f782d723ce06543aa9483062a116422d91ef243a112c0ca80ff26923efc1a5801d23ce0c5472a934128da07ac10082050432085428d83bf06ba0b3c296434b83d62bba10cc1eb22d2157c10c851a867747dcb5942d78b5e520c41580e108bd0b3e07d8a908517595497484850c45003e007846e848b003c9a6422b801e1cea0d5c00f035506a60078710833f003c3f5416d801e1f9a079c00f0e81036e350869d0ced00fe493899712fd00ee05089d4806b14d43c0851a801f00d400780db07c608a46f84035801e00ec6c0853d001e05b406d8d99059e020c6c0400f801e03cc01a8269189900d60798035040a31b201ac00f006a00fc317879f0e9a148ca8c40f3801e00d41c5812f045500d6007816d01b600ec01a8d730a7a48641b68c5708aa1f5a01ac03518a600d4007803b01e636140cf865f04d2350a0cfc03b0102234a079c3951b8e003c09784cf09961d2c3e88496806b003c06d803b0a7a020c122836d0f49003e0b680db0076003c01a88d719a6335c29e80838732486201ac00f01b600ec01a8187010602240438929028a20243848d431aea34243da875d25020b1412c94831a41020e06d8187260500d6007803501b6067c00680830352060c0da80f28353003c0cf80db2606020e06d803b01060224042876908b220a426684cf099612ac57a8c13247a1be42628c18833f036c0cf80a11251067e0cf907301b5067e01a80db031601544ea403582da20cc01d400f8076003c22c8035146632f201acc3f071605b466b88d709a2133c0cf803517a9067e61f838b001e13442668c8502da335c46b803587e20f2c66d400f801e339401a8c3f03520e2c676819f026a081466541a9801e30fc01a8ce50712067c0d48135199506a601d84cd099e0ca43cb91fb0f7a11043e680c9198e567413a828b0351020629a843a801f0cec1c594150f2e1ef43d7803b069614d4040812901b6010c0b684d1099a133c00683510c0e0b5c220843f0f9a154400780c909f6175c41a866f2aee0ebc28d94832d9a1e521a8c03b069614d4040833b071604a40b684cf099650543cb879b0f7a1f3c24a863b06a2365421dc5511a210d4626684cf088210fc06485d701b600ecab2805925ad0d2e040833b071604a42a480db008600ec26884cd099e3784a0a866f0f2e1ebc3de8441087e1f3400780c909f634c4abb9565075e520c88e924b1b750cee2a4816d18da230c62b839d02da036c01d800d18da230c62b85510676417ca638c5b079a31c41a5921b08750cee00e833a81031524115836d07160204461418f801a262a040cc6518da05b406d803b18ae0d4400e8089010e504c62d8c45243a02043aa87b3031e31221a8c16d18ae1544006803b0a6a036c021833b20be504c89a895f28ba0fe4625433b801a4c0c02f801f0086060c0c386608457133c26587992829067e26784cb092e133426787cb0f9e1ef43cd843f09e20cea0b6c34702da067c11583510dde1f04905879708ea31941948de088eb201c1a880350456067c1a386ef0f82482c3cb833b0a4637b44a88cec86a3067c6c0803b02da0d446be43fd94660d9e1b386a3069601544ce4367980a351421d434b96de1a6c366422b80760d2c2f680db08ea0d9c1158055133a10ec284854f1a8a0ff434d86768877267429a8cef0b52146a1b3c36718e20d9c6f8843b069511d61a58367146637c4638843b900e1cc4678434b86ce05b41a54367833e05b401d83e31afa36041a8cc5308b21cc4669434b81b608a46f14245807614f490c80da833f00ec0b6845b08aa33946ee873118c905b606d803b087605b40cf853d08b64864674836d0a2631a20cfc16d033e36020b6c19f02da09141a58cd30e62314a1a5c16d0f7e1e8c06d803b0a7a0d2c8fe921906da1f021a5c16d048a235c39888c2848b1efc3d1819f0076116c408837f18a505b60cf84d1099a133cb7787cd088210fc00580c909ee175c1a887ab0f4e1c4c3e7816d06fa09141bf803b08b6314a122c0db19a6235c8fe8cec82db036c01d84cf099612540b68cd311ae331c8fe8ced0c8e30fc665959d283a09d40d4d431197d05b601d845b11a634843aa816d2905067e26884cd099e06a41b88245088210fc002819e848b134426787bf0e161e8c3cd8349069613b4a2541a9848a1e5c90581a8848b13342678245088210fc00284f106760dd463442458f7e1e8c0d4cc9918d1067e00584f1048a0d2a0c7c70b0f9905fe69486c90f6105b601d84d1099a133c265845927c648746098bfd085e2f7a06dc0db07ca126206dc0db00761b0c0b6836d08b61264265845502fe067c0c7814d0d6e06a4548921d06ce248c6a94367872a0df462b806d0e0d06a60b686c30076116c0c7814d0932036c0cf817f08aa06a41b3921d08ea0e5461f8ac5189911d66768ac51aa506a60b686c30076) (ReplayFast.packedGroup 6 0xfb48888523201a371c23a90e30a520f342fa447587da1c0490c84748beb43bc3e290f887db48cc51983ed22061c0411390d307b609b480343ed87da28cc15f8169044e09b486943eda1c6148c8068a331b8e1d14905870f21f21f141f690ee8a4707bc9a14497805e147c1c986fe88cf119c4d744738a56439a233c36d2826416a1e0c227224906160c28189038d063692f81e108fe49840c6435ba7aa148c35b8a3306b60f0423384590be9119e90e923d0d924a1c161921d247a1b249438a4f0782148c35b8a3314cd0f06120817f089a2e541dc435b89ce148c0bf844d01d20d6c72c8569038e11cc233435b8a46139c35b803d14660d6c22691352cda136c234836d0782125c097968315f1125e24b87190fa51ade1cc84e68a471f0c9f8811b270e05fc2268a3308aa4f54385446789ce1f0c1cc845e8483148c35b9327035e4ac41208a33001a18544b6931f01ba1844274817f089a119c385ca4f05861c26892926114cd1ade99381af2562148c120935f07321ada291d327035e4ac400684e928da05fc2268a33125213541dd85230c2a1164836896d08f64c7c36b821d0b3d148e99381af256200349af86f9089a28cc47092b3067a11f489a853e88cf489431b96a0849b293c16181688483003437c8a330a46119a0e0c1c127921bec1cf8537040a0d1400c85750cea1444120839f0a6e0d1400c94c884830e7c0e08575049a10cc0e093c90df60e7c29b8345040a48ec12080190cea144400b93d508c206b46708452849b0e7c29b81c10aea4f249ee824d068a00648fe8611108a1b34648830d04591c1e37b88f28dbf2a4c2408aa08cb32a8c5fb8069144507061cf8537068a006410280152476196421c8699038254ac1934659873e14dc6ed8345002a185c21c862396f216049ed932708660efc0d88c4a83830e7c29b8ddb16f209341a2801523fa10e40e082ef267e188c99086168c4708141cf853703820bbc91d824a83830e7c21c85371bb62de41268345002a47f40e0861710de4c8499f41c1840a0e7c29b85810aa647f491d8345002a10e4219862300321a642a7854d1bb62de4126801703824cec62a41c1849610e4129825505ba54d40e086e30cb20d4423a866f946230743dd465988160c9c32c84e0864f0c9c0b44659813e259498284c514e1189e2d58b928c47160428484c7116a0efc0dc8c4a849b0814126839f0a6e48ec0b483670dbd0c9e13883510c4509361cf866f0e0e14dc1cf8221068a0064313899d06ce3d5432c8d4516f2163c113843904c60c9c9ef86fb0c5a36cc126827904d241e2383c39f0a6e0d9c91d87070cb209a43114707873e19ba313c39f06ce376c313921b0cf610e49ef8a212e1d107e20f841d14491b6e5618976849f093ca1d825285bb19dc16e87de8d870f447594397872e12ec3ba4397872e2fba360c26d04de07e235ec26b1a3d1ade22a87c28cbf250c24a462f90ae2a1420989a48c4739fc12586230cbe445c8fe8f190c5e47f435b8dd92231197e311865f21ea371c3a2920b07d9197e03690ff044a0f4c78c462f87a643fa311c169073e0e6488b90f5222604bc3f2460786fe09fa0b4c1691da6181c1f28f9e8c0f181c0b4862f1da5181e0b48ed30c0e188c7d486b70cbd0d9e1b3860f24351ade29d8d030cdf089c5bd46238c0e5b4c00a8e2b02d23b4c6e387452416188c32fc3d31f45188e715865f1f4a01b4a2993711f41181e32f8fa51c56253c7cf839f1f5214941b6865f1f4a0e7c1cc8fa91f423e9c30388f082d308a40b48f9f07c63eaa0b4c1691f4608a41e88faa82d3197c7d291fd1f5201b40448fa102d20eec1f58e2b26b250da0b4c65f1f4a01b47d091fd1f5205a49f98d0103f23eac3498fa70cd20df431f8bfb1712188a0b4c65f1f4a01b47d091fd1f520db4715805302d20fac9ac87e282d3022432f8fa511be05a47d38e2b00da3e848fe8fa91096115430381f88cbf0f7c769822907ba3eaa317c3e91f55188e21c8b0b1f49181e31f866c8be31d6490386aa8b9b19542ca80348b5f0d449bc45a9856a2eda2a4c1bd26810a660fd8298839724ac66094088277072c15a813a84471b9c2a488130446192c41386bf2c85152637387fd104a1732291c33d11c1144e54d8a5689f74234a2c44f785f2249c25984bf173513c622e85f123ad13b6276838b07123b22276d17f072a3a7a268c73d1e7e0dfc70f44cf84d646da266c407037e11f2265c45b0d4911462288616893319dc341894a82eb05d44d38489142111d688883e91e2511be021882120e510fe01996328797028c024435184d21b7a1a5ce1d1d5a0f5476242d79f920fa476b40dd8d460374183948320c903762f7830704a2037406d82950d421a7442082d7040d037629e85ef060e095400b81eb13ba0d14128882b243a007caeb82d7074e089429e85ef060e095400b81eb13ba5b5c01194cb068a18441b686a10db60724128882b243a007caeb82d704ea0374a418219081610d426d84e9069634341a883cb087e11061e983e91d6110fe21f83d307d23f540089188887f0f4c1f491a287972c241a8c351079610ee7a483d11ec10f2e1e58e150ae2386a1e5d66307961d4c3d4871b1a3a3b6413f8edc879737544548f3e86a33b3c7058ef31de20684776434ba43a575c2d986d7053e07bc1a5835106ba)) (q (ReplayFast.packedGroup 6 0xb0c6bb8b6c85f3062c02a804329b109162a4969a807700ec1029365031601540c1818701f6091413a82bd014224144ea87f51b5a3adc81e91b306e2541422d916a848b03ec161863b007608149b2818b00aa02844ea83a72256087c1148167136a4ff417c824514b900ee0c5820500aa1ddc01d83a68eef4d945854245891e3a920afcbc713ea2f445dc8b9102be074c057841904891dd6891901100ae3a023b8d39125e51da63be826724a91d7693e877a8eb34f3415282b317051cd628886390b291b569498975001d14a643784ea80e71af403942f785ee14a2344c6891175104620886d48247048c9a8406f8c5201ba035c06b0e6903e627f80f88e0f1844383474381ba523210cc1bd043110fe020843e8bbb008c2ee4027804e2b7a2acc1e70ab11d064628a8c8e7b4fdc21c437b86f6342a39dc4db10b91b6626d86d88a1f143c50e473585763172398c6bd26611c66158873489a313444be471398421dda388cf5b13c103e628580f8841f102c107441f883e5082387c1e9157d1c2e44b829505b9096e0fc800104b607ca380c1af037e25da010c6bd004106960d2890d0ff6025c92d931d04591bfe2dd87428d5f10bc9b24675837a1ab2339c5731b15199e09781688cb3068478546458a5e14ac8de462382d209b486b4613975a0bf457545d193ae109c4ec45c1918e10b41a04523815a341cb5985610a461f6a2bdc0ad03b21bccb5390e10f121584291d25b0ce6081a278c5bb0e3e1c9492d8803046a148c2e943c5aa260ac41598aa2877716ec21280ad121a030c3928803120e174c3758bd286832e041a043b18412244a1d5c3ab056654521d5cb1105522cc21a0cb6b05522f3a0fac2af0982248a047c21d011d05464db8b05034a2ada00cc2a3008e010c00980fd01fe0ec40a8801903ea0e0c62082030c5654d49f08a59005a1074151863104d6089c61a41f585460a9c3168ba1005a4f7c667402d8c260d04643401982a20ec407e82a30032005c009843308721bec1d582030aea15ec33a85c1005a0a9c316877f11de199c3449486805b0ec421982a3003205440098439075615d437d857b0cea170407f8047005a0884113925d06ce07d42c78db3094e2b5413c8330805b004c15183ab040603fc07e8047008600b20a8c3b101fa0a8c0238043002a004c83183bb02a24a2c1d88013002a010c02380fd077610e48318227078a099cadf43c596f214cc311936082a310e421980ff01fa011c0218019002a0fc43778203005a054411082270789132e25584a9036e4e4a1e2c5912d16303ca35971126c235e21ddd063149e321c1e28c0f26ce31021d8c047008628cc64382a301fa004c021804714660ec4527877101fe0054265842f25160eec9b382f3040600b2265c043008e03f407f8a3300260a8c1d88435149e5a1c2219060876315fc1d483ab086a174494543ab9306081a016c56100324a2c47c8c87224a0eac2198439005a0fcc93c84cb0aea15ec37d86750b2a17341d8862b09e1132e426952b09c201a40568315013e030c392880309961964537826721c1132e90682b314d90eae94583ab224a321c47c8561109a15fca9584e1149e4184a9a8443085e484411682ef09961914357809f056a0c52357c0ad01864c1438f87b7266a20f2265c0ad0932027c061871f0f6e4cd460890e1176d126651c82b115b9110e54f828b05660ac4424402d803200541539063086610e42ba862d0af61bec01640398c5a15ec370402d87e61262003c6bd221100168e58c9308b600e400280331c45001601991cb07d600b426580391c3e324c0028e1d0d5e386c37f8e150e7a001c69584428dff0fc41cc8e17057e1ade1e88e208d5f115c64944438bb611ac22144cb8382324a05fc143028a071a016c4cb1926472c01684570d5e00cc01c8e1d1c36386426e8e6b007200cc71185db0a5e3874002863b0cd2387c151838f0cbe11a42358e1525ca382c44f91cf0fe61fe44fe8ba9160e02b437480be8d5f00cc01c8e1914660f74a9944cbae1a472c2178c9308ae0afc35786fb27ba48d4265923d035a12b40199533007238741cb84d107e20f4470b46af805a39ac649468d946610e22eccd7700561764202461f913617042e183fa8beb420484b45d98122071a2e3c60d13ba1b320a3d535028e55622c2ca91001d14b61ca852c8a53055c9c544eb9bb64b5a23ac30f04d2581a1f6c39510a50dc6a538328860756e4357868c82db0dc4a4a91dd282902ee407887f15b100be36486d10dae105c3ef400f9cf200bc007910f0176536c871802f0452488a05dc61f01764444007910f0a560db4019839f0736080c88190ef206207b440d84eb201902ee114802f805e28cc0178227001e443c78980bb220647c41ed830321c502ee007910f03822b2a017cf13001e443c888922f038248c2007cd4d07da444423a85290bea17242e386b7073243bc37f8f13005e1514029832b0a3e371ca9b866d0fca1d1405c80bb2416506c30d810b001e205c0b680e30b0a176237fc4750a521adc1cc90ef00a60cac1f6840b2222353404b821f20b200cc6e395370fca16243a281d324165b94a1b941b015e042c12246b788ea187e1b68b0e8beb11d41b68b0f0a5211d41cc861f21dd14a61f687a1222111d61f691110e0211d488183e11e260f6490c90e288eb) (q (ReplayFast.packedGroup 6 0x162c32a816d006a29b44d28a49015a4f8455286e918de08cc04b85b3108a08b2119c0ad121631bc1198788806b15fc0b68561006a298c4cd8a4303b2372a01ac16d0ac200d42d983f710ce4f7442643f7806a16cc02a857f0b1605b42b0899914820fdc11682090b2e49d4305925b0bfe29c21fbc20508e6003ca6d937f18760fdc2194035840a15fc02a85750b16195432d816d0a6a1b842e68845006a1a2411694db14ba24ca1cec16d153a162c3088aa11346075c0d28a4686df11cc333800e82db08140a6816d0a2e03ec1b78575073a1164a40942306d10e7635886d30a2e14d40b6836f040649fc3aa800d044a0e742e3859e873b1b4c00685352d2e171c102839c8d63145c0b6836f040615d493f8755040a00348e4865b0b9a1024112859f2d2e0e722cfd6df086d145e0b68535040603ec1b7800d040a2de42c08ddb09d621bc9d8855123921d542748517086e22c46254517801a48ac1cec9f723a50dbe1028535073a05b42a88581029a195432d800d07f6183422c92a90b2a520421c8df306dd0e76102814d0b3e05b422d858b04060e7428b902317963bba350cb790cfa1b3228bc51702da1a8228bc20524fa03ec0b6800d040613ac93f86df0d9a1acc28b459f82da08140f7859f029a49f407d86b109d649fc35986df8da61d5400682d30aea162c116859707f51ace10284eb0aea196c8e4800d0b9a102421946b182da167c350c4e90871167e102814d08b615de2c58c868a2f15d42c5865b08b61b4c2e68f4c873b102cb6d8b0a82db35ec22d800d0a6a05b42bb896d0b1635ec1ce80fb0c1e41b472a85170b3e22c41164517843e4ab4945439d840a49f410e857f0a6a1d0c6bd8225040a080c95c91c902da1164350869d0e9e1a8c00680f501fa41b428b839d2de61cd469f43ab8c3a18020b6c57f1af603ec00682050a6a15dc93e948d02da0874567416d840a14d46bd857f24fa03ec30b9249070a35ec2bf853501f6081493e948d040619cc30b924908b24ae4b6d89e308160e740b68341275215ec1d546738c2e09e42f582e882db003c8689079219205b486546019a82485c6ef44a58c3612922ffc7fb23fd170e0ca96e7122a117c1cd806300aa011446e45c18b824ea22ded33b149d14c60ec81cf1371148671782611cb9145e1128c868777274c15780c70776072a287d2d7172a4bda0a4c1bf036201646438205040608940a4905526820a7c0fa44f792aa4934218432188e628cc73e832103820f8c738447388e60704738858b07c639f2239c367064339d417bc3dd1cf90b462988472859b0c1c990427b8a42180440e40b9817206020cfc7330f8e204c27b92ef00a6067a09cc1db085224041688138841f055c15881cf05fa042411d88bf06421ac4359888905ed067e37483112d8a54f409f861b0a4235742a285ff0fde1c14905873f0a2e1f8c2de819e833b294c49f40b5841e19ca059c0b50166313a08ac2cd0dbe09ec44a407d9466045403e845b0a72170c287877b057606743518b0b068a005c3bb419d8ef60b040ce477b822a1dec32e89808ef7045403e84550b86143c4d9845b0a722c2c180874310f11a1601189ea87db18fc1f644018ef610042ae88fb0d091dee8ed8c468eef56747c945c38872143e287970d26be0672287c2271466015421981150a1e351445b819c8a1f16b4274861120da0b0c2e1850e8eb714dc1cd96228d870dfc00746658cfa19ec33240cf8592033a049c08b01261022339ce87228a0e546f74375a4fa218a1b9c37506e639a21bac375071a429a2c5ca3306cd158e0cb882b2a6a475204cc37f013209fa299c9e716d218e2289ca332d211436519867289ef075490f8dde89e313c499143bb839a027c1dd4233a4b62794119441993a6031c20c80bc89df13bc214842b153913be4d284271345118e295966e879f248448f43b180aa1b242a780350a190dde2998d3a86e301544e4432d8a9e33ba17cd40728c1077e0ef8f6484b7081444242458c56559a0f9c1f304d6096a0c3c0e905de11fa0b3c7ed0eb608ca0afc00d06ed04de07d8934824716ec3b087ff24ea0ec4b2840438a1236aa01fc8a5289d00ee10080a1031601544ea815f014200ec205818b00aa060c0c380fb012e03a415180430c760af421a84390afe09149a3861f120a0be4447804b024607441d2810308b60cf410f8d3b02ce511c7a284f708c6144c7279163007e075c18e878d0f221ccc392813711fa4c8c03380a909dd010e0af80a10076062c02a818701f6010c9a38905058653645b6415f8142062c02a818701f6010c9ee923d0d921b1c10f841702be0b0c4b589d51d960f3a0afc0430142062c02a8187247a1b2401d837108660e64aac836d08b61b1c10f841728da08a410286e327ba102c0c180fb012e03a415182c308ae25ac985890515b6212ca3f80a70096175c0af85630d2a1494487832d177e18fc4788e90865b0cb4727881d0b16162489e46959b26454a2b1c0970d8629743bb848b0ef6158c34a477b971a308a3bbd61d17462f4a34aca5d0d2a1b0e13781b28d2b1a5413786c31d991a5601992290aca31bc2458bbb1781057e1518de702be3a2c8a682812035057e52e86950eee58245e083170216057a3bbcc6f0c9a042c50946958d2a2e321b8d3dd0142062c02a818701f6010c9a389d5120a) (ReplayFast.packedGroup 6 0x94101816d040a08943f4858b149e021c1cf9124810f00b4294405b8bda4b5a015c00d20d900962c5805b0bea016c0b6802b0b16021c072935f004a00b4699819326d5016e0b6802b0b16021c072802d26be080c102805b08b60294a9a81f4814b4964181840e80b705b4015858b00b6021c072802d16f24d7c1d1834708860034016820302da08142b0953502ca02f2043c20506424154102800f005a00ac9af8025040605b43ad808708aa5cb423c8955036e212c566408788b605a4097803108aa496488090ed0132402a02dc16d00564d7c0eb858b001a00b4102805b001e41543ad845b15e256dc073405b8b16003402d8087014a321c1168455007d02960128087077a162c015800d00b639541d8816d01ca4d7c29a802d0406081498188df0bea05940fa8149152203e488640878b1600ac006805b1caa05b4072935f004a00b40439303014a508c02281f5029213dc12d816329f9021e0b6802b01ca162c6438c0708b605f4043405b8a6a00b4101816d040a1d0c2de402b801a0bd4016805b0a6a088c01587430c2e08741868449036e311a111c2050642003c1b38a33044604bc0b4845b20a9088e02d802d02da088c51c84c5154d088e015820500b600b429a874305de080c0b685fd0ac20e7437583b50c9620643c98deb14e216ac11143b58c320a6c4ad439d946e2a3c2528a6c86cf00b427540e7805a14d42c0855102da08142fe8561001e00d4190836f14fa298c031c3ab14a1016e01684eb005a14d40158743004a080c02d83670eb6115419f845b299a313c031800d01cd0d9e112802a80b700ac112800d074600ac012805b06ce061402f890486cf00b429a8ce680b7016c4828c4e82cb00b429a836707462de42a6816509990d9e2a883530b0100ae015805505eb00b40b682050a6a0abe101812da91a2e542de402b805a00ac09683a309d504b6102802d0a6a15442c08a3320aa00ae0968025005a14d422a875b00aa011415794db08b65b9c48a82030b86018c0d6845100550abe0228025014904b62bb845b08aa162c102822d032a00fc0be8c0713e6021e1028087025905f644383dd02f904b6016816d040a0abc12d8203045e1c0a043c96506060f84096402586ce021c012802d02da081429a82f504060f3c2be42f5873a0bd40b683670746115422d8087005a081429a83b507760fbc1e180e5081f2a7c260831487df0c0c48d841487872a6c55084b915290eee2848025076e22e21cec16d010e00b4102856126be4d94101822f07750d9e01684eb0046009429a802d1bb6080c5bc808702da08141b387850d0209542de436782da021c016886f0a6a080c5bc8025040a293c99d91df11c9021e043820502da0c8417a8025004600541b383a308aa0e721b3c08726ca4d7c10282f5001e05b4190836f005a14d42fe85610b02153c1b38035145e298c53e8d17039e18049da861b14e90d9e22c836686df0e441bf90ec86cf0bd4043820502da0c840128023002a0e741d1836706dd0e7626d800f08b613940b486cb025e538c31790ed03424402043c20502da0c84007802d07de0e7404483c3010e2a4422d8a3302d204bc2078acc810f022404382f5004a00b429a841908aa555c23b8a330a650f0e1ce8089040a0bd41d183670785106629a8b7908aa25621cec3ef05ea0054102841907460d9c585839c88330814190800f02da14d422d834502d228cc097840f21ed0fbe102800f05ea00940118015005a05b429a94e3076a56d44ee83a30bda116c4ac925925190bd601682050eb6162c1b7802d0a6a154417a816d040a00941da82030a360f3e2f785bc86df0f0c044969085eb00b42a8801d05ea096c2c585350b021d6c1a3816d040a158405e836f0a250e7686f910707ce3c3c1b7c089078502f605e841913a6031c2dc80af07de20543db89230ff6174c37184e4845f139427386c92be100b6016840b0cb613942bf8b0b005907a612c8f94806b08141b7402d8cb6195400682050aea1ae42ca8035005a162c0b681e908b608bc112928a845f15fc22d865b0caa003410285750d7216542c5822d20e64f7421c843083d31844006857f040a14d418184330872171c9ee8c91061a09e41e740358aea195432d820503d2165c35c402d806a136c2bf816d073a00b42138d2c805b00d425f822f001a00d42ba82030afe195432d816d040a158423286111352076c35c8597005a2394648841714e20bbc1fb4465801a15d432a865b040a1ae401a816d045e136c101857f0caa196c102859527c200b447285d5277d00b68e9887d08b60894016439d8caa05b4102839d27c22a921cec4bf006908be2bf803509b610e201ac20502da15fc01a822f14f20bbc54e8a6b134613bc2bd8a46845f5c34112822f07390fde55290e114990e762bf8432845f15d42c5865b001a070494583f30b9900d61ce84650a6a162c2bf857509a6167c9ee820308e60fdc01a972702da158428b81d9054a08bc8708a3c8b3f0154353451782da29c49ee84c51459119602a846489a700d41028575040619540b685350a2e44342694517806a080c2bf816d09a611ce2cb82050a6a22cc47781b7265223921fbc0350aea080c2bf816d0caa081429a8a59116623bc88681b711ca165c9944035840a15fc0b6800f08e600d41c88a7b084a266a01ac2050aea))))) (q (q (q (ReplayFast.packedGroup 6 0x266135800e804b011c0b6820502c6009410291c9001a03d4023908f08ae03ecb6d853701324ec408c83bb0ee20c1c1c24099804a081422d804708ae039c0948a5b0bae026473a8ebd1c923ad4751864308da0db4735409982ca05e40be837f013105f6135918e81330264135904282f309ac8d84165a01644041b790ed013311ac2a5831b0131039e094816502da05e473a836f01cd05e60bc8e4920863ff4817903b0c860dfc4a3417982f246c412e90b082f305e4321825d1cc6428c1bf849b2dea181a0bccebd000213e48c7416d873639aa0b2c00f236e097485940e7a016003c880907f05aa43b2012c20502ca011c177816d03ae00942bf8e6a804b00942b0875b01ce044c00340e7aa2e039c145416d95ae08bc272936526be24644534165840a058e0078025099d052622d863081f303e4834821f190e04b607c822120d103e607c916f025a089c88f412d81f245bc03e816281f33a5c07c8f2d025a05240b1c26721bd05260a480f91e5a089488f816322e200b48b68dc70e8a47ec1009023286209d43aa825f2135058e07c8f2d044a09bc88f40f9806603e4295927082933a5c7e080f9029245b46e387450eae33dc796812d04da3f020a4c02502c903e60b1917101f209ac86f40f9829203e479682c502da036402d82bb271105b67e0816302cb09c48b8416382920b14295802d290617bc8b68fc1007a058c86f8d0d04a2408c13a81ed0e8a47eca188e9682c70524162948304d23f020a4c0f91e5a426c163812d844a447a07cc5a101f104762a38395050103e604b8c8681bf104c9ab40cba1ee031e1ef83dd1e2d02f627284e70d9255f2057c2b3150d01664488f0d00b20db421983f126fd01668928a33224a2244786859108660fac1f880af26c210e437c83f3001a240c3a78681044e0d5402c8ac6815f02bc1f28f0b1e2a383c7038c8c815f3c344488e7121ca10cc9ac83eb07e250dc86d408784d209647cc40818102021c3188007060e5b82052c653015d021e04081ef29da19a404380bd014a1284057c14d01ea094c00340a585c6053407d91c924fa19a4258938703920294388826b06f102965ed86f517e62bac5008bad17ee2cf45f29201015e0c44052857b0e4e4c343b18179047d02f604382e3029a03ec8e494ed0cd2101c20186d72316564414e80bd231a28045d68bf7167a184c2bd40bd808e23ac1d9875e810f0534b6c855d00e22b4c2fc8457001a006c171814d01f6472493e86690a7e0e0c4ee851b14022eb45fb8b3d080a16742bd93d9158d0206a768b0a80c719dc2aa84ae80b700ecab24055862a0ad424c403581961412016c02d00aa009401a8a33010e0204aab92d700b64d0423b405b806a0154016802501020e7c1028a3302da080ca9a8a4f05a20c84089806306da1164126812f2d0634d48e8405580c600b40b6805b2a2e0a2c02a884d004a102c2b080bd0562219c2dd8cb4817b545c145840b0e060bf4073405b806a009402a839f1466021c0b68535005a080c102805b017a1fa48398a4f224902f6a4693212905016e01a8a33010e00940168203040a02f40d784e300b60a7c36b934110a9016e01280bd09c600d41cf845f0bda10bc02a8a33005a18e402d949311fe366c945405b805a00d451980871086016a05ec025006a0e7c29a802d264e563202ac025006a0e7c04380bd03c2015448a847f01bd015629a802d04060094040816d010e02f40f08e3f006a51b41cf8a3300aa08140c1850f025a299a05ec063006a28cc043816d004a00b420582050ac20a2ca8b86f309ae32d46b289e5014b1bcc05684f080c7081400780351466021c0b68025005a102c03180a526420394ad38561078a2a7cb3085bb09c1029604380351466018c9a08205001e00b4101816d149e0a6c14f811d290d018e102800f010e01540b68535005a0aba01ac0250382081401a800f005a021c0b680250102418c1338330806b00b40b68035149e018c01685350406081405e403580c6029401685350406081401a80bd916606bc99384ea814b00b4a3684ea806b00d4102816d004a0c840168081081617f42b0845b20b6029409980bd17ee2eb443385bb167902f61028025064204cc016808108b6416c5bc808700aa102c29a85fd0ac2122c05e8ba508b2256205ec60107561afc4338b72806b08140b68025005a02042fe8561006a02940e0937e814b298c53e8a512cb20eaa031c02d0a6a16042a78b79010e01540b68025010208142fe85611a0a56dc548965312b2116422a96e72b4e029401a905b00c629f2052d5b7149d021e04380a5004a0e7c519822520c102960b68205005a080c05e9535018e293c052816d040a02f4012839f064203e40b4812f14d612cc22f844714d103e60b682051e560f02063c025040a00b410180bd2a6a0e7c519816d0292031c07c4149804a02940b681d7040a00b410180bd2a6a0e7c51982ef0816158487081cb01f3089489240bd814a0bbc012840b005a05b42b080bd0516545c0eb80e7a1c232d205ec02d017a009405282ef02da102c0eb80e72c8e2a7a073c0a502da00b454f802d0a6a1d0c012840b040608142fe856101ce2f3cb3085bb1661039e32486190c36187414d8b66817b02941778025081600b40b682050ac2003c145951728ee1e3c3ff89071969029601685350e86) (ReplayFast.packedGroup 6 0x146a17cc2b10b510bd613890e883570c4c0d5410b8216129a16ac3a70792255201fc03f0459021e043895285a30c0c74082d11d1e01f429d8a331cde48ec16342d185a20fa470842d186120b4417c8e8105aa0bd40368e8504520f4474742d5862a3a44138830f05aa39bc01dc03b08dd0c5617c8e811d160c240c6852505a2116c9f9830f07321154a8c8e83058e3a243a2846b1cde482c91b82011c850c26168830303823a02181c2f907ca384217cc22907c63a3a168ce8705f23a0416883d91d1d0b461ed82d085f33a1c17c81e71d1d0be61ee8e8685eb168c74542e38a4a371ca608e1085ab09ac74842d18452384215ad11904c64212150d15f08950a1e1b9909f21320e0472e42859bd60c740ec8a0084bb074c12e882914c5067e3838b36821700b44c2406f82162fc403784b317d5061e952830904321ab20bec61102f9042e0cf8bf90df213940858bab030e2ba45fb819f17f213a4ae68cd90f221c9420589ff013e4c8c59d419f850e061e0378beb28da12e45fc410ba7ba2ba403784bb17d501be00682a102162fe433f86f9030e362c9ea861126be01f40d68669086601bc1bb418797560a840858bf928da2ba41428a7b02fe2f8c1648bf682170a14150817f17c627fc14393dd175629ec5fb848b0dca042c15b819f030e1932142c8290509067e5fb86e514f6074c4a08bab2b9a5a9c3c68793033d0a865d582a1056a0bfc5fc42b585420bbc4ff8bf1084619fc3ec8bf700ea29ec49c8284854327fc5f884232c8e0ad45fc82a125b612d438942b5897e2fc2150c4c115d10a1e2628ae8850b0a1457440f38212188407985e5050d06360c682b521aa01f4150418d856a435479182d505a20b8c187914d05f2455417a8e8d025e237c0708c7300da168c03e91530d2629fc230818d15422a6c2238302831b10bc0c643038816136c26f83f712fd0be615a90d51e460b5416882e3061e453417a8e8d025e237c0708c7300da44bcb73845508f2452c0d0846b097e2a4a17ad14d1e460ad486a82d505c60c3c8918e8d2b8604bc2d3820120390b8e01d88b085ab0ad486a807d0d290ad615a82c784d20c3a15ac2d5055e0ad416342d58452454c1f1912308b609ac8aa42c7858e448a168d14505a2454c0f383d722450b461ee9144856b0ad403e83d3040e44ec27a8a33057e28a412542c787c60f948a982b584523c8a157cf2305430fa48a9429b953207d214bc53d0e85018670c8f510a3201820f5c22706e1018614b8edb00c209c47ab4061805a3d4c14b8edb1ea209841368eff1e3e01841ca8e1880c317bc0f58f2d0a7a0a5c76d803d0e86115431d8e6d2a1615946d882690a8215147778f0f07f61c3c79c80611a1a4b0c32e86570b2a100214bcf2d08b63d5c012826f1e3d0a1614284c117e10a160bb84e917150a0604f80de84bb07340ec8ad080ab027c02a425181b21c2a111c50b03fa296a0f3c40b04464d7c0f3424d89de34b211fc5d1085210ac5be4223881614ec03e81e70446011c2d882272e1a2e5412542238a7628cc1a241e794662c2a0e5c1cb00fa079c11384748397116c0e541f588ea079e133826d02d1072e03e87c8838b14bc2314107a16a3f6a082c105020e1c320d5c1570355064e0e3818529d60a820c5c50b0aa651ea0c1ca4101de2ab20bec307122d05e64de82ff145505963be82a726b5058eb1d85ce8293219404a4139a3520f547b140f99e7a0f548c240a5a7324f2c99c40999ab218b401693de81031c8ca94405d80d204e2021c02501f20524021845b00fa115c02e8205115e0204821903d207e40ec2ed8b07101a1d346e38e488103116c03e804308ae0174457845b040a010c22b805d00fa0a8ca8286450d5a020402880331ae21d1c3828099072a0714142856b14061bac2dd8233175d026613791ba810309bc75e405d80fa45248a390172282149c34985db040a4524a7c9145016a1824429404384020522012c025040203e40128043001e116c267404388b60804021820305c5010e021820108b60172021c043010208041b6845b008e001c22b809915a6044a040c2010086029493e836d195203ec22d84572db62b4cb7980811222121a073c5370b01029622d82c100bb080c33440438402017422b845b008619a42bf8ad28087017422b8ad300ba115c503804703ce115c02e80610aba0cf40b280a501ce058c44580430ebd059634188c082c71ceca2d8c3280874b0c19e855d00c2079c023818b03124e3c4828d7700860614093851b052e0a4c39040e789ca139c9b286c9035e08c414e942c80bb029422b845b040619a41d3805d26ca4d7c57584c517f501761d38dad152211dc23c86c90da2017450d40a581f6115c22d820301ce058c90e80a482c71574030845b0cd25b6c93e80fb03ce0da4961833d1a761d7a073d6db24fa5bcc33483a715d62fcc36c84c3242a2fea04ccd9126ca2a42012c0f90132116c0739043004a09ac8054025804a039c81f845b208618fc03e904108ae40ec2ed822502c63bba073c0e702ca18fc11381c508ae089470c8eb51d76176c0b1416581ce116c012816d05c605920b6c11d1d79059622d80e7038a3af2073c45b004a059403e80e682cb00948dc822507d23d4a073d1bb04d6441204cc0f90132116c8db409981ce02620b1c2f91985039e03e822526d5)) (q (ReplayFast.packedGroup 6 0x2be17c80af14c900d6097803485ef01b48cb4289a7e60a1a02ac0552a55079e158800e818f02ec98b81d680c301640e0806103ce031a13cc27102d1002600480171cf900261cb8e7b0a560bdc73a83751ce209e472683e91c1e0114007828908b614f46a58169010611541b695191ce639dc42c87450656151423585c90eae482c633834f246e0d242f185df001202c4a70428987d2383c73f826f05110e5e17b8e7506ea07047384279843e09e217bc3751ce2079c17b437586ea0f8c1148e7c86eb0f947074289844a0b4213cc3e91c1d086e0278051051100de0a78a3300764a2c01b83e908b600dc13c814f043600ec51981292db60e641cf828705da2e7c7fa42ed87a6462201bc279029e086c01b839706ea053c519803b08b63da409481df006651141768f40872f053c519803b251500de0a7803b14664a2c0a7803706eb0e7cb6d4037829e00dc176c3992db500de391814f08b6086c01d83d11e9e3cdc01b84571e8d09e60a7803b14660bb40a78a330881086e519803b161210ea0a7c09300fa053c10d803b04f23c9c1438341072a2c241b3cc3d07a23d221a0c44105db1adc70b42878e46077c1e991aa84f301f4102808084375b6c04988291162053c0f1821b2476116c0238f2700da03d4280850308860f7c0488413113a2d9210dc07d03c6128c830927907e20e2c1bf915d07d23ca20a7c4e91052024c0a7830d0436078cb6d84a307ea02fc0b983968437086c049803b00fa4a2a10dc14f1052115c274830d27c60e5a0a7c09300fa078c4148129043648ec22b845b008e13a407a851d0a024aa4251814f07621b1c16880bf04f20d9c025904484f312a41cb421b812600ec414821b09d22f3210dc07d21b9053e5638da91799045e12c828681275b7c0f1814f022e005c42f96db08662004414821b2476011c5d983c109d24aa428186c70d9653a41768093194608b210dc4e903c6053c08b885f23925b6c219880110524aa4365821b081209e4458893d00b1086e95486c703c6472433c927d029e20041ba8c6309fe142c96684af08a6258a040c21b010109e600b82792a3a0d042d5875886cb24249458365190d06062ba86290cd503b6076818087fb02b40ab815502cd0ba616982e887f7089442143f9885a120c30d8471034e08821e4c6bf10cd0d1621c84488677005c30886f725665adc331867b0cfa0cc2196c32d0c2201f4356432d8c221bdc20a86a886371dfc33b8db3042a0c6a173c017217d0a064bc89ee824f03ec09341cd839a0a020cec19d12f50afe06e8ccc84bb01f411641bd83b20972006c30b0019061e0de818684f3119c37742778d363162047c21f011d051e31b8146807315d401c42558b5629b210dc52d0435094e20d842708c90886216833b119902ee43f880f07f602ea00dcac9031d005e03e801b002e1f220b2cf2f22f22c34812401b802e072c00d85ad0a7201f42c583c9025a005c34f923d035e25cc2748a4f0452016200dd273025a4f7429c85b10b1e005c9f4822705ce09e403e921b07fa28cc6a2801b08a250b40ff8013003a0d141f78164803701f4096921b24e60ff46ac40178036005c129921b025a088400d801704a6142c03e825503c61d7212ac01b002e56740cb946d053d088600d801704a617cc285959d00fa04b451993df19de081a00bc221040604b4110801f003601f44c18a33002e5b4c00f8c430ab649b2110c0d900fa006c0cb845108c1006e519807d025a09dc6ac832d057e118c113801b03fa08840f3853b0c625834271891c844304b403e82771ab20afc0f0832d08c60884113801b243649b412a946b072e56fc1378650803704b413b832d00fa3564231822707f20cb40fe801a88c717bc9cf855b0a12006a15fc12d00fa09dc6ac82bf0bde4c9c9cf42bf857e01f456042bf80fa04b442f832d052a09dc6ac9449044e0afc90d83f98cf65c3a15fc07d04520afc23183830dde10cc1fc874100320162231c07d073b418c02c432d80fa04b413b8206853f1174118846084ef01f404c807d19de0cb45bc8553053e06bc9939360805310b401496b2825b1a3409641eb92ba4484320412d94662c2c231807d0a7228cc5858439073a11b40de86a3045204b491d888704ee0c02096c46d146610e4585802d025a07ac8c6968288db0e749394277829a09da1ceca3308722c2c016853900fa58b41138229073a486c681846d2476072c22a8195110e4674736814d1f0111b629c802d00fa58b45198439073a28ea232c4291371118e03e82270c611146016820688930894030440f8cf2103a221c3df0d890fee0ec89b6854339541fd400d801a0a82059c00d016510c60068882883300342864415801a1992209c00d211d051e00681468073003401c440f801a1762201c00d0c3d10060068dc887f700342c643f7801a37921f9c00d11d90fbe006869887bf003439543db801a15f21ebc00d19e50f3e0068872879300345ba43c3801a25aa1e0c00d18c10eee00688e0876b00345bf43b3801a24121d8c00d1aed0e8e0068a88873b00344c34379801a22f21bbc00d0cc10dce00693b086e30034915436f801a26321b4c00d14090d9e006876482b700340ad4355801a15ca00dc00d00350cc60068c0a864300341fd431b801a326a18ac00d170d0c4e00689dc861300344b64303801a) (q (ReplayFast.packedGroup 6 0xd60098837004e005c945820520c20904a3684e9264e06b4018845906da0ef428482f324f2012cb369683208a04bc16b403188be41cc49489948023009c308801309d2025437c85e9040a4c9c0d68017106e1854307935f28da136c1cc8455242a00441128e5507e60a82008c4550732116c1028017002200c47b08b09109623fc01189eb05cd00c61f481df1c3a3d6476f8f3d0a3e0f44ae780cd1e92212c47f83b900ee008c4f582910b063c044498ef2802311541cc845b04ea005c1b6801100620fa476e8ed90ae208047674031840a17f47f48fcf1c7a149469b401188aa0e64102801706da185401880111e823d740d08e20802309d40088ea91d7e11042b888ff0522392a008c12f006a00443f291be806b0bb4130884b11fe1a14854403187320db41f4827503be00c470d8e1507a215c470b8e0b28ce0fca018c40b0062033c79d832f07a23cdc42588ff00ee008c4f582911dfa598c01a40cf806204bc28f827518a2151438a871d241647ec3fb83d1069a50c46ae9699030610444c94095804e004c00b935f09b6003c004809508b60e6422a816906ba033c1f486591e21033e013809508b6005ca368d9b059a089414d40958026005c41b870907f60162009c6f90026025400b80cf00b2299c112884313bd033e0138095002e0b34afc86f9247a06bc009860f0c2a4d7c21983130c2213a452790630fd248944b992e50d421bba04ac013004e185430884e926be1be4a36845b2432115491e81ad242a02548318009001e05a40978a2f097629da04ac017038210cc04a83f105120d041a4839500aa0d9a04ac01709a201541f483492229004e01386150c2217f427486f928da01f410282cd019e48646a58455247a0b0c0098015243a06b413b921515aa025426883e9238205d433740958586487404a40cf804e081403e860f0c2a4d7c21983130c2217f4274946d058608040ac80dd044a087406d9429076a0d9404ac06f276e025425d8b3717da27ec5ef8a77126e033a0acc0270c2213a4100946d058601f4102935f0866185430786f9263e210c150830907e22824428928b20e6117a0abd68320de015c7f841538716439204acaeb15c604fc5174027802e1be4352867b0cfa009c198820c804f1be491e81b1035e4d7c0a9842f0d4a19ec33e86ad059a529495988f309d251b4112821d02ae009c8eb81c102b20fc410389bb11020a7a013c6f9247a06c40d781ad26be4acc23e835f06c2009c1f883bb012a47e41a1928a82af08040ab815d08fa0d8452a81fe82bb4b940acc409077e09f4494846082af13fc319855d12c609f420441538df21a9433d867d11e613a49af946d08660ee4120835523ae07041cc833d07ee0eec0a9820103fa293c1d7933282a7366c83988c882130c4ca6541058daa0fa40f540f399ea3f1a026c2350fda0132075c26320f902e600486c321d501fe05c802917ea01fc53f814f0299034e10d83748157027c9f28c6f015202ac019850481732cfc5d78a0300de0a8c42d87910e4a01fc53f882915da107c44c407f80fe0ac45d7407f817201fc5cb40b98172034c15e8b77175e00a45fa86fb041e4b64576407f80de2cfc2dd80d3175e1bcc05c807d00522fd450182c500fe2bb49758305081608ca03fc06f14062ebc59f93a70172034c15e8b770212216c3c481d3062202b40d4807f0b76496c37989490e32055403381670b122492069c0b902522fec16180d309162f9c0148bf502fe2fbc501806f175e216c3c4925b0f221c9418881d30c6e4e1c013834718fa2f7465d8b3f015a08d40f7882d01d604ac0d4815302b22bb40f08401291d03ae501841f0f7102e6501806f175e216c3c787ff0f12496c379831101a6074c4a4800900ce04ac05c8aed167e16ec05693a7035201fc1fe858928a102e60758a0303a6034c004812f02560c1405c40eb9406074c0698009025e04ac05c82c500ce01bc5d7885b0f1e1ffc3c4925b0de60c444a48b3f0b7602b49d394510b4a06a4104807f02ce51ac0ae8bee8173280c0378baf10b61e440148bf5172e4ff405c8aed26ca2cfc205857a81a7034c501806f175e1bcc20f832481a72ebc0378b3f0b76280c42d878924b61fb43c68773274e1bcc18b81d31292107c43396750a3e151c2c480d30c7606ec079881c81a701bc5018b3f274e074c2dd841f2cea162442d878924b61fb443385470a3e02b43c88725018601ec0f7878b0f1a1bcc032806700522fd44a48bfb04ca033c5bb943117ce1d4c3a8817f28521c3408284fd17de08e4075815d087a034a014cbaf02be29fc501806f08420a8c1558029026a148c59f402982be01bc501842d09b6055c08a8029015a2cfa0abca0300de54d40f786ff167d02e639c8157017206aa0afc43b02be136c667443b89b62f146674421967e01bc3788a03085a076c2dd80ad175e31bc1f49674834f1874216945904421f740d3954c864b0754192878d0e6635bcb5e441b89262a0a20acc81098d103e2158427143d10164dd844a87eb1014948831287bf0a8cb1543cf879e0f7a1f1c4230842269212ac25514e10f7e97f932906050f4e12f8000801711ac32f8495001653ec3e543c182b603f42074175813e05d21cbcc7b05a10dd605580c4869f0ebc4b783d321f90d260048395001d0cae520882915590be677382611d9d) (ReplayFast.packedGroup 6 0x2c8a081c0e500222c7403a882909822aaa072c0e506762c8a072c0e500222c8c26293dd1555039625f8b1c814712fc5b0401d802204b49ae4015802a00741098a16814301d4414812080eb138403a811b016e03943768a410922540408887dd0fb62c4439987b701422ab40c1813b03864d140818b29164a18dc597882f164e23449c340a1802204b4185844b040219d402a93410432028405183c281cb2cc403ac07501ca04862608aba81cb046c00880e480eb046c008807501cb112c0728201066a32d40c3882d058501d608d80750982289a08dc423016d025605b84bf16662d7c04a84bf166602dc5af842d00ea29342418b4d023620c4073c4c1157902de05b84c11355032e246886c816f273c4e082b303ba12fc4e889cd09b604b43678ddf00aa0c2c4e1878d0142028c33a9341102610c42fe949f138d017652684c5144d00be19c853701ce0e7c1cd8205005e15fc101805d2392053401296db016e0b3c2e083710a220dca02ec0e70afe080c0168205073e0ce402e80b7078a293ca95842d045e2a7a05bc0e7073e00bc10282251466032a045c955004900be10280e714660e6c017802d040608b412591d9008e036409091c901160ec412980b6824314dc073839b005e080c519822d040a00b412591d902420e7c10b817104260dcc9c4417184261b74125833912520b9402e412181b2011c209825323f100be022820501ce28cc1cf802d0406087c8ec824b0ac61ab4017930311be25c40b896db070900be06c802f288d042e02396db1b21039e01680e7040a325c79381f30216080ca7a86712a6a18b40df812128264f7c0ba81c1080d042e102806f1e4e05340f381eb0316298c37980af037a092c17783230f1a1dcc0f9823901ce0ce4085824d03ad042e085809914ea2944153937a83d73c9c2d741e781ce3c9c102814d053e003a0c5c1350ccd039e1028f270496089c0f98ddb01ce062c08f830703ce07ac1a8800e83d73c9c2d783390722075a0f3c06f0b5601fa0ebc1c100b9062e2a787010315045600480b900de01fc59a8d870d2e47fc17787fd100a204c3c98285175a298cb628ba48173003c05c837f1e160f54879405d83d618c201cc57f040a00b464b884f0ac2096c01c80990efe1b8c08a81d703ce08d42478427001e09a4b3082b100ba16ec4e04235846a0ac42f0828104d63b1a11ac00f001212240348a0e83cf08d460d8bc90912079a11ac48f001e09a4158805d13e104562778115153a2a3c5368aa5090208d208ac4ef015e04545508a6b148e0bfc2bd4115815e04545268a41148a0bfc2408634822b075c9f68d07100a178408a879305fe4b7a14fc57f040a00b464b8561054e096c01c809900fe0a7c15884bf14f10a7e03789e9164a2ea42f08d0680bf15fc101825b0ce2017c5ff429b87de4aa442f91df143108fe11f8b70805f00bc1c3424f838a07b20f0c22d049e00bc63b408f83c2087c047851127e9095e9f1913704ae132a148c12d0d5909f6255838484f3471c69b919a84ef1a4c7b28f410cda3882129d2c909a909061899596837310e464340d78372035c2094117822e495211ac2ff2c8d06b607a841283530aec52d415d86da0574414853d048208d494281a9291a19ca0aec24106da08d40d6801704ee17f429e814d239a4bd441496db0546057446f821f04a63e4c15f948c84a727dc1fa907482bb0574132838f1e36094a132c301072a09b471a415d817609940ae826d1fb505761b6815d2c920e443274277848208d436042659d724ad41294241846a06b412080b4835b08140d6424184820b440c6839507023c84896801700da453c1ea913884830b4411a836d029a08140c6839527e6136211bd13122520f5478e423586da053c1b68339298610e4021423385a20e540c6421b87921802107cecd04e238f2104c351064d07ae0128cfc839329a453683ad14c906ee1308e66836b4a2c0e082868363098473141af836a0daa0d6c02d0495013e282804f00a611c209cc1392389054e0048153001d06ae0218fdc8353004421c41a19c660e347e94175886e103467e416789da26220afc38d072a4a3a0aec40f185e10a451141598d7a0ad208fc35104f24462071c5930641036e5ae8b5f163e066c58a40cf84324a92057c0af1322033c26289a8819f00444d180af09822642057c0cf096a02ba067c0db015f26a406780ae81b7033c4d189a7134a1bc4072899903ae377c3c6881301b6267c26b80e301bf17f4185867481b7033c4d192db09662682067c0cf002226a44d2899927ba269c2d589bc819f00444d489a50b564f74a95899905fe1aec08f92f8815f12fc4d140958566132202ac30b0cea08642a494dd23d6101201ac3532de500c631593a1088e4bc401891eb2ace1662018c4470bf606dc25540278b563fa2009ce091c660f5471e4011a6be102ca3684e9004e184430a8013106e4c9c00b81c9035e00441518a4f2a56015405780310d3a03743f48973053a07bc36b84e1046e1c7c06f403189d2009c3088011149e0a8c99381af002e185498f93410f5a0c22008c013264e06b40138017048220dc274946d012a00440188459006a366c1129396806b009c009824128da13a437c8837002e4c9c0d6803108b218442f481af0c2a4a2c01a8023292619fc42183b701ba00ac1b7855707ad)))) (q (q (ReplayFast.packedGroup 6 0x36f200ac029065a01d4006801500622c4415d80351652051c07e91cc806b0cb403a82bb001a028400a8b2f1382076c24183f904420d1c0538b6d031e0532018c029065a01d4094800d01422cbc4e0842d03b6232c09682750c3a0aa43678b2500562ca424181a7044213ec11e80a90066013a015c6810ca64af4a73821507b60c0c015833d0a7d00a6596800d805200d415880db066e1e34409805d001a004401889ab15762af46fa8dcf155e2acc2269143156100c601480350562036c19b803100aa273c4e1841d083501560068011006a00a406d805516c237d403f4055801a00a401a82b101b60cdc3c68733084a16ac25c817916a62cf40bf8161169500c60068029006a0ac406d8031139e10443578b428063003400880350562036c0ea803113a220ec35789c48063003401a82b101b600c49b2840b023500c60068011006a0ac406d84110d5e2d12006c029006a04a401880db00d2272c02e8ab705620cdc3c887250f1a1dcc0ea8425001a025c04e809b00aa019c58980d30155019e0148035025200c44e580db0562104405b8b4080ab00a417f8055022100360148035025200c44e580db056210445a0842500ba2adc19b87910e4a1e3406088fd00ce019405480b7058602ac006888c816f00a401a81290062036c03489cb1bea2ce402e8ab705620cdc3c688132d0e2d1c6e7813f01be0442055c029006a04a401888db00d2204c3b982b105862c4c006861d021a04945ad81f71f15017601480350562036c19b87910e4a1ce4094803103aa0bf4077805d1396109404f92d111f901760148011016e004401a80ef0562036c19b878d0e660b2426289d1169a04f459f844d08222d1201ac02901ce00d40188a470022017201ac0e7006a032c07281cf015503960088abd25c22aa40cd816301c902ae07380350022566c06584c50022239c4e880db0de60acc18f878d102602ac25d88f516aa05fc5a640cb802200a455d80b7898a2d8201ac029006a01a65ac80a1012900d607380bb025a00a406d82b300d2032c05b80950992120c0768121006a036c01480b709821044558412189822aba076c0db156623540554035a6da0d4c01a92b308aa11646bd83a48197039c03482b30176036c4e588db156e02ae42d87910e4a1bcc21280ab02aa216c3c887250e720bf43798425013e03b40554069856602ec01480db0de60db42b381212aea1e443f080cb139610ac10d85fd00d2044404f8345052104864d58243156d039e41480e6822302545ad40e78052036c27080af149600c4523801102422932034c1d908560442018c075012900a603484bf006201a425a8103029600a44e88a4d056221a2018c06909b604b4018817d01ce12fc55e40e7898201a2018c0690676040a014c06909b604b401880e7155e130c01484b7033d039e0188069096a12fc03f406981ce01a40b989ca80d3039c06d85ab006207642128069025a10e417f96ab228e1aec11283ff103e09c40d5406981ce1314018806927ba2aba034c0e706764f74b6f805d00d2036c26284250de60ac425c8325156a12240bf8ab281cf00c419d80db01ce27445ad807f03b24b7cb6f842b0f222934392806927ca4f7455e40e785de0cb45ad93dd05de0cb4acd403181ce0cb409d817500622d6c9ee959b02e100c601881750276039c19682ff026e4f740b8413789722d3a018c17502760764073832d1466036c0a8813727ba291c5ad803105620bfc2d58b4721ae0af45898c0127f603920a8c17501b604ec0ec80e7065a566c96f878f0ffe05c45ad84c502a105d6073832d020605d460084bf09662d520bac17501ce0cb4081857f0c5a0af4a24866b0bba0db48ef91f9067e4d6cacd80ff079505d6073832d020615fc15182b114be15e4aad92890c1a05d431694490efe17740c38a4d0986477c51383b3080206520c3d27d26c601aa0bac2b1054a039c1968a3d163204dc2618aa8827704ec4e580e7065a05d20b9d3dd02e504ee37d80e7065a274426292d91355039e20c813b02060c1425f80e682eb12fc4e8413b85de10641b6863b02764f740b889d102e713144d5417181b61bccb53878f0ffe05c455e86b52d622ac20b8c0db0de65a9c3c88725098a0734b588b4482c72af425c8ab5226e2c5a09dc2ef01b62d6c4e588db0b56076421281632cf61aec2da85b704f60ffa06dc0db16be0cec06d8b5f00222d5c09d830b09822ae209dc0db16be00445ab8075027631cc55c413b96ba036c5af801116ae273421180db16be00445ab82b305fa04b425b93f916a2120c9a08d611691036e2628ab90276036c52493dd16ba4ecc3c688131b9e2d240bf84b916a104ee25f8b5681b71a3c06d8b15057604ec04a885f16ad04ee06d8b1510c205c206dc13b16ba0ab4347809516ae20a455c95250f1a1dcc13a80db097a2d44345817302fe2d249bd823905d105c64148ab909862d5a09dc137098a2ae2088c5670c060acc10d410381ca12fc59982f1097e2ccc2608abd16be025496787910fc2044403f81370afe2934081862b09662d549da94d70a2a0d643438320822312fc59992cf0f221f845af84c1157a02548ab81371499028e2618aac812b0254051410393a22d3424296b281cb0394590810302222aac4148a3f16462c7c4df8b1b056e0486212811b8b5605e2088c103098a) (q (ReplayFast.packedGroup 6 0x87ca3593d90709013e00b8019045a03f40354049802e520c14980d900320794ab28d9105be11640e39363243a565c190872915a616143b49062807b006402f9683007324c44d691268053006400dc24b005a010c004816904da43240c6838d26b5006601e8019032e0cca00cc019007a081401483a529220af415d801b01ba520c22c92cd172a0c1490e967d09aa0bcc37e819c803701a400b8019040a14fc024803d0032081401483a529220aec6c89685044a0db410096830146324c00b966d03da1d143ab821d057a0a3406c89b113d6006c1868193058a0b6c271804f033a018c0ab946725364a62014c019043a00f41128c93002e0814b3681ed057603644d882a301d20bbc11c80290bfa03742f7948308b209cca8582c5060a12b43b580390f1a01fc4358a8b15a100a60348019043a0af41008205007a089407482390052012618392aa8053324c00b966d03da1d2c3ce87450eae0a8c177830d058a00e403f94150146013c014815714e62ec48c1402980521e343b582730c06280404f8aea80731d143ab8167125a0f9c04d401b861a09246c886fd03ca067412086da8033006c01c803d002e087400c8a5b2712376c162836d005a5a0c1128048803300641b6801b002e00b4b4180928033006c01c803d01b2376ca3f802d002e0894182805904d6006461a810110be10e200dc039007a081c111801b074a0ea4962809501ba1d545ca8293052a59f422c847b04a20bcc37e409580360db4b4180170127089410e8049058a4aaa024c04904d6460c79a8bb120e1006e01e801b0072081c22c8ad30dde5a0ca4182c501b2189400b822500920154831401b807a017c01c80172d06006c9c482c505b224f411280488037017c00b853f040e00f401c8225043a006c07d839c80375a0c00b801b0022217c1869063058a012200dc29503f65a0c01e801701b24aac1628559060e012437e90630b2a006a02fc65104d60024007839502a5012682b90e717623c2201cc04905de00e40cb802d08b900e62bf8017005a358c10185612a6a017c04c927f0072031c14f806f0012003c2f09683001a402486d837b21c1012601e801701b2081c33482230eaa18940fd8099044a0124040c66901c6116490e88228093005cb368c9303da1d2c3ce80810091013e70980951d3d0126a0a8030807b089404e9173013a025c102821d009e0ea41d2804901ba00f45ca92cd0e8617bca8595f9048e0de404985c50151024e37e84e306b606ba027c097040a089c02780932d05013e04e804f22e5026e0b3892d19ee3054497404f813a03741138097040a080401e8b9501361d0c05480ab00fe01bc36991cd087e59b40f6874524164b3410e82a305de00342e283eb016e0b1418280a1009d02de06e9487061a20b400f92d915222b548ac40ab870659f437740a9851e294c16e8677061a113c93b409b812e0a348e6809d044e081402480dd007a4b3410e82a30bde542c17786fd116a0c3400682c5048e013c04d806f00fe02868b385ab11f22e4a04dc3830dde138c1bb403d812e080404e821d040a17bc113863b057a1974ace8cf9032e396c691801f058a211c94b8ad50dde5a0c112843f2cda07b43a287570dde028c0b2803d19ee419c8358e510be241ba04bc225044e025c1b696830141025e04e821d005a1144024814d0bde542c177809722e657e40fd824723f20e741c186ef0f8a51c4b6c409788a20124016814d0bde02a404b809b1ab21bec0c0898e812f25941f28096813701bc53180af049a026a054c3830dde4b943e289851a4605240a340a39e62384c02b8eea8143016413482d6812f025c0048e9b026238ba04ec225013a5a0c050409d813a0284102807d0125028604e80a1040a03cc0518057040240ac1388f7081470274079843f00fa358c0f6874523f6028410080a304e23cd481580511baa09d40cb9177043a0cbc066876f20e1028e10080f3087e01f46b181ed0e8a02844b381f91ee247ec02885471baa09d40cb8fc3043a16fc7c140a19c5e09c4750409d86a2005c0b4811f04e20bd41f38f1881030e0c10389090f8a020204dc57b0019025e9359664812b33dc7284093981a0e3493c407584e230da000c0010c7e427a01ecfc922fe40a401e8db080d7520c604875480d30c149554067a13e3bec5868ff880bb024c0dc4055829e00c2027ced71f922ec47c1404384ce0b1a01ac71725a500c621c8b0b008500ae18782611fed00a618e94770a61005620582d4801b003401a8b31002a0044599860300562cbc37389c10052290427081d31a4a00c201ac00d002a00445998035098a2ab201ad3dd002900c60188b28805700340748029002a00445998183082a00aa018c17f005712e45954029801a0054094832b002213145994015801a00a400a8031012a0c2c01540318052003400a833b1666040c18280a2802b00a425f800d00522ccc1968075002a03ec015c4c115590056014800d16660cb403a801503222ab200ac00d002a00a4599832d014201d459789c1085a076c09684b70d5a4d0459585fd2aa25b5c59483df03e900560068b33002a025c014832d00ea003409686ad0bfa1854307934100562c4415d811900d60a7416f936280570034014832d014201d459789c1085a076c09682750c3a0aa4018962b164a00ac59440318ace) (ReplayFast.packedGroup 6 0xb84109831b0fe2042400d403f8032002c22d91cb002e013ca2a874b0e5e3c6c10084550c22016c13a803f0099016e00c959d05860324094815d01e23de402b8e38809f0064005845b23961154017822701ba0a5c0278207251249bc02d805f00c6062c03481fb00c2521c18680c902ee022c13480f1222a3c54396874928c1022e017806b9dc20fa47f44069809e0064017800b08b6037402d805f00c6062c22a8297251249bc67c959d003e0182031c00904d238ea030c02f040e24d44c18305277d017e00782691fc5016e00c800b08b6089c10e804f052e00bc06e962d2512081c22a89350c760bbc8e5852528aa1d1c382805b03fa1dfc00680e30dc6017c35580610012534c1348ad300da38f41b68ec31c690186a2a87470e0a1d2c3e8802f040e07bc31d818b072a02bc2b2849d0ade02b42a183e303320954b51405f801e09a476f83e91fc9016e00c845b239651543a387050e8a1d5c2928cf92b3a0b1400f805b0d56017ca1694d280bf0e542b2854103fd016e00782691f0a3b7c67b8fe4809f002c00c82970bde1154736853d08b618ec10e8227005e080415e8cf92b3a396c89b8cdd058a007c42384030212575c14391cb0a4a51543a287470eae1c1400d86ab009e38547548cf71ca5006e1a5866d01f2464a005c01b003200bc005807d0402016c034807d005e00dc074803d00c200e476683e91c4500e6017807d038a0a8c69b811d206a3bd4826806d07c200e202dc019005e002c00d8201006e115c02f827500fa09bc168818d05c61d148fd9431203640642ed805a80bf0064017803700fa44dc52d93890a2217dc02f806300d33d9c1f491c680c700f403093c1077d018603e8061023a3bd482683d5207101867668e2307aa3aca01ec07d005e41247b18ec7238a04e402b803d00da1c4202fc26f05a200cc017818d0a06175c01b807d049e016c80d876700ad016e3a387050e921fe41f68b070d26407a01bc6c1061e1364168818d04e208cc02b90208037002c10082ef003200bc03e81c5054608e401b801b01d2011c06c84571232040456b89b1095a487413a828d057a03840c48305030a51fc05380b30a16175c2888503128a06bc37186fd26ca102c02d82730eda1dac39287870f1a0c7c4f681c903a6031406183e904f1016e03e802f24760db41dc81b500fa013431f804f00b61fdc3f9874d0ff2530413b8b0680b7227c3558e46809f01f408e866d1dda40cc1ea902c809b0d2c6e3874523f650c4823903707aa3bca01cc16d2085006e00594f500fa006401791cb049e1d148fd821d040200e400d9456807b41248db84971d8d00e600594f504ea01f400c802f2396093c3a387050e8a47ec10e820104e2118441582c5007a013401c8bb11ed63e1408e8e26809b09c41078f7d07da3f9201bc00b0576565400c804f1052013405f810b226e15a401b404f80160aecaca80190672013402380d9017e0ec421a808a809b002c15d94f4803709d400c802f058a091c124801a80930fa47be403d9dc23e1c5d88fe8807300f49ba401b80363d9c8e38bb120ed006e0fc801b00722ec416594311fe500f6a188ece80734dd4a188ef48037083ca18904c8017006401782070016092c00e801708ae0364116825700364ef414d83848037003400c824b008e00740178669002e115c9958971011e031c00d81130071006e006942d243a00e2005c019005e081c113803d0446002c00d81e310be1d7200dc019044e00f422b802f00164c5c93e89110cd204143af400b803200bc1038227007a011c334845701b20bbc48c810103f60a4c90e80e107660c140c2947f011a02cc2eb89450b0e1b8c37e84db26ca102c00d836d001609ac1a7400b809206cc0e2804d001600cc6e387450e961d1c905871b0e0a0c641f48f42801700247558ec10c8e1514005404d8daa3b34336919a803700f40248457005e081c2c3800d0cd201341358009022a02e431f801a809b00f40248457005e081c2c3800d03de19a4388906300fe006c0d19119022a1a4431e80b08093003c1358138807b047c1a8820902d233f413883e11e3100e605284d7034a545a014c5bb0099006e0378a010af62eb200cc01b040a080401c8029007a09bc00c87552d06010200cc03d04de006c01480d900720814100807d00320aec02d968304ba01040279482808345f48c08ea1023a40aa01ec0390036081410080192d061dd2014c039003608141008019005100e600d807d040a00641b695bf02ce0e0c377826f04da19442f7803901b2520c3aa81a913d60a3415e805b04ba0b7c9b182e12cfa19dc01e80cf011e1bf201ecd912d0a10e427181c680731bbc1c180391f8a3f1c1ca8e2e80730db41e68d8d034100a6b41877504da3dc47e380571c5d006e0148019003600e43aa8019002e006c06c845105f608b40fd80ff00d500e600c801b01b200a400b932b00720104646874b007a080c0f0805f043e099c1378f1907ce4462014c029003201243aa8061005201243aa803c809300a400c8049005a018610180390082005c6b1932b03da1d2c02f826704de00248079119275e34d41f3812920e6018202fc79d0e360b44a6f838b20424fac86c4049805200f400b9483040e07ec0fe80d90032012442f9565045a013e22c93e3289e4a2a024c02929060064024927d009e))) (q (ReplayFast.packedGroup 6 0x441128001040a0804002801188b6000c7f7909300260e54005c0570006002c136810e8017000c01540058002116c00d800108aa0804102807d0006001400e801f0032004400a802700165184011ce0904c23832005c5250e8a1d1c905870504fe15ac00585cb0732008a013c0031c6e098473240158006547a008c201000a0064102801f003a472c00d8001000600546d8863b002100660018e411c49004622a853d1366004430b83a30bd606dca6682d2802b001400d806f00064a149718015141610e401140058036000410082050032009422a807d0006009c01481070732087403e800320a600c4130812f2172400406680048063472c0018f971dc23f847f48f7b1f9a01ec2f380d10a5648b2014c0030052098478183e12185009e8e5807d0006149408e945505f21d143a5874724161c6c382831900620e6401383e1200500c60018f7304c23fea014cee107c23fa2013c0031ffa09847ba4019840a080400d802500de0bbc000807d054600c40148019002201fc373800d0b7600dc20585d3100a1e4ca3b8a63025e009a01bd70d002214f4b9283a2803300a401882050402006c012806f05de0a8c001800d0b7600641269649025e233c1f08ee0805300c410282010036009403791cb05de000422a82a300060474a2a82f90e8a1d2c38d800d062e00a492d87610f1251dc53189e9025e04cc09580ad00ca3ddc03c822a80630814100801b004a01bc177800108aa17f4151800302520b0415d928525c6005405d89110dea00342dd803110ea0a0c183803721c22d8c5d38ad1185a2e1201bd64909ba0eac11f40318b760a8c292811d28ea50ac56884c117510096001952700ae3ffa00dc01b040a000422d801d003e0e3c011807d06fa002c03683408047000c0d88e34803f000c0a0401d800606ec71c401b80020db422d820500fa000c00d952707220dfc083883f05ee0a2200dc00108b6081403e800307260e5443c82e707d213440368366803310e408340158022229c954401380060b44136825f1c51002e0018e3104c2397a002d1cb00fa000c02880570a0e34d4829871509e61dbc4744001801608041028003000a00041128397031a458cadf8056800301f410280050402004c00a96830006000200ac00306da2d941c1865102ce24b421983d504c60fc485683951cc1000602082630002019a009c07d00062a5c54095c507ce548c0b38057208d00160058201040a000c0028225072e004c0c64005801601f410282010006001415783970027458c08e8f448017000c13783d2800b0bbc10282010016115c023833900fa000c10e80130032006c0c48015003e226c15e93dd086a00c40028245049e00743a2920b067200c41cc836d086a0fac22b804700fa000c07b80b30e7a049c0258037004a2e643028da0803f102c10282010016115c023807d00060b0c13a9429003e48f436489bb07860da403b806d004600dc0198025049e077c5cc8da10e8a0fa40298c5e806f000c5ce83e907410096001807500fa00e408e8af28047000c0e28a971502379ca60874523f60fa49ce9046803f003403e82a3003a0a2c05286272a2d00760018a8107d232ba00ac00b08ae0ce4012936512aa2c2c6188d47074e0d5c00a82bd0166049a00ac00b08ae4eac00a8603007a470a00ac0151365006e56b820502020b4c06a86d1246a26ea00cc07d06160834959892907860b0a009c2050402004c1838003162e002c07d8145008e0ce402a801907320e1495486c705a605bc06b401989ce0e12009c00b01f60c3403e94a50022050c0a28047067203d402a8013086a1cf41cc815b0d8a02440d64013867200944aa81d10781002e001807500fa51940f894bb03f2098c7b68ed100ae52f4a5f806d07aa3e42001c0190016006c22d84550a7a004c0018229005e010c004800f02d2188c019818b04da14ac0f6818d21a21d2c3f280cd0e5e432c078808302ee433c46f83c72199000e00c800b003614f40228003051a0af415d948d002208640f28a348007006c00c800b002614f422d8cf92b3a007416186570c76007c16282010bde08a4022802f043e21dc1e786d30a82157c041802304da00dc0018fe907ba3f6a001c26d0a4a00fc2b685650fde000c01987571c7a0844713403f871e099201bc3011ef23f8c71c839300ad008e168818d016a417200ec53d0582087c0b5401b8032002c022802f0026006c125820701b2115c00e802303f60a4c47584010f060214044823103c609f2011c24b0032002c50c89690bee087c20b82eb24fa08c200dc0130032002c0178201007600da009c2250017002c00c801708b6013c021801302d2188c13683e91e0d004e027800b0032005c22d802f00260634136806a8027002c00c853d009e006c01f948d057a33e4ace8b03226e008c00c853d291a195c32e863b0a4a17bc00b845b239651543a387050d5608b49b1859b0e1e042418a8541046e15941368395002500fe00d804f0032002c22d8195008611540088611017600fc15d921d0516496426b9517171e1e3c091800c807f002c308801b0032013c00b845b2b3a0b0c0648129040200fc168826d1c7a0fa4704403fa39651543a5872f023a00fc13680f102f63ba201fc0491d9d006e00580190a7a013c2f78017045a00fca46863b0e1e197415e8cf9226e) (q (ReplayFast.packedGroup 5 0x5c0028003044a004401695bd04b20062003c0050002003c00b800705a2099c0044007800e003412f82590e6d00360198561040e371c3a2920b0e961c6c29287470e0a0c643a4877900260034001801504ce191c09a96e321124254845947507b215eca16827505710056001851920f5003e00b800100060894007800904b2374a007c001000a0894007825900b1003e00080050ac2081c009800f002e089464994550e8e1c1410e80150c76238c336856f0aca150400d92c50102082a00dc00300e201fc2d590a8802b00040028561040e004c0078017044a000c02c8015053248940fe801b10464a2a00dc5610026005c02e9062802b50b41d2893c8027000c1b68071022d0046001802102b20f9c398400f8002001411280130006016413494a31f19002e0c6826704be420a002c003005e0004002803508b6000c35e9256800b0004001800523b2116c0fa40078006003c1338259212100160008003000a00249bb825904d2116c7144005800a00040178207044a116c6e387470e0a1d2c38d8745241600cc292800303961af4010815900e60f8418c8007001603ac87a400b873201c2002c001005e081c6e387470e0a1d2c38d8745241600cc29280050026002c18c80108027096413081688023000c0e580870026004403883990c763b0c43e40118006004c47b942d00160534008839910fa02f492c401380063e3c134907c8023418c038907c8017000c43d81e9001d00160018001072a31ac1a44001840208140028001002a002c01d80128017000c005803b2125002e008803b001500561128001800a0804102807d0006000400a82d104be374a00ac07d000600540c6825f00333c0c84f83e721850056008807d0006015c00a925304be3ba41f3901e802b000c3ba825f1ff1004600195bf071a0e5412f909c8003001403e9279040a0014000807d18190006102800500fa324cb3681ed0e961e74194820500fa001410080010022005402b80a307d240a200ad66d02ce24b4a608745002a00641f38e9c803300643de800307123974722854707aa3a5422c8e99065e179c2228c67093e513c728401987ce3a6a00ad66d06da24b4a60874523f61d5c377838302ce005400c838b204e0144001909f0f7a324c1ea916507e211648ba8d392822111403b8469093e0d8a00cd521125900560018395071a427481294310476087404d401180fa000c008801500320f9c011401980061482008c0110032324c03e966d000607b43a5871b0036014408e8d1d1602513200dcc9303da1d2c3ce800323a2507c57f401980060e2c1ca944c8023000ca93815f004900160008201040a) (ReplayFast.packedGroup 0 0x10006001c00291d9005a002a002c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36174 : (runProg 6 (evenMask 217) (s36174,get4 s36174 0) p36174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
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
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h46 h68 h82 h84 h86 h88 h90 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s36174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,Z7329,(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4866 u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2024,(R Z5825 u120 120),Z2024,Z2024⟩,⟨(R u26 Z2972 26),Z6707,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4078 u96 96),(R Z7573 u108 108),(R u1 Z213 1)⟩,⟨Z1361,Z5031,Z1361,Z1361⟩,⟨Z2247,Z6054,Z2247,Z2247⟩,⟨(R u127 Z3154 127),(R Z6829 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4464,Z7667,(R Z506 u90 90)⟩,⟨Z1516,Z5185,Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z6288,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R Z6966 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z692,Z4714,Z7767,Z692⟩,⟨Z1828,(R Z5650 u120 120),Z1828,Z1828⟩,⟨(R Z2694 u120 120),(R Z6551 u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3594,Z7071,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,Z7352,(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4900 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u38 Z2044 38),(R Z5860 u120 120),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3031 63),(R Z6729 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4130 u87 87),Z7596,(R u86 Z281 86)⟩,⟨Z1393,Z5053,Z1393,Z1393⟩,⟨(R u46 Z2300 46),Z6079,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3216,(R Z6847 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z555 79),(R Z4530 u96 96),(R Z7692 u108 108),(R u79 Z555 79)⟩,⟨Z1629,(R Z5452 u87 87),Z1629,Z1629⟩,⟨(R u49 Z2543 49),Z6411,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3394,(R Z6987 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z731 15),(R Z4746 u72 72),Z7801,(R u15 Z731 15)⟩,⟨(R Z1865 u108 108),(R Z5706 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2753,Z6596,Z2753,Z2753⟩,⟨Z3642,Z7109,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3955,Z7381,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u26 Z1245 26),(R (R Z4955 u87 87) u96 96),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R Z2105 u42 42),(R Z5966 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,(R Z6766 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R Z376 u24 24),Z4186,(R Z7626 u108 108),(R Z376 u24 24)⟩,⟨(R u84 Z1440 84),Z5125,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u46 (R u38 Z2363 38) 46),Z6110,(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨(R u63 Z3242 63),(R Z6873 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z591,(R Z4579 u120 120),Z7712,Z591⟩,⟨Z1754,(R Z5484 u87 87),Z1754,Z1754⟩,⟨Z2594,Z6452,Z2594,Z2594⟩,⟨Z3465,Z7007,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z7846 u108 108),(R u79 Z752 79)⟩,⟨Z1923,(R Z5742 u96 96),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6624,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3701,Z7130,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4030 u72 72),Z7441,(R u65 Z130 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5001,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6003 u68 68),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z3115,(R Z6810 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z449 65),(R Z4362 u87 87),Z7646,(R u65 Z449 65)⟩,⟨Z1491,Z5149,Z1491,Z1491⟩,⟨Z2479,Z6143,Z2479,Z2479⟩,⟨(R u127 Z3263 127),Z6898,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z643,Z4678,Z7741,Z643⟩,⟨Z1809,(R Z5508 u87 87),Z1809,Z1809⟩,⟨Z2647,Z6507,Z2647,Z2647⟩,⟨Z3540,(R Z7029 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z788 79),(R Z4843 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1940 38),Z5775,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2927 49),Z6663,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3762,Z7160,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3843,Z7333,(R u1 Z8 1)⟩,⟨Z1023,(R (R Z4880 u72 72) u120 120),Z1023,Z1023⟩,⟨Z2029,Z5830,Z2029,Z2029⟩,⟨(R Z2986 u42 42),(R Z6713 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),Z4098,Z7578,(R u65 Z227 65)⟩,⟨Z1366,Z5035,Z1366,Z1366⟩,⟨Z2251,Z6063,Z2251,Z2251⟩,⟨(R u127 Z3165 127),(R Z6833 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4476,Z7672,(R u15 Z518 15)⟩,⟨Z1536,Z5189,Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6311,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,Z6972,Z3323,Z3323⟩⟩,⟨⟨Z709,(R Z4722 u120 120),Z7774,Z709⟩,⟨Z1832,(R Z5657 u96 96),Z1832,Z1832⟩,⟨(R u49 Z2707 49),Z6563,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,Z7095,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,Z7360,(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4908,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2048,Z5864,Z2048,Z2048⟩,⟨(R u127 Z3049 127),(R Z6735 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4148 u96 96),Z7603,(R u15 Z302 15)⟩,⟨(R u26 Z1398 26),(R Z5089 u87 87),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2342 u110 110),(R Z6084 u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3226 u110 110),(R Z6854 u68 68),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z565,(R Z4540 u96 96),Z7697,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5458 u87 87) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z6423,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3403,Z6992,Z3403,Z3403⟩⟩,⟨⟨(R u15 Z737 15),(R Z4750 u72 72),(R Z7811 u108 108),(R u15 Z737 15)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5713 u96 96),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u38 Z2765 38),Z6603,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3649,Z7115,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z3974 u72 72),(R Z7391 u108 108),(R (R Z87 u68 68) u82 82)⟩,⟨Z1274,(R (R Z4963 u87 87) u120 120),Z1274,Z1274⟩,⟨(R u106 Z2112 106),(R Z5979 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3092,(R Z6772 u68 68),Z3092,Z3092⟩⟩,⟨⟨Z406,(R (R Z4326 u87 87) u96 96),Z7633,Z406⟩,⟨Z1455,Z5134,Z1455,Z1455⟩,⟨Z2401,Z6122,Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R Z6881 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4587,Z7717,(R (R Z613 u68 68) u108 108)⟩,⟨Z1786,(R (R Z5496 u87 87) u120 120),Z1786,Z1786⟩,⟨(R u49 Z2609 49),Z6466,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3493,(R Z7011 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z758,(R (R Z4808 u72 72) u87 87),Z758,Z758⟩,⟨(R u38 Z1928 38),(R (R Z5747 u96 96) u120 120),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2870,Z6631,Z2870,Z2870⟩,⟨Z3722,Z7135,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4038 u72 72) u120 120),Z7446,Z159⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5007 u96 96),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2189,(R (R Z6011 u68 68) u108 108),Z2189,Z2189⟩,⟨(R Z3121 u108 108),(R Z6815 u68 68),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z459,Z4422,Z7651,Z459⟩,⟨Z1496,(R Z5154 u120 120),Z1496,Z1496⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6151 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3268 63),Z6921,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4688,Z7747,(R u79 Z648 79)⟩,⟨Z1815,(R Z5604 u96 96),Z1815,Z1815⟩,⟨Z2668,Z6522,Z2668,Z2668⟩,⟨Z3564,Z7036,Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4849 u72 72) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u46 (R u38 Z1944 38) 46),Z5779,(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨(R u113 Z2940 113),Z6671,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3767,Z7170,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3858,Z7343,(R (R u1 Z18 1) u17 17)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4892 u72 72),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u38 Z2033 38),(R Z5835 u120 120),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u106 Z3003 106),(R Z6720 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z238 65),Z4106,(R Z7583 u108 108),(R u65 Z238 65)⟩,⟨Z1376,Z5045,Z1376,Z1376⟩,⟨Z2261,Z6068,Z2261,Z2261⟩,⟨(R u46 Z3185 46),(R Z6838 u68 68),(R u46 Z3185 46),(R u46 Z3185 46)⟩⟩,⟨⟨(R u15 Z530 15),Z4498,(R Z7680 u108 108),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5432 u87 87) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),Z6338,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,Z6976,Z3327,Z3327⟩⟩,⟨⟨(R Z720 u110 110),(R Z4733 u72 72),(R Z7788 u108 108),(R Z720 u110 110)⟩,⟨Z1836,(R Z5662 u96 96),Z1836,Z1836⟩,⟨(R u113 Z2732 113),Z6572,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3618,Z7099,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R Z7365 u108 108),(R u1 Z37 1)⟩,⟨Z1142,Z4915,Z1142,Z1142⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5870 u120 120),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u127 Z3057 127),(R Z6739 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4168,Z7612,(R u15 Z320 15)⟩,⟨(R u26 Z1406 26),(R Z5094 u87 87),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2347,Z6094,Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R Z6861 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z581,(R Z4550 u96 96),Z7703,Z581⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5462 u87 87) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6439,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3420,Z6998,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z744 79),(R Z4758 u72 72),Z7822,(R u79 Z744 79)⟩,⟨Z1911,(R Z5727 u96 96),Z1911,Z1911⟩,⟨(R (R Z2800 u102 102) u120 120),Z6608,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3665,Z7119,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3998 u72 72),Z7412,(R u1 Z91 1)⟩,⟨(R Z1283 u90 90),Z4981,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2119 106),(R Z5990 u68 68),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3096,(R Z6783 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z426 1),(R Z4332 u87 87),Z7637,(R u1 Z426 1)⟩,⟨Z1467,(R Z5138 u96 96),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6130,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z6888,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4630,(R Z7726 u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1791,(R (R Z5500 u87 87) u120 120),Z1791,Z1791⟩,⟨(R u113 Z2623 113),Z6482,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3500,(R Z7017 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4812 u72 72) u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u46 (R u38 Z1932 38) 46),(R (R Z5751 u96 96) u120 120),(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨(R Z2883 u24 24),Z6646,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3730,Z7144,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4062 u87 87),Z7452,(R Z165 u20 20)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z5011 u96 96),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2214,(R Z6023 u68 68),Z2214,Z2214⟩,⟨(R u63 Z3125 63),(R Z6819 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4438,Z7657,(R Z481 u42 42)⟩,⟨(R u26 Z1501 26),Z5168,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2511 49),Z6163,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),Z6926,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4696,Z7753,(R u79 Z659 79)⟩,⟨Z1820,Z5613,Z1820,Z1820⟩,⟨(R Z2673 u20 20),Z6534,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3574,Z7058,Z3574,Z3574⟩⟩,⟨⟨Z934,(R (R (R Z4856 u72 72) u96 96) u120 120),Z934,Z934⟩,⟨Z2004,(R Z5783 u120 120),Z2004,Z2004⟩,⟨(R u113 Z2952 113),(R Z6683 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3794,Z7297,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,Z7347,(R u65 Z22 65)⟩,⟨Z1069,(R Z4896 u72 72),Z1069,Z1069⟩,⟨Z2040,Z5856,Z2040,Z2040⟩,⟨Z3018,(R Z6724 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z249,Z4114,Z7588,Z249⟩,⟨Z1388,Z5049,Z1388,Z1388⟩,⟨(R Z2265 u42 42),Z6074,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3199,(R Z6842 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z544 79),Z4508,Z7687,(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5442 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6402,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3355,Z6981,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4740 u72 72) u96 96),Z7795,(R u15 Z726 15)⟩,⟨Z1845,Z5683,Z1845,Z1845⟩,⟨(R u113 Z2743 113),(R Z6583 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,Z7105,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z3895 u72 72),Z7376,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1235,Z4919,Z1235,Z1235⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z5955 u68 68),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z3068,(R (R Z6743 u68 68) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z354,Z4176,Z7620,Z354⟩,⟨(R Z1419 u20 20),(R (R Z5099 u87 87) u120 120),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u46 (R u38 Z2356 38) 46),Z6099,(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R u63 Z3237 63),(R Z6866 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z587,Z4572,(R Z7707 u108 108),Z587⟩,⟨Z1712,(R Z5469 u87 87),Z1712,Z1712⟩,⟨(R u113 Z2572 113),Z6446,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,Z7002,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4765 u72 72) u120 120),Z7830,(R u79 Z748 79)⟩,⟨(R Z1918 u102 102),(R Z5731 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z6618,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,Z7125,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4010 u72 72),(R Z7429 u108 108),(R u65 Z126 65)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z4988 u120 120),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u106 Z2172 106),(R Z5998 u68 68),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3106,(R Z6806 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z440 65),(R Z4354 u87 87),Z7642,(R u65 Z440 65)⟩,⟨Z1478,(R Z5144 u96 96),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6138,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),Z6892,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4644,(R Z7736 u108 108),(R u15 Z622 15)⟩,⟨Z1799,(R Z5504 u87 87),Z1799,Z1799⟩,⟨(R u113 Z2634 113),Z6494,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,(R Z7022 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4835 u72 72) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1936 38),Z5764,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2917 49),Z6651,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3756,(R Z7153 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4072,Z7567,(R u1 Z199 1)⟩,⟨Z1349,Z5017,Z1349,Z1349⟩,⟨(R Z2237 u108 108),Z6031,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z6824 u68 68) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z496,Z4456,(R Z7662 u108 108),Z496⟩,⟨(R u26 Z1507 26),(R Z5180 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2516 49),Z6254,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3293 127),Z6960,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z679,Z4706,(R Z7760 u108 108),Z679⟩,⟨Z1824,Z5628,Z1824,Z1824⟩,⟨Z2687,Z6543,Z2687,Z2687⟩,⟨Z3585,(R Z7063 u108 108),Z3585,Z3585⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z4862 u72 72),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2010,(R Z5787 u120 120),Z2010,Z2010⟩,⟨(R u113 Z2958 113),Z6702,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3823,Z7322,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,Z7330,(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4867 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2025,Z5826,Z2025,Z2025⟩,⟨(R u26 Z2978 26),Z6710,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z221 65),Z4082,Z7575,(R u65 Z221 65)⟩,⟨Z1362,Z5032,Z1362,Z1362⟩,⟨Z2248,Z6055,Z2248,Z2248⟩,⟨(R u127 Z3162 127),(R Z6830 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,Z4466,(R Z7668 u108 108),Z512⟩,⟨(R u26 Z1519 26),Z5186,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2527 113),Z6290,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,Z6968,Z3319,Z3319⟩⟩,⟨⟨Z702,Z4716,Z7768,Z702⟩,⟨Z1829,Z5652,Z1829,Z1829⟩,⟨Z2700,Z6558,Z2700,Z2700⟩,⟨Z3595,Z7072,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,Z7355,(R u65 Z28 65)⟩,⟨(R u86 Z1111 86),(R (R Z4901 u72 72) u120 120),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u38 Z2045 38),(R Z5861 u120 120),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3036 63),(R Z6730 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u86 Z290 86),Z4138,Z7598,(R u86 Z290 86)⟩,⟨Z1394,(R Z5054 u120 120),Z1394,Z1394⟩,⟨Z2314,Z6080,Z2314,Z2314⟩,⟨Z3221,(R Z6849 u68 68),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z556 79),(R Z4534 u96 96),Z7694,(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),(R Z5453 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2544 49),Z6414,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,Z6989,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z732 15),(R Z4747 u72 72),Z7806,(R u15 Z732 15)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5707,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2755,Z6598,Z2755,Z2755⟩,⟨Z3644,Z7110,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3959,Z7382,(R u65 Z66 65)⟩,⟨Z1247,(R Z4956 u87 87),Z1247,Z1247⟩,⟨(R Z2107 u42 42),(R Z5970 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3087,(R Z6768 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R Z377 u24 24),Z4188,Z7630,(R Z377 u24 24)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5126,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u46 Z2364 46),Z6112,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u63 Z3244 63),(R (R Z6875 u68 68) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z594,(R Z4580 u120 120),(R Z7713 u108 108),Z594⟩,⟨(R u106 Z1758 106),(R Z5486 u87 87),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2595 49),Z6455,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3467,Z7008,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4803 u72 72) u87 87),(R Z7847 u108 108),(R u79 Z753 79)⟩,⟨(R u38 Z1925 38),(R Z5743 u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2849 127),Z6626,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,Z7131,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4032 u72 72),Z7442,(R Z139 u68 68)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z5002 u96 96),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6006 u68 68),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R Z3118 u108 108),(R Z6811 u68 68),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4364 u87 87),(R Z7647 u108 108),(R u65 Z450 65)⟩,⟨Z1492,Z5151,Z1492,Z1492⟩,⟨Z2500,Z6146,Z2500,Z2500⟩,⟨Z3264,Z6899,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z645 79),Z4680,(R Z7743 u108 108),(R u79 Z645 79)⟩,⟨Z1812,(R Z5598 u96 96),Z1812,Z1812⟩,⟨Z2652,Z6511,Z2652,Z2652⟩,⟨Z3542,(R Z7030 u108 108),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z791 79),(R Z4844 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u46 (R u38 Z1941 38) 46),(R Z5776 u120 120),(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨(R u49 Z2929 49),Z6667,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3763,(R Z7164 u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3847,Z7336,(R u1 Z9 1)⟩,⟨Z1037,(R Z4881 u72 72),Z1037,Z1037⟩,⟨Z2030,Z5831,Z2030,Z2030⟩,⟨Z2992,(R Z6715 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),Z4100,Z7579,(R u65 Z232 65)⟩,⟨Z1369,Z5042,Z1369,Z1369⟩,⟨Z2252,Z6064,Z2252,Z2252⟩,⟨(R u127 Z3166 127),(R (R Z6834 u68 68) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4482,Z7676,(R u15 Z519 15)⟩,⟨(R u86 Z1546 86),(R Z5190 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2531 113),Z6312,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z6973,Z3324,Z3324⟩⟩,⟨⟨Z714,(R Z4724 u120 120),(R Z7777 u108 108),Z714⟩,⟨Z1833,(R Z5659 u96 96),Z1833,Z1833⟩,⟨(R u49 Z2719 49),Z6564,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,Z7096,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,Z7361,(R u65 Z34 65)⟩,⟨(R u86 Z1122 86),Z4909,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2049,Z5865,Z2049,Z2049⟩,⟨(R u127 Z3050 127),(R Z6736 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4150,Z7604,(R u15 Z305 15)⟩,⟨Z1400,(R Z5090 u87 87),Z1400,Z1400⟩,⟨(R Z2343 u110 110),Z6090,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3227 u110 110),(R Z6855 u68 68),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z574,(R (R Z4542 u96 96) u120 120),Z7698,Z574⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5459 u87 87) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6426,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3412,Z6993,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4753 u72 72) u87 87),Z7815,(R u15 Z741 15)⟩,⟨Z1871,(R (R Z5714 u96 96) u120 120),Z1871,Z1871⟩,⟨(R u38 Z2767 38),Z6604,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3651,Z7116,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,(R Z3978 u72 72),Z7396,Z88⟩,⟨Z1277,(R Z4964 u87 87),Z1277,Z1277⟩,⟨(R u106 Z2113 106),(R Z5982 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3093,(R Z6777 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4327 u87 87) u96 96),Z7634,(R u1 Z414 1)⟩,⟨Z1456,(R Z5135 u120 120),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6123,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6882 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4588,Z7720,(R Z614 u108 108)⟩,⟨Z1787,(R Z5497 u87 87),Z1787,Z1787⟩,⟨(R u49 Z2610 49),Z6470,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,Z7013,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4809 u72 72) u87 87),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z5748 u96 96),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨Z2871,(R Z6635 u108 108),Z2871,Z2871⟩,⟨Z3725,Z7136,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4040 u72 72) u120 120),Z7447,(R Z162 u20 20)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z5008 u96 96),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2191,(R Z6018 u68 68),Z2191,Z2191⟩,⟨(R Z3122 u108 108),(R Z6816 u68 68),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4426 u96 96),Z7652,(R u26 Z462 26)⟩,⟨Z1497,Z5155,Z1497,Z1497⟩,⟨(R Z2505 u108 108),Z6158,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3269 63),Z6922,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4690,(R Z7749 u108 108),(R u79 Z656 79)⟩,⟨Z1817,(R (R Z5605 u96 96) u120 120),Z1817,Z1817⟩,⟨(R Z2670 u20 20),Z6523,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3566,Z7053,Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4853 u72 72) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R Z5780 u120 120),Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z6678 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3773,Z7171,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z7344,(R u65 Z19 65)⟩,⟨(R u86 Z1057 86),(R Z4893 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u38 Z2034 38),Z5853,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u106 Z3005 106),(R Z6721 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4108,Z7585,(R u65 Z239 65)⟩,⟨Z1381,Z5046,Z1381,Z1381⟩,⟨Z2262,Z6070,Z2262,Z2262⟩,⟨(R u46 Z3194 46),(R Z6839 u68 68),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u15 Z531 15),Z4500,(R Z7681 u108 108),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5439 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z6346,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z6977 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4736 u72 72) u87 87),(R Z7789 u108 108),(R Z721 u110 110)⟩,⟨Z1837,Z5668,Z1837,Z1837⟩,⟨(R u113 Z2733 113),Z6575,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3619,Z7100,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3884,Z7368,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1153 u24 24),Z4916,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),Z5871,(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3061 127),(R Z6740 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4170,(R Z7613 u108 108),(R u79 Z341 79)⟩,⟨(R u26 Z1407 26),(R Z5096 u87 87),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u46 (R u38 Z2350 38) 46),Z6095,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨(R u63 Z3233 63),(R Z6862 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z583,(R Z4552 u96 96),Z7704,Z583⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5463 u87 87) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2568 113),Z6443,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3434,Z6999,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z745 79),(R Z4762 u72 72),(R Z7824 u108 108),(R u79 Z745 79)⟩,⟨Z1912,(R Z5728 u96 96),Z1912,Z1912⟩,⟨Z2806,(R Z6610 u108 108),Z2806,Z2806⟩,⟨Z3666,Z7120,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4002 u72 72),Z7420,(R u1 Z92 1)⟩,⟨(R Z1285 u90 90),Z4983,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2135,(R Z5991 u68 68),Z2135,Z2135⟩,⟨Z3097,(R Z6784 u68 68),Z3097,Z3097⟩⟩,⟨⟨Z429,(R Z4346 u87 87),(R Z7638 u108 108),Z429⟩,⟨Z1469,(R Z5140 u96 96),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6131,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z6889,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,Z4634,Z7730,Z618⟩,⟨Z1796,(R Z5501 u87 87),Z1796,Z1796⟩,⟨(R u113 Z2624 113),Z6483,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,Z7019,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4827 u72 72) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z5752 u96 96),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R Z2884 u24 24),Z6647,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3732,Z7149,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4064 u87 87),(R Z7480 u108 108),(R Z166 u20 20)⟩,⟨(R u26 Z1311 26),Z5013,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2230,(R Z6026 u68 68),Z2230,Z2230⟩,⟨(R u63 Z3126 63),(R Z6820 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z486,Z4446,Z7658,Z486⟩,⟨Z1503,Z5170,Z1503,Z1503⟩,⟨(R u49 Z2512 49),Z6164,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3273 63),(R Z6927 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4698 u120 120),(R Z7754 u108 108),(R u79 Z660 79)⟩,⟨Z1821,(R Z5614 u120 120),Z1821,Z1821⟩,⟨Z2681,Z6535,Z2681,Z2681⟩,⟨Z3575,Z7059,Z3575,Z3575⟩⟩,⟨⟨Z935,(R (R Z4857 u72 72) u96 96),Z935,Z935⟩,⟨Z2006,Z5784,Z2006,Z2006⟩,⟨(R u113 Z2953 113),(R Z6684 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3797,Z7306,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7348 u108 108),(R u65 Z23 65)⟩,⟨(R Z1075 u87 87),(R Z4897 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u38 Z2041 38),(R Z5857 u120 120),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z3024 63),(R Z6725 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u38 Z251 38),Z4116,Z7590,(R u38 Z251 38)⟩,⟨Z1389,Z5050,Z1389,Z1389⟩,⟨(R Z2266 u42 42),Z6075,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3208,(R (R Z6843 u68 68) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z545 79),Z4510,Z7688,(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5443 u87 87) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),Z6406,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,Z6982,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),(R Z4741 u72 72),Z7796,(R u15 Z727 15)⟩,⟨Z1847,Z5701,Z1847,Z1847⟩,⟨(R u113 Z2744 113),Z6590,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3637,Z7106,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3915 u87 87),Z7377,(R u1 Z42 1)⟩,⟨(R u26 Z1236 26),Z4920,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2083,(R Z5956 u68 68),Z2083,Z2083⟩,⟨Z3071,(R Z6745 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z364,(R Z4178 u120 120),Z7622,Z364⟩,⟨(R u84 Z1428 84),(R Z5100 u87 87),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u46 (R u38 Z2357 38) 46),Z6100,(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u63 Z3238 63),(R Z6867 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z588,Z4574,Z7709,Z588⟩,⟨(R Z1736 u42 42),(R (R Z5470 u87 87) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2573 113),Z6447,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,Z7003,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z749 79),(R Z4766 u72 72),Z7831,(R u79 Z749 79)⟩,⟨(R Z1919 u102 102),(R Z5738 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6619,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3688,Z7126,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4012 u72 72),Z7433,(R u65 Z127 65)⟩,⟨(R u26 Z1291 26),Z4989,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u106 Z2182 106),(R Z5999 u68 68),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3108,(R Z6807 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z441 65),(R Z4355 u87 87),Z7643,(R u65 Z441 65)⟩,⟨Z1479,(R (R Z5145 u96 96) u120 120),Z1479,Z1479⟩,⟨Z2454,Z6139,Z2454,Z2454⟩,⟨(R u127 Z3259 127),Z6894,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4646,Z7738,(R u15 Z630 15)⟩,⟨Z1800,(R Z5505 u87 87),Z1800,Z1800⟩,⟨(R u113 Z2635 113),Z6495,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,Z7024,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z767 15),(R Z4836 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1937 38),Z5766,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2920 49),(R Z6654 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3758,Z7155,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4074,Z7568,(R u1 Z200 1)⟩,⟨Z1350,(R Z5018 u120 120),Z1350,Z1350⟩,⟨(R Z2238 u108 108),Z6032,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),(R Z6826 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4458 u120 120),Z7664,(R u106 Z498 106)⟩,⟨Z1510,Z5181,Z1510,Z1510⟩,⟨(R u49 Z2518 49),Z6255,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3296 127),Z6961,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u46 Z689 46),Z4708,(R Z7761 u108 108),(R u46 Z689 46)⟩,⟨Z1825,Z5630,Z1825,Z1825⟩,⟨(R u84 Z2688 84),Z6546,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3589,Z7065,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z951 84),(R Z4863 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2015,Z5788,Z2015,Z2015⟩,⟨Z2961,Z6703,Z2961,Z2961⟩,⟨Z3826,Z7323,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,Z7331,(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4877 u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2027,Z5828,Z2027,Z2027⟩,⟨(R u26 Z2980 26),Z6711,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u65 Z225 65),Z4084,Z7576,(R u65 Z225 65)⟩,⟨Z1363,(R Z5033 u120 120),Z1363,Z1363⟩,⟨Z2249,Z6059,Z2249,Z2249⟩,⟨(R u127 Z3163 127),(R Z6831 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4470 u96 96),Z7670,(R u15 Z513 15)⟩,⟨(R u86 Z1534 86),(R Z5187 u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2528 113),Z6291,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,Z6970,Z3320,Z3320⟩⟩,⟨⟨Z703,Z4718,(R Z7771 u108 108),Z703⟩,⟨Z1830,(R Z5653 u96 96),Z1830,Z1830⟩,⟨(R u49 Z2705 49),Z6559,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3596,(R Z7077 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R Z7357 u108 108),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4902 u72 72) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u38 Z2046 38),Z5862,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3037 63),(R Z6732 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4142,(R Z7600 u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨(R u26 Z1395 26),(R Z5055 u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2338,(R Z6082 u108 108),Z2338,Z2338⟩,⟨(R Z3224 u110 110),(R (R Z6851 u68 68) u108 108),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4536 u96 96),Z7695,(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),(R (R Z5454 u87 87) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6418,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3397,Z6990,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4748 u72 72) u120 120),(R Z7809 u108 108),(R u15 Z734 15)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5711 u96 96),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u38 Z2756 38),Z6599,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3645,Z7111,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3963 u120 120),(R Z7389 u108 108),(R u65 Z68 65)⟩,⟨Z1248,(R Z4960 u87 87),Z1248,Z1248⟩,⟨(R Z2108 u42 42),(R Z5971 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3090,(R Z6769 u68 68),Z3090,Z3090⟩⟩,⟨⟨(R Z378 u24 24),(R Z4318 u87 87),Z7631,(R Z378 u24 24)⟩,⟨Z1447,(R Z5127 u96 96),Z1447,Z1447⟩,⟨(R u46 (R u38 Z2368 38) 46),Z6118,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨(R u63 Z3247 63),(R (R Z6876 u68 68) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z603,Z4582,Z7715,Z603⟩,⟨(R Z1761 u102 102),(R Z5487 u87 87),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2597 49),Z6458,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,Z7009,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4805 u72 72) u87 87),(R Z7848 u108 108),(R u79 Z754 79)⟩,⟨(R u46 (R u38 Z1926 38) 46),(R Z5745 u96 96),(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6627,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3706,(R Z7132 u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z146,(R Z4034 u72 72),Z7443,Z146⟩,⟨(R u26 Z1298 26),(R Z5004 u96 96),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6007 u68 68),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3119,(R Z6812 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z452 65),(R Z4366 u87 87),Z7649,(R u65 Z452 65)⟩,⟨Z1494,Z5152,Z1494,Z1494⟩,⟨(R (R Z2501 u108 108) u110 110),Z6147,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨(R u63 Z3265 63),Z6900,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4682 u120 120),Z7745,(R u79 Z646 79)⟩,⟨Z1813,(R Z5600 u96 96),Z1813,Z1813⟩,⟨Z2658,(R Z6514 u108 108),Z2658,Z2658⟩,⟨Z3543,Z7034,Z3543,Z3543⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z4845 u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u46 (R u38 Z1942 38) 46),Z5777,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R u49 Z2930 49),Z6668,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3764,(R Z7165 u108 108),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3849,(R Z7338 u108 108),(R u1 Z11 1)⟩,⟨Z1038,(R Z4889 u72 72),Z1038,Z1038⟩,⟨(R u38 Z2031 38),(R Z5832 u120 120),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u106 Z2994 106),(R Z6718 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4102,Z7580,(R u65 Z233 65)⟩,⟨Z1370,Z5043,Z1370,Z1370⟩,⟨Z2259,Z6066,Z2259,Z2259⟩,⟨Z3175,(R Z6836 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z524 15),Z4490,Z7677,(R u15 Z524 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5191 u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2532 113),Z6316,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,Z6974,Z3325,Z3325⟩⟩,⟨⟨Z718,(R Z4726 u120 120),Z7779,Z718⟩,⟨Z1834,(R (R Z5660 u96 96) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2727 113),Z6566,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3616,Z7097,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z7362,Z35⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4910 u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2050,Z5868,Z2050,Z2050⟩,⟨(R u127 Z3051 127),(R Z6737 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4152,Z7609,(R u15 Z308 15)⟩,⟨Z1401,(R (R Z5091 u87 87) u96 96),Z1401,Z1401⟩,⟨(R Z2344 u110 110),Z6091,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3228 u110 110),(R (R Z6858 u68 68) u108 108),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z579,(R (R Z4544 u96 96) u120 120),(R Z7700 u108 108),Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5460 u87 87) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6430 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,Z6994,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z742 79),(R Z4756 u72 72),Z7816,(R u79 Z742 79)⟩,⟨(R u38 Z1873 38),(R Z5715 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u86 Z2788 86),Z6606,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3654,Z7117,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3990 u72 72) u87 87),Z7397,(R u1 Z89 1)⟩,⟨Z1280,(R Z4965 u87 87),Z1280,Z1280⟩,⟨(R u106 Z2115 106),(R Z5983 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3094,(R Z6781 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4328 u87 87) u96 96),Z7635,(R u1 Z415 1)⟩,⟨Z1464,Z5136,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6126,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6883 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4626,(R Z7724 u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1788,(R Z5498 u87 87),Z1788,Z1788⟩,⟨(R u113 Z2621 113),(R Z6473 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,Z7014,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1930 38),(R Z5749 u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2881 u24 24),Z6642,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3726,Z7142,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z163,(R Z4042 u72 72),(R Z7448 u108 108),Z163⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R Z5009 u96 96) u120 120),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2198,(R Z6019 u68 68),Z2198,Z2198⟩,⟨(R Z3123 u108 108),(R Z6817 u68 68),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u26 Z465 26),Z4430,Z7653,(R u26 Z465 26)⟩,⟨Z1499,Z5156,Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6159,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),Z6923,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4692,Z7751,(R u79 Z657 79)⟩,⟨Z1818,(R Z5606 u96 96),Z1818,Z1818⟩,⟨(R Z2671 u20 20),Z6527,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3569,Z7055,Z3569,Z3569⟩⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z4854 u72 72) u96 96),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2001,Z5781,Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R Z6679 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3774,Z7172,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7345,(R u65 Z20 65)⟩,⟨(R u86 Z1058 86),(R Z4894 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2038,(R Z5854 u120 120),Z2038,Z2038⟩,⟨(R u106 Z3008 106),(R Z6722 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z244,(R Z4110 u120 120),Z7586,Z244⟩,⟨Z1382,Z5047,Z1382,Z1382⟩,⟨(R Z2263 u42 42),Z6071,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u46 Z3196 46),(R Z6840 u68 68),(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4502 u120 120),Z7685,(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5440 u87 87) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z6347,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,Z6979,Z3351,Z3351⟩⟩,⟨⟨(R Z722 u110 110),(R Z4738 u72 72),(R Z7790 u108 108),(R Z722 u110 110)⟩,⟨Z1838,Z5670,Z1838,Z1838⟩,⟨(R u113 Z2738 113),Z6579,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R Z7102 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,Z7369,(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),Z4917,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),Z5907,(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3062 127),(R Z6741 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4172,Z7615,(R u79 Z344 79)⟩,⟨(R u26 Z1410 26),(R Z5097 u87 87),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u46 Z2351 46),Z6096,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u63 Z3234 63),(R Z6863 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z585,Z4568,Z7705,Z585⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5465 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),Z6444,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3437,Z7000,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z746 79),(R Z4763 u72 72),(R Z7825 u108 108),(R u79 Z746 79)⟩,⟨Z1913,(R (R Z5729 u96 96) u120 120),Z1913,Z1913⟩,⟨(R u63 Z2808 63),(R Z6611 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3670,Z7121,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4006 u72 72) u96 96),Z7423,(R u1 Z102 1)⟩,⟨(R Z1286 u90 90),Z4985,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2170 106),(R Z5994 u68 68),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3099,(R (R Z6788 u68 68) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z434 65),(R Z4347 u87 87),Z7640,(R u65 Z434 65)⟩,⟨Z1470,(R Z5142 u96 96),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6134,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),Z6890,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4636,Z7731,(R u15 Z619 15)⟩,⟨Z1797,(R Z5502 u87 87),Z1797,Z1797⟩,⟨(R u113 Z2632 113),Z6487,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,Z7020,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z764 15),(R Z4833 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1934 38),Z5762,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2885 u24 24),Z6648,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3745,Z7150,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4070,(R Z7482 u108 108),(R Z167 u20 20)⟩,⟨Z1341,Z5015,Z1341,Z1341⟩,⟨Z2235,(R Z6027 u68 68),Z2235,Z2235⟩,⟨(R u63 Z3127 63),(R Z6822 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4450,Z7659,(R u106 Z489 106)⟩,⟨Z1504,Z5178,Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z6166,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),Z6931,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z669,Z4702,Z7756,Z669⟩,⟨Z1822,Z5615,Z1822,Z1822⟩,⟨(R u84 Z2682 84),Z6539,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3578,Z7061,Z3578,Z3578⟩⟩,⟨⟨(R (R Z938 u17 17) u20 20),(R (R Z4858 u72 72) u96 96),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z2007,Z5785,Z2007,Z2007⟩,⟨(R u113 Z2955 113),(R Z6686 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3799,Z7320,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,Z7350,(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4898 u72 72) u120 120),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u38 Z2042 38),Z5858,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z3025 63),(R (R Z6726 u68 68) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u38 Z260 38),Z4118,(R Z7592 u108 108),(R u38 Z260 38)⟩,⟨Z1390,(R Z5051 u120 120),Z1390,Z1390⟩,⟨(R Z2268 u42 42),Z6076,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3210,(R Z6845 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z550 79),(R Z4514 u96 96),Z7689,(R u79 Z550 79)⟩,⟨(R Z1627 u24 24),(R Z5450 u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2541,Z6407,Z2541,Z2541⟩,⟨Z3359,Z6983,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),(R Z4743 u72 72),(R Z7798 u108 108),(R u15 Z728 15)⟩,⟨Z1850,(R Z5702 u120 120),Z1850,Z1850⟩,⟨(R u113 Z2745 113),Z6591,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,Z7107,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3923,(R Z7378 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u26 Z1238 26),(R Z4953 u87 87),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2102,(R Z5958 u68 68),Z2102,Z2102⟩,⟨Z3079,(R Z6746 u68 68),Z3079,Z3079⟩⟩,⟨⟨Z366,Z4182,(R Z7624 u108 108),Z366⟩,⟨(R u84 Z1429 84),(R Z5101 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2358 46),Z6106,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u63 Z3239 63),(R Z6868 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z589,Z4576,Z7710,Z589⟩,⟨(R u106 Z1752 106),(R Z5471 u87 87),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2575 113),Z6450,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3463,(R Z7004 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z750 79),(R Z4767 u72 72),Z7832,(R u79 Z750 79)⟩,⟨(R Z1920 u102 102),(R Z5739 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2820 63),Z6620,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3697,Z7127,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4018 u72 72),Z7435,(R u65 Z128 65)⟩,⟨(R u26 Z1292 26),(R Z4991 u96 96),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6000 u68 68),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3110,(R Z6808 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z446 65),(R Z4356 u87 87),Z7644,(R u65 Z446 65)⟩,⟨Z1480,(R Z5146 u96 96),Z1480,Z1480⟩,⟨(R u46 Z2465 46),Z6140,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u127 Z3260 127),Z6895,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4674,Z7739,(R u15 Z631 15)⟩,⟨Z1801,(R (R Z5506 u87 87) u120 120),Z1801,Z1801⟩,⟨(R u113 Z2636 113),Z6498,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,Z7025,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4838 u72 72) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u46 (R u38 Z1938 38) 46),Z5767,(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,⟨(R u49 Z2921 49),(R Z6655 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3760,Z7156,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4075,Z7569,(R u1 Z201 1)⟩,⟨Z1355,Z5019,Z1355,Z1355⟩,⟨(R Z2240 u108 108),Z6050,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),(R Z6827 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4460 u120 120),Z7665,(R u106 Z500 106)⟩,⟨(R u26 Z1512 26),Z5183,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6274 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6962,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u46 Z690 46),(R Z4710 u120 120),(R Z7762 u108 108),(R u46 Z690 46)⟩,⟨Z1826,(R Z5647 u120 120),Z1826,Z1826⟩,⟨(R u84 Z2689 84),Z6547,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3591,Z7066,Z3591,Z3591⟩⟩,⟨⟨(R u84 Z952 84),(R Z4864 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2016,Z5823,Z2016,Z2016⟩,⟨Z2965,Z6704,Z2965,Z2965⟩,⟨Z3828,Z7325,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3842,Z7332,(R u1 Z7 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z4879 u72 72),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2028,(R Z5829 u120 120),Z2028,Z2028⟩,⟨(R u26 Z2983 26),Z6712,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u65 Z226 65),Z4092,Z7577,(R u65 Z226 65)⟩,⟨Z1364,Z5034,Z1364,Z1364⟩,⟨Z2250,Z6062,Z2250,Z2250⟩,⟨(R u127 Z3164 127),(R Z6832 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4474,Z7671,(R u15 Z517 15)⟩,⟨(R u86 Z1535 86),Z5188,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2529 113),Z6310,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3321,Z6971,Z3321,Z3321⟩⟩,⟨⟨Z708,Z4720,Z7773,Z708⟩,⟨Z1831,(R Z5655 u96 96),Z1831,Z1831⟩,⟨(R u49 Z2706 49),Z6562,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,Z7079,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,Z7359,(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4906 u87 87),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2047,(R Z5863 u120 120),Z2047,Z2047⟩,⟨(R u127 Z3045 127),(R Z6733 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,(R Z4146 u96 96),Z7602,Z300⟩,⟨(R u26 Z1397 26),Z5056,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2339,(R Z6083 u108 108),Z2339,Z2339⟩,⟨Z3225,(R Z6853 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z562,(R Z4538 u96 96),Z7696,Z562⟩,⟨Z1659,(R (R Z5456 u87 87) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2546 49),Z6422,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,Z6991,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z735 15),(R Z4749 u72 72),(R Z7810 u108 108),(R u15 Z735 15)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5712 u96 96),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2764,Z6602,Z2764,Z2764⟩,⟨Z3647,(R Z7113 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3967,(R Z7390 u108 108),(R u65 Z70 65)⟩,⟨Z1273,(R Z4962 u87 87),Z1273,Z1273⟩,⟨(R u106 Z2110 106),(R Z5978 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3091,(R Z6770 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R Z379 u24 24),(R Z4322 u87 87),Z7632,(R Z379 u24 24)⟩,⟨Z1452,Z5128,Z1452,Z1452⟩,⟨(R u46 (R Z2371 u42 42) 46),Z6119,(R u46 (R Z2371 u42 42) 46),(R u46 (R Z2371 u42 42) 46)⟩,⟨(R u127 Z3248 127),(R (R Z6877 u68 68) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z612 u68 68),Z4584,Z7716,(R Z612 u68 68)⟩,⟨Z1765,(R Z5495 u87 87),Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6459,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,Z7010,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4807 u72 72) u87 87),Z7852,(R u79 Z757 79)⟩,⟨(R u38 Z1927 38),(R Z5746 u96 96),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2860,Z6628,Z2860,Z2860⟩,⟨Z3719,Z7134,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z152,(R Z4036 u72 72),Z7444,Z152⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z5006 u96 96),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R Z6010 u68 68) u108 108),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R Z3120 u108 108),(R (R Z6813 u68 68) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z455,(R Z4367 u87 87),Z7650,Z455⟩,⟨Z1495,Z5153,Z1495,Z1495⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6150 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R u63 Z3266 63),Z6919,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4686,Z7746,(R u79 Z647 79)⟩,⟨Z1814,(R Z5602 u96 96),Z1814,Z1814⟩,⟨Z2664,(R Z6515 u108 108),Z2664,Z2664⟩,⟨Z3563,Z7035,Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4848 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1943 38),Z5778,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2932 49),Z6670,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3765,(R Z7166 u108 108),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,Z7342,(R u1 Z12 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4890 u72 72),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u38 Z2032 38),Z5833,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u106 Z2997 106),(R Z6719 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z237 65),Z4104,Z7581,(R u65 Z237 65)⟩,⟨Z1371,(R Z5044 u120 120),Z1371,Z1371⟩,⟨Z2260,Z6067,Z2260,Z2260⟩,⟨Z3177,(R Z6837 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z529 15),Z4494,(R Z7679 u108 108),(R u15 Z529 15)⟩,⟨Z1553,Z5192,Z1553,Z1553⟩,⟨(R u113 Z2533 113),Z6328,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,Z6975,Z3326,Z3326⟩⟩,⟨⟨(R Z719 u110 110),Z4730,Z7781,(R Z719 u110 110)⟩,⟨Z1835,(R Z5661 u96 96),Z1835,Z1835⟩,⟨(R u113 Z2731 113),Z6567,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3617,Z7098,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,Z7363,(R u1 Z36 1)⟩,⟨Z1141,Z4911,Z1141,Z1141⟩,⟨Z2061,(R Z5869 u120 120),Z2061,Z2061⟩,⟨(R u127 Z3056 127),(R Z6738 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4158,Z7611,(R u15 Z309 15)⟩,⟨Z1404,(R Z5092 u87 87),Z1404,Z1404⟩,⟨(R Z2345 u110 110),Z6092,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3229 u110 110),(R Z6860 u68 68),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z580,(R Z4546 u96 96),Z7702,Z580⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6438,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3418,(R Z6996 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4757 u72 72) u96 96),Z7817,(R u79 Z743 79)⟩,⟨Z1897,(R Z5716 u96 96),Z1897,Z1897⟩,⟨(R u86 Z2797 86),Z6607,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3661,Z7118,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3992 u72 72) u87 87),Z7411,(R u1 Z90 1)⟩,⟨(R Z1282 u90 90),(R Z4980 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2116 106),(R Z5986 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3095,(R Z6782 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u1 Z424 1),(R Z4330 u87 87),Z7636,(R u1 Z424 1)⟩,⟨Z1465,Z5137,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6127,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z6885,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4628,(R Z7725 u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1789,(R Z5499 u87 87),Z1789,Z1789⟩,⟨(R u113 Z2622 113),(R Z6474 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,Z7015,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4811 u72 72) u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1931 38),(R (R Z5750 u96 96) u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2882 u24 24),Z6643,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3729,Z7143,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4046 u72 72),Z7450,(R Z164 u20 20)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z5010 u96 96),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2212,(R Z6022 u68 68),Z2212,Z2212⟩,⟨Z3124,(R Z6818 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u26 Z471 26),Z4432,(R Z7655 u108 108),(R u26 Z471 26)⟩,⟨Z1500,Z5167,Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z6162,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),Z6925,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4694,Z7752,(R u79 Z658 79)⟩,⟨Z1819,(R Z5607 u96 96),Z1819,Z1819⟩,⟨(R Z2672 u20 20),Z6531,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3572,Z7057,Z3572,Z3572⟩⟩,⟨⟨Z917,(R (R Z4855 u72 72) u96 96),Z917,Z917⟩,⟨Z2002,Z5782,Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R Z6682 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3793,Z7296,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,Z7346,(R u65 Z21 65)⟩,⟨(R u86 Z1059 86),(R (R Z4895 u72 72) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2039,Z5855,Z2039,Z2039⟩,⟨(R Z3013 u90 90),(R Z6723 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z247,(R Z4112 u120 120),Z7587,Z247⟩,⟨Z1387,(R Z5048 u120 120),Z1387,Z1387⟩,⟨(R Z2264 u42 42),Z6072,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u46 Z3197 46),(R Z6841 u68 68),(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R u79 Z543 79),Z4506,Z7686,(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5441 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),Z6348,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,Z6980,Z3352,Z3352⟩⟩,⟨⟨(R Z723 u110 110),(R Z4739 u72 72),Z7794,(R Z723 u110 110)⟩,⟨Z1839,Z5671,Z1839,Z1839⟩,⟨(R u113 Z2739 113),(R Z6582 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,Z7104,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R Z7372 u108 108),(R u1 Z40 1)⟩,⟨Z1155,(R Z4918 u120 120),Z1155,Z1155⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5954 u68 68),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u127 Z3063 127),(R Z6742 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4174,Z7617,(R (R Z349 u72 72) u87 87)⟩,⟨Z1413,(R Z5098 u87 87),Z1413,Z1413⟩,⟨(R u46 Z2352 46),Z6098,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u63 Z3235 63),(R (R Z6864 u68 68) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z586,Z4571,Z7706,Z586⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5468 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),Z6445,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3445,Z7001,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z747 79),(R Z4764 u72 72),(R Z7826 u108 108),(R u79 Z747 79)⟩,⟨Z1917,(R Z5730 u96 96),Z1917,Z1917⟩,⟨(R u63 Z2811 63),(R Z6612 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3680,(R Z7123 u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4008 u72 72) u96 96),Z7424,(R u1 Z104 1)⟩,⟨Z1287,Z4987,Z1287,Z1287⟩,⟨(R u106 Z2171 106),(R Z5995 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3101,(R Z6792 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z437 65),(R Z4350 u87 87),Z7641,(R u65 Z437 65)⟩,⟨Z1471,(R Z5143 u96 96),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6135,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z6891,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4638 u120 120),Z7734,(R u15 Z621 15)⟩,⟨Z1798,(R (R Z5503 u87 87) u120 120),Z1798,Z1798⟩,⟨(R u113 Z2633 113),Z6490,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,Z7021,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z765 15),(R Z4834 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u46 (R u38 Z1935 38) 46),Z5763,(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨Z2912,Z6650,Z2912,Z2912⟩,⟨Z3746,Z7151,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z194,Z4071,Z7487,Z194⟩,⟨Z1343,Z5016,Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z6030,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6823 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4454,Z7660,(R u106 Z492 106)⟩,⟨(R u26 Z1506 26),Z5179,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2515 49),Z6242,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),Z6959,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z671,Z4704,Z7758,Z671⟩,⟨Z1823,Z5616,Z1823,Z1823⟩,⟨(R u84 Z2683 84),Z6540,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3579,Z7062,Z3579,Z3579⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z4860 u72 72),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2009,(R Z5786 u120 120),Z2009,Z2009⟩,⟨(R u113 Z2956 113),(R Z6687 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3800,Z7321,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,Z7351,(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4899 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u38 Z2043 38),Z5859,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z3030 63),(R Z6728 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u38 Z262 38),Z4120,Z7594,(R u38 Z262 38)⟩,⟨Z1392,Z5052,Z1392,Z1392⟩,⟨Z2295,Z6078,Z2295,Z2295⟩,⟨Z3214,(R Z6846 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z551 79),(R Z4522 u96 96),Z7690,(R u79 Z551 79)⟩,⟨(R Z1628 u24 24),(R (R Z5451 u87 87) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2542 49),Z6410,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,Z6985,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z730 15),(R Z4745 u72 72),Z7800,(R u15 Z730 15)⟩,⟨Z1856,Z5704,Z1856,Z1856⟩,⟨Z2750,Z6595,Z2750,Z2750⟩,⟨Z3641,Z7108,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3931 u96 96),Z7380,(R u1 Z44 1)⟩,⟨(R u26 Z1239 26),(R Z4954 u87 87),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2104 u42 42),(R Z5959 u68 68),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3085,(R Z6747 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R Z374 u24 24),Z4184,(R Z7625 u108 108),(R Z374 u24 24)⟩,⟨Z1430,(R Z5116 u96 96),Z1430,Z1430⟩,⟨(R u46 (R u38 Z2362 38) 46),Z6107,(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨(R u63 Z3241 63),(R Z6872 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z590,(R Z4578 u120 120),Z7711,Z590⟩,⟨(R u106 Z1753 106),(R Z5472 u87 87),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2593 u82 82),Z6451,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3464,Z7006,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4801 u72 72) u87 87),Z7840,(R u79 Z751 79)⟩,⟨(R Z1922 u102 102),(R Z5741 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6623,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3699,Z7129,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4026 u72 72),Z7437,(R u65 Z129 65)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z4998,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6002 u68 68),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3112,(R Z6809 u68 68),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4358 u87 87) u120 120),Z7645,(R u65 Z447 65)⟩,⟨Z1490,(R Z5147 u96 96),Z1490,Z1490⟩,⟨(R u46 Z2467 46),Z6142,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u127 Z3261 127),(R Z6896 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4676,Z7740,(R u15 Z634 15)⟩,⟨Z1808,(R (R Z5507 u87 87) u120 120),Z1808,Z1808⟩,⟨Z2645,Z6503,Z2645,Z2645⟩,⟨Z3536,(R Z7028 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z785 79),(R Z4839 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u46 (R u38 Z1939 38) 46),Z5774,(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨(R u49 Z2926 49),Z6662,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3761,Z7157,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4076,Z7571,(R u1 Z211 1)⟩,⟨Z1356,Z5020,Z1356,Z1356⟩,⟨Z2241,Z6051,Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R Z6828 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4462,Z7666,(R u106 Z503 106)⟩,⟨(R u26 Z1513 26),(R Z5184 u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2525 113),Z6287,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,Z6964,Z3317,Z3317⟩⟩,⟨⟨(R u46 Z691 46),(R Z4712 u120 120),Z7766,(R u46 Z691 46)⟩,⟨Z1827,Z5648,Z1827,Z1827⟩,⟨(R u84 Z2693 84),(R Z6550 u108 108),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3593,Z7067,Z3593,Z3593⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z4865 u72 72) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2019,Z5824,Z2019,Z2019⟩,⟨Z2966,Z6706,Z2966,Z2966⟩,⟨Z3829,(R Z7327 u108 108),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36174 ok36174)
