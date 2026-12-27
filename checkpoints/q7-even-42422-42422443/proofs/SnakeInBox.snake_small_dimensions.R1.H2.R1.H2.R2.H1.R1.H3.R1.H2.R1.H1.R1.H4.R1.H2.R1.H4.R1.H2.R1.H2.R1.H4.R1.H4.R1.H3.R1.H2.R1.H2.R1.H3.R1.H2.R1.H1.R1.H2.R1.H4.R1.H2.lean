import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s33615 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 1098969576328527910) (lf 57349)) (node (lf 319523) (lf 864776894657298456) (lf 319523) (lf 319523)) (node (lf 15906463941) (lf 115455096930340) (lf 15906463941) (lf 15906463941)) (node (lf 16175194319) (lf 8117450172732132589576) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 963877532305375248) (lf 1062950674377408560) (lf 11476770955)) (node (lf 131403384971431) (lf 8855446047466539712540) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852499033) (lf 1099000916571226162) (lf 7852499033) (lf 7852499033)) (node (lf 16577798361) (lf 801722100888141844) (lf 16577798361) (lf 16577798361))) (node (node (lf 10134659219) (lf 1135002774548742190) (lf 8560262125584258891826) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9298167939321234718810) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 1004423676739420234) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 7969876226739257507860) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51131384569869) (lf 1080987066810892384) (lf 9003002010946742485066) (lf 51131384569869)) (node (lf 96718788228421268019740704) (lf 1062926485121916940) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047274535) (lf 6567707497755597504520) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 990889780730806308) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3178857) (lf 8560172046994641551398) (lf 1597579)) (node (lf 1035927981061849222) (lf 864793387331960856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523139655) (lf 122606686961702) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991999184976) (lf 8707908112678497615880) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1155211) (lf 105564055535640) (lf 1062957271447273520) (lf 1155211)) (node (lf 7583703057) (lf 9298239972726016966702) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215151126) (lf 103360469008444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1108019664322756792) (lf 747678907372978196) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 204821) (lf 1135014320695902262) (lf 7748515317645549535288) (lf 204821)) (node (lf 94905178124558541550665754) (lf 1004403881100640264) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 129757338239056) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 8560235087493820203028) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730829) (lf 6420169578360718196752) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 1004406080929234964) (lf 1728707) (lf 1728707)) (node (lf 1621357445551800420) (lf 972852292208590856) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424565) (lf 972880879511109668) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 909820588183650346) (lf 10000343173)) (node (lf 7046897701) (lf 1008926169741606936) (lf 7046897701) (lf 7046897701)) (node (lf 62128917192721) (lf 122608163455024) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 882782497342259212) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 878301993364799516) (lf 120952453726256) (lf 11745239183)) (node (lf 7852204083) (lf 9298239979323086733370) (lf 7852204083) (lf 7852204083)) (node (lf 1843417) (lf 1004421477313478724) (lf 1843417) (lf 1843417)) (node (lf 16846119099) (lf 972858889278455828) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 927848738507571264) (lf 9003074058645175894072) (lf 14429905047)) (node (lf 4094124061) (lf 1044909887320743944) (lf 4094124061) (lf 4094124061)) (node (lf 1925349) (lf 1044953867785855064) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 91264834125860) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 8855220860888101011472) (lf 1319063) (lf 1319063)) (node (lf 14564253893) (lf 990896931314827284) (lf 14564253893) (lf 14564253893)) (node (lf 16040943819) (lf 828737101985349640) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 972888576092618788) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 107212047581200) (lf 909824986230177840) (lf 13356032135)) (node (lf 12684976269) (lf 8855274910680699322396) (lf 12684976269) (lf 12684976269)) (node (lf 1089990970954113218) (lf 134148203995184) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138554908754148) (lf 1044912086343614476) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 44533509529617) (lf 1135014318951071772) (lf 6936804531906789441586) (lf 44533509529617)) (node (lf 7852040213) (lf 8043744299713359953998) (lf 7852040213) (lf 7852040213)) (node (lf 9224371956933029675162) (lf 1004421477447696454) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180221) (lf 7305739396888977145876) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107389979) (lf 1080977171206242382) (lf 9002983988851651575868) (lf 6107389979)) (node (lf 16980091037) (lf 1004403881369075724) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 1099005867393450088) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 107756703318052) (lf 3178765) (lf 3178765))) (node (node (lf 2214830097) (lf 8043708236831480463376) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 122607492284452) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 828737103596027912) (lf 16980484331) (lf 16980484331)) (node (lf 3490127) (lf 1062970465587003428) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 90119) (lf 3178845) (lf 7231952430489609371686) (lf 90119)) (node (lf 1400995) (lf 1080949679992307736) (lf 1400995) (lf 1400995)) (node (lf 15906463885) (lf 122610042732580) (lf 15906463885) (lf 15906463885)) (node (lf 16040911055) (lf 972852292208951304) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 1008913528579162128) (lf 909830483788398640) (lf 13624500363)) (node (lf 1071961176664260774) (lf 8855274920576303972398) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852466197) (lf 909828286174543928) (lf 7852466197) (lf 7852466197)) (node (lf 17248985305) (lf 891794094777729044) (lf 17248985305) (lf 17248985305))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 8707908135768241799218) (lf 12013723795)) (node (lf 3825655833) (lf 127556167467103) (lf 3825655833) (lf 3825655833)) (node (lf 15101304989) (lf 1062972121162809418) (lf 15101304989) (lf 15101304989)) (node (lf 1056863) (lf 7748524305053594992660) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280076) (lf 1135039058432458864) (lf 1098999263142838352) (lf 85837127663781805736280076)) (node (lf 1153027620231151800) (lf 81370236092436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 666607517010395144) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 882806686598234148) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3178861) (lf 1044926379995037734) (lf 1089541)) (node (lf 2617548809) (lf 981890277923356696) (lf 2617548809) (lf 2617548809)) (node (lf 131405532717255) (lf 1004418176765280294) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991730552880) (lf 666609713886167052) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1187981) (lf 117658683621400) (lf 990900775847247920) (lf 1187981)) (node (lf 102816619585683) (lf 8855401025763917086774) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191327264458147414166) (lf 1044957721713770556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615707) (lf 9002758786880050085908) (lf 8389615707) (lf 8389615707))) (node (node (lf 10470203538) (lf 927848738104918074) (lf 945857082321141816) (lf 10470203538)) (node (lf 138001394393267) (lf 1004411577682149384) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095537184) (lf 1004421478253002834) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958111) (lf 8707836061681529323540) (lf 1958111) (lf 1958111))) (node (node (lf 8117414155484147122316) (lf 7600761199080276983824) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613957) (lf 891794096455729172) (lf 1613957) (lf 1613957)) (node (lf 1908965) (lf 1098953083654012936) (lf 1908965) (lf 1908965)) (node (lf 3359035) (lf 1098981670956531748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 990885382684278826) (lf 13221666949)) (node (lf 7046832137) (lf 1135030259721961496) (lf 7046832137) (lf 7046832137)) (node (lf 12396716473473078771728) (lf 122608834625584) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577880275) (lf 1098955282677268492) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 878307490923020316) (lf 1062964968028782640) (lf 11745222791)) (node (lf 3422855189) (lf 8855365002464456196160) (lf 3422855189) (lf 3422855189)) (node (lf 104575551798932480008470554) (lf 1044957722250641476) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366077) (lf 1098959680723877908) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48932092846089) (lf 1008911880586788928) (lf 9002893916859104002108) (lf 48932092846089)) (node (lf 8389140541) (lf 1098953083654496264) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 1098997069152944216) (lf 1925351) (lf 1925351)) (node (lf 2105569) (lf 1044926379994693668) (lf 2105569) (lf 2105569))) (node (node (lf 1269911) (lf 7084387473004291375120) (lf 1269911) (lf 1269911)) (node (lf 14564253833) (lf 1044957719029415956) (lf 14564253833) (lf 14564253833)) (node (lf 15772246187) (lf 945830694041813000) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 127550328799268) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1677860873) (lf 878297594512916496) (lf 1044932977064558640) (lf 1677860873)) (node (lf 12617859212) (lf 8043645193033766928412) (lf 12617859212) (lf 12617859212)) (node (lf 8929206034056095482002) (lf 1004406082942500914) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023667) (lf 828739302619283468) (lf 2023667) (lf 2023667))) (node (node (lf 82209907429036952849072136) (lf 878304193596047406) (lf 8117396152626348228658) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 8855419053356566134862) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 1044957722384859206) (lf 6510321755) (lf 6510321755)) (node (lf 141304224719037) (lf 8117396136133673811988) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698127515) (lf 981902377450422358) (lf 945863679390908484) (lf 14698127515)) (node (lf 516151) (lf 909804096918732812) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 630578717038575624) (lf 7315693605) (lf 7315693605)) (node (lf 3440913) (lf 115454224236580) (lf 3440913) (lf 3440913))) (node (node (lf 4362346521) (lf 8043744265628499492880) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519691862294538) (lf 122608163455012) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980517101) (lf 7231970428395444469768) (lf 16980517101) (lf 16980517101)) (node (lf 3244369) (lf 1099008059235991588) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 7305757421183091310630) (lf 1204357)) (node (lf 1368103) (lf 927837185984806936) (lf 1368103) (lf 1368103)) (node (lf 15906611341) (lf 127556167467044) (lf 15906611341) (lf 15906611341)) (node (lf 1974385) (lf 7969939270536971042824) (lf 1974385) (lf 1974385))) (node (node (lf 9887580933094851559428) (lf 1135014318145765392) (lf 1044938474622779440) (lf 9887580933094851559428)) (node (lf 4362477615) (lf 8855301942174068244526) (lf 4362477615) (lf 4362477615)) (node (lf 7852302357) (lf 972882535221231672) (lf 7852302357) (lf 7852302357)) (node (lf 16443449529) (lf 972858889278357524) (lf 16443449529) (lf 16443449529))) (node (node (lf 14161436819) (lf 963870386754863158) (lf 7453331383668640809016) (lf 14161436819)) (node (lf 4362543129) (lf 1004384089891045384) (lf 4362543129) (lf 4362543129)) (node (lf 794719) (lf 122609640030288) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 945837291111841812) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386186389) (lf 837748699420622864) (lf 9003002015344788996178) (lf 103914386186389)) (node (lf 1597507) (lf 81370236190740) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 9002677715489687502856) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 990893079265738788) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3342701) (lf 8560262118987189125158) (lf 4630585349)) (node (lf 7046832167) (lf 963883575726948376) (lf 7046832167) (lf 7046832167)) (node (lf 1071978770998051014) (lf 1098983323579875366) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1153054011731837160) (lf 7969660049559096819724) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973579) (lf 123156241842200) (lf 111056043720752) (lf 1140973579)) (node (lf 837769598262853778) (lf 7896071256936496496698) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777753) (lf 1004411581708681284) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 801722100888240148) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 1008908582051905594) (lf 1098979471933440056) (lf 1237015)) (node (lf 9224227824150620029098) (lf 122604673957896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1013431976714764448) (lf 1044957723190165586) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105473) (lf 8707908119275567382548) (lf 2105473) (lf 2105473))) (node (node (lf 270351) (lf 8855139796094808195088) (lf 270351) (lf 270351)) (node (lf 12027736546106338197510) (lf 81370236452884) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 6936723444023752441864) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 990899676335603748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 9002812842170206535722) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 8855220867485170778140) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7718264915) (lf 6375997488) (lf 7718264915) (lf 7718264915)) (node (lf 16309182643) (lf 8560036924712169029644) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 963877533110681628) (lf 1062968266563715120) (lf 1187857)) (node (lf 4094107669) (lf 8855401031261475225664) (lf 4094107669) (lf 4094107669)) (node (lf 138003542139091) (lf 1098986069003329604) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 7305712375291212873748) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252196339615170568) (lf 1135012670153392192) (lf 990895278289190972) (lf 84628054252196339615170568)) (node (lf 106115557187741) (lf 105012755988492) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 1044957723861254236) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 801734195516096548) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237135) (lf 9297996761853464100880) (lf 1237135) (lf 1237135)) (node (lf 15637979273) (lf 1099000914557960212) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930661) (lf 1062924286098276360) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260743) (lf 990907372917112868) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 878304191582781456) (lf 882806686598234160) (lf 1138699)) (node (lf 129754989936780) (lf 8043708243428550230044) (lf 129754989936780) (lf 129754989936780)) (node (lf 5973368853) (lf 97862910869554) (lf 5973368853) (lf 5973368853)) (node (lf 16577880279) (lf 9002857861673805905932) (lf 16577880279) (lf 16577880279))) (node (node (lf 720655664502898824) (lf 963865988708352046) (lf 8117414167024857743410) (lf 720655664502898824)) (node (lf 101717107859607) (lf 9298239990318203011150) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 1099000917913403462) (lf 6241869853) (lf 6241869853)) (node (lf 139104664527069) (lf 7231970434992514236436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111115) (lf 1080981571400237142) (lf 9002956971651933814852) (lf 14698111115)) (node (lf 1564855) (lf 945832893937762316) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 6936606350433440595976) (lf 15906709733) (lf 15906709733)) (node (lf 3375385) (lf 129749620228132) (lf 3375385) (lf 3375385))) (node (node (lf 6510092321) (lf 8855419019271705673744) (lf 6510092321) (lf 6510092321)) (node (lf 13893197963) (lf 108858027065380) (lf 13893197963) (lf 13893197963)) (node (lf 1941733) (lf 7969840191345168711688) (lf 1941733) (lf 1941733)) (node (lf 3277139) (lf 846767993437683750) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 8560136018197622521894) (lf 1204359)) (node (lf 127005875364007) (lf 864791188308672536) (lf 127005875364007) (lf 127005875364007)) (node (lf 129757137682572) (lf 129757338239012) (lf 129757137682572) (lf 129757137682572)) (node (lf 70926084186161) (lf 8560262102494514708488) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1206980094371930116) (lf 107214061027352) (lf 945863679390810160) (lf 1206980094371930116)) (node (lf 62126769446959) (lf 8855401021365870575662) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1099000916973879352) (lf 1761367) (lf 1761367)) (node (lf 15638143161) (lf 747678905225494548) (lf 15638143161) (lf 15638143161))) (node (node (lf 1946329107) (lf 1008913531129298998) (lf 8560136028093227171896) (lf 1946329107)) (node (lf 12886417590) (lf 1004393985495842824) (lf 12886417590) (lf 12886417590)) (node (lf 1843423) (lf 122610311200848) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 1062930883168305172) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682645) (lf 981863889643962384) (lf 9003056061838852423768) (lf 121506840682645)) (node (lf 680003) (lf 860288693830090772) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 828737101985251336) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 891816085010481188) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 9003056034351061729318) (lf 2483200005)) (node (lf 3825606693) (lf 1135020364117164056) (lf 3825606693) (lf 3825606693)) (node (lf 8781650092016033906830) (lf 882798991828877354) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541480) (lf 76969035464716) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3154239499) (lf 138549404860440) (lf 1062960569982206000) (lf 3154239499)) (node (lf 8929061901273685835922) (lf 8265069188806141919290) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288921) (lf 122608700489796) (lf 6510288921) (lf 6510288921)) (node (lf 16846315739) (lf 891794094777827348) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 1135009371618508858) (lf 8560280143281303289912) (lf 12282159251)) (node (lf 1548349) (lf 1004421473286946824) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1098993765584724050) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 828753594659684388) (lf 8657969249) (lf 8657969249))) (node (node (lf 778267) (lf 7084333429808762830864) (lf 778267) (lf 778267)) (node (lf 13893165191) (lf 1004418175557320724) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 8560036922513145774088) (lf 16040960235) (lf 16040960235)) (node (lf 3473729) (lf 108857020432420) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 107215269134371) (lf 828760191729549360) (lf 13355786375)) (node (lf 15772016811) (lf 8264961085922410414108) (lf 15772016811) (lf 15772016811)) (node (lf 133605361377491) (lf 122610311200816) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566565) (lf 882782497342357516) (lf 8389566565) (lf 8389566565))) (node (node (lf 26939175837705) (lf 1008913529384468508) (lf 1098999263142838320) (lf 26939175837705)) (node (lf 7852204053) (lf 9298140903429819285568) (lf 7852204053) (lf 7852204053)) (node (lf 138003407855819) (lf 122608834707526) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 8560090972305744085012) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1946378259) (lf 981897979403911246) (lf 7969939299124273365052) (lf 1946378259)) (node (lf 139100906021021) (lf 122604942131212) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 1099000919389798492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 1098971775351734308) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 8265006115321614434320) (lf 1826959) (lf 1826959)) (node (lf 127556637982856) (lf 12818186276) (lf 127556637982856) (lf 127556637982856)) (node (lf 1639378441399517284) (lf 801715505831755784) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293515) (lf 1044953867785797668) (lf 3293515) (lf 3293515)))) (node (node (node (lf 5033271307) (lf 878307490117713936) (lf 945857082320945200) (lf 5033271307)) (node (lf 91276186993368266130636814) (lf 8265105201110486532124) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7852417093) (lf 990896933328093234) (lf 7852417093) (lf 7852417093)) (node (lf 16577650871) (lf 9003001976861882023948) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970662170760) (lf 1008901984982138926) (lf 9002893911361545863218) (lf 87970662170760)) (node (lf 7010591510958326464662) (lf 8855446079352376918102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 1004418179181199434) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131228) (lf 8560136008302017871892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15944730714125) (lf 1008926176385433690) (lf 8707908145663846449220) (lf 15944730714125)) (node (lf 96716463925156082222497824) (lf 990868890211549196) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906676933) (lf 9002641686692668473352) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 882803388063301668) (lf 3375389) (lf 3375389))) (node (node (lf 12953329809) (lf 9298239956233342550032) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 5369225252) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 9002857859474782650376) (lf 7584210991) (lf 7584210991)) (node (lf 3408215) (lf 972868784883105830) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90117) (lf 3473755) (lf 7969795171841569341478) (lf 90117)) (node (lf 352291) (lf 927827290380009496) (lf 352291) (lf 352291)) (node (lf 13624713357) (lf 122609640030244) (lf 13624713357) (lf 13624713357)) (node (lf 16175194287) (lf 8560172030501967134728) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 981874338628845584) (lf 1098979471933243440) (lf 11476787339)) (node (lf 131403384971407) (lf 9298167905236374257692) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241853461) (lf 1004406083345154104) (lf 6241853461) (lf 6241853461)) (node (lf 16577798329) (lf 828743699055018004) (lf 16577798329) (lf 16577798329))) (node (node (lf 10403094675) (lf 1135014320159031342) (lf 9002983983354093436978) (lf 10403094675)) (node (lf 1515577) (lf 9298239996915272777818) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 1044946171204460618) (lf 14832853149) (lf 14832853149)) (node (lf 1056891) (lf 8117450179329202356244) (lf 1056891) (lf 1056891))) (node (node (lf 85835946946058649289785356) (lf 1080987068958376032) (lf 1098993765584617552) (lf 85835946946058649289785356)) (node (lf 106115557171361) (lf 1098955282677751820) (lf 106115557171361) (lf 106115557171361)) (node (lf 7986798663) (lf 6789068426640514777096) (lf 7986798663) (lf 7986798663)) (node (lf 3522845) (lf 1044932977064558628) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3211625) (lf 9002893904764476096550) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1008908577555300376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465414) (lf 860285396503117862) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279995991999184944) (lf 9003056017858387312648) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9731940485) (lf 107215269134360) (lf 1098986069003108400) (lf 9731940485)) (node (lf 62126769446929) (lf 8855301946572114755638) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441748167) (lf 1004418178241675324) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153056760108089528) (lf 7748380189865518874644) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 237589) (lf 864793393975787578) (lf 7969876246530466807864) (lf 237589)) (node (lf 94905178124558541550600218) (lf 1004406080123928584) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555800657) (lf 134148203995216) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023663) (lf 9002956945263654748180) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 6715317483540607893520) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 882810540257738772) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 990866690986508296) (lf 16175145191) (lf 16175145191)) (node (lf 3359031) (lf 990895278289027108) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 93463857463338) (lf 13221568645)) (node (lf 7046733833) (lf 1080983764853276696) (lf 7046733833) (lf 7046733833)) (node (lf 1513271053890756686) (lf 107758515421232) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846332147) (lf 76971182948364) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 837759151358033948) (lf 127550328799280) (lf 13892722831)) (node (lf 4094058533) (lf 7896134310629814681664) (lf 4094058533) (lf 4094058533)) (node (lf 1794139) (lf 990899676537126980) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 990873288056373268) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 963875884313002048) (lf 882808886426894396) (lf 31337759285257)) (node (lf 8389107771) (lf 1044957718224109576) (lf 8389107771) (lf 8389107771)) (node (lf 1990885) (lf 1044957723592818776) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 945847186716147748) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 9297942718657935556624) (lf 1319055) (lf 1319055)) (node (lf 15637995717) (lf 990873288258060308) (lf 15637995717) (lf 15637995717)) (node (lf 16040943787) (lf 846751500763267080) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 1044946171204288548) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 734172510832263184) (lf 97861903990832) (lf 1122313)) (node (lf 15906349227) (lf 9297996768450533867548) (lf 15906349227) (lf 15906349227)) (node (lf 981902380672499858) (lf 134155384815664) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 1062926485121531916) (lf 2023543) (lf 2023543))) (node (node (lf 82208726765350394861289480) (lf 819750800632234030) (lf 7231952437086679138354) (lf 82208726765350394861289480)) (node (lf 11363464596172407341076) (lf 8265105228598277226574) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 9224371956933029609626) (lf 990900776048754758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067049149) (lf 828743700665794580) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537361555) (lf 1080977173353726030) (lf 8560280145480326545468) (lf 10537361555)) (node (lf 1135012671898730652) (lf 1004406080392364044) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258149) (lf 1099008059235991647) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 108856349163556) (lf 3293453) (lf 3293453))) (node (node (lf 4362346525) (lf 8265069165716397735952) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694914) (lf 105015708942372) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941739) (lf 7969822176946659196936) (lf 1941739) (lf 1941739)) (node (lf 3539279) (lf 1098999263142838308) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 828753596270444582) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1134992876326060056) (lf 1466531) (lf 1466531)) (node (lf 15906611397) (lf 120959097602084) (lf 15906611397) (lf 15906611397)) (node (lf 16040911023) (lf 990866690986868744) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 1080953530431176720) (lf 103359462211632) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 9297996778346138517550) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852499013) (lf 101161445752888) (lf 7852499013) (lf 7852499013)) (node (lf 17248985273) (lf 909808493555646484) (lf 17248985273) (lf 17248985273))) (node (node (lf 14161207443) (lf 878307492667850806) (lf 9003056040948131495986) (lf 14161207443)) (node (lf 4362543159) (lf 630578720997998600) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 1098989367538212938) (lf 16980353181) (lf 16980353181)) (node (lf 1007735) (lf 9002902902068126203924) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663780156267462668) (lf 1135039060579942512) (lf 1099005860212703312) (lf 85837127663780156267462668)) (node (lf 9445602264933595545760) (lf 122605478903828) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257863) (lf 7748299118475156291592) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 101160438923300) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3195245) (lf 1098969576328790054) (lf 872488965)) (node (lf 7046750245) (lf 1008911876090232856) (lf 7046750245) (lf 7046750245)) (node (lf 113813078204559) (lf 1004421475300212774) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279994892218925104) (lf 6789068428839538032652) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1155205) (lf 117660831105048) (lf 1044943972181000240) (lf 1155205)) (node (lf 133603213631667) (lf 8265123229802647207990) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571222) (lf 1062952873400983612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615675) (lf 6567806583544469602324) (lf 8389615675) (lf 8389615675))) (node (node (lf 10000416900) (lf 963872585778118714) (lf 972878680488017976) (lf 10000416900)) (node (lf 138001394393259) (lf 909801897895477256) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095471648) (lf 990907373118521426) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958079) (lf 9002983966861419020308) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615890572) (lf 7895909104260166680592) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 1004411578487455764) (lf 1630279) (lf 1630279)) (node (lf 1974505) (lf 747672308155727880) (lf 1974505) (lf 1974505)) (node (lf 3440955) (lf 107757508788260) (lf 3440955) (lf 3440955)))) (node (node (node (lf 882786900221427845) (lf 3416479) (lf 1044928579018031146) (lf 882786900221427845)) (node (lf 7046897673) (lf 1135039055815114776) (lf 7046897673) (lf 7046897673)) (node (lf 1513271053890756624) (lf 111057050353712) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577880243) (lf 747674507178983436) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 927831143905607708) (lf 1098993765584617520) (lf 13892706439)) (node (lf 7852154917) (lf 9298086860234290741312) (lf 7852154917) (lf 7852154917)) (node (lf 104576584825608357357961242) (lf 1062957271447494724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 6789203541226405904404) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84626873552489231146975240) (lf 1008913531800387648) (lf 909830484191166524) (lf 84626873552489231146975240)) (node (lf 68723839311901) (lf 1099000913752653832) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 1098997064119607384) (lf 1990887) (lf 1990887)) (node (lf 2105537) (lf 1062940778772611108) (lf 2105537) (lf 2105537))) (node (node (lf 1269903) (lf 7600896307069098344464) (lf 1269903) (lf 1269903)) (node (lf 15637995657) (lf 1062930883168428052) (lf 15637995657) (lf 15637995657)) (node (lf 9224444023324234301610) (lf 972852292208689160) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 129749620490276) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9731907719) (lf 819744752043212816) (lf 1062947375842476080) (lf 9731907719)) (node (lf 15839232170) (lf 8265006121918684200988) (lf 15839232170) (lf 15839232170)) (node (lf 6241853523) (lf 882810542271004722) (lf 6241853523) (lf 6241853523)) (node (lf 2023655) (lf 7969822179145682452492) (lf 2023655) (lf 2023655))) (node (node (lf 82209907429036952849055752) (lf 864786796906020910) (lf 9002839868166017318962) (lf 82209907429036952849055752)) (node (lf 93696104730989123407855638) (lf 9298140911126400680014) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 1062958370959122502) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653533) (lf 8560117993903508357140) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627475) (lf 1008923975214694486) (lf 7969939303522319876164) (lf 12550627475)) (node (lf 516143) (lf 1004413776973873164) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 630578717843881992) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 118753161773092) (lf 3457297) (lf 3457297))) (node (node (lf 6509830169) (lf 8265105194513416765456) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385788735498) (lf 107764957872164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974509) (lf 7453331357280361742344) (lf 1974509) (lf 1974509)) (node (lf 3293521) (lf 765703201487142950) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 846767994779959334) (lf 1335429)) (node (lf 3691372583) (lf 1008901980485435416) (lf 3691372583) (lf 3691372583)) (node (lf 129757137682628) (lf 127550328922148) (lf 129757137682628) (lf 129757137682628)) (node (lf 62129856913457) (lf 8117513223126915891208) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1206973497100812292) (lf 89620666875928) (lf 1062952873400696880) (lf 1206973497100812292)) (node (lf 3288719377) (lf 9298023799943902789678) (lf 3288719377) (lf 3288719377)) (node (lf 12544200349672228290580) (lf 1004421476508172344) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 17248887001) (lf 990873288056274964) (lf 17248887001) (lf 17248887001))) (node (node (lf 7748434236364146507923) (lf 963877534855512118) (lf 846777890384609336) (lf 7748434236364146507923)) (node (lf 466969) (lf 105012487553032) (lf 466969) (lf 466969)) (node (lf 778331) (lf 118753631862864) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 972858889278717972) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230805) (lf 864770297587499024) (lf 9003056058540317540434) (lf 121506572230805)) (node (lf 565315) (lf 122605479002132) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 747672307484622856) (lf 16577781959) (lf 16577781959)) (node (lf 3424553) (lf 1044936275599491108) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 9002983976757023670310) (lf 1409392645)) (node (lf 3825524745) (lf 981897974504865816) (lf 3825524745) (lf 3825524745)) (node (lf 999912930287337614) (lf 1099000915765919782) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153054011731837160) (lf 8559955859918876213260) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973575) (lf 123158389325848) (lf 972888576092618800) (lf 1140973575)) (node (lf 1089973376620322978) (lf 8265006138411358617658) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510288983) (lf 909834883244310596) (lf 6510288983) (lf 6510288983)) (node (lf 16980599019) (lf 828743699055116308) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691192343) (lf 1008913531397734458) (lf 7969939296925250109496) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 945830694914506760) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005191840) (lf 1062964968028889170) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067569) (lf 9003056024455457079316) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 9297861653864642740240) (lf 778273) (lf 778273)) (node (lf 12027736550504384708614) (lf 122605479264276) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 747672310303211528) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 1044942872669356068) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 828755795293700138) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 9297942725255005323292) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6107586579) (lf 14965932080) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056519836713138) (lf 801717702841729036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9346855575561) (lf 981874339434151964) (lf 1098997064119550000) (lf 9346855575561)) (node (lf 7852236857) (lf 9298122889031309770816) (lf 7852236857) (lf 7852236857)) (node (lf 121510733439131) (lf 1099000917779185732) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 801722102901522452) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107210760) (lf 1135014321366990912) (lf 1044938474622943292) (lf 84628054252200188107210760)) (node (lf 139101174472891) (lf 76972189581324) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925315) (lf 1062970465587028060) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 846770192460890148) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 7600923328666862616592) (lf 1564823) (lf 1564823)) (node (lf 15638143113) (lf 105014500835364) (lf 15638143113) (lf 15638143113)) (node (lf 13429788193594314408036) (lf 1098953083654111240) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162443) (lf 1044950569250865188) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1006739467) (lf 864770297587589136) (lf 891813885987192880) (lf 1006739467)) (node (lf 15839232140) (lf 8265069172313467502620) (lf 15839232140) (lf 15839232140)) (node (lf 6241804357) (lf 1004418177570586674) (lf 6241804357) (lf 6241804357)) (node (lf 16577880247) (lf 972854491232206860) (lf 16577880247) (lf 16577880247))) (node (node (lf 720655664502898824) (lf 963877534318641198) (lf 8560136024794692288562) (lf 720655664502898824)) (node (lf 135802102669479) (lf 8265123247394833252438) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 111057050402890) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527037) (lf 846758099175309332) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698373275) (lf 1135024764781297750) (lf 8117540277710028996676) (lf 14698373275)) (node (lf 1564847) (lf 1004418175020449804) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 7231754255613330292744) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 134148203610148) (lf 3424537) (lf 3424537))) (node (node (lf 10805813393) (lf 9298140877041540218896) (lf 10805813393) (lf 10805813393)) (node (lf 15772377291) (lf 122608834625572) (lf 15772377291) (lf 15772377291)) (node (lf 2072813) (lf 8117414143935113560072) (lf 2072813) (lf 2072813)) (node (lf 3391829) (lf 882796790993518630) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 882796791798988838) (lf 1335431)) (node (lf 819750800901554310) (lf 963870381587218456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970471896088716) (lf 134153237332004) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129722499121) (lf 9002983960264349253640) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86321394720907) (lf 100066497314840) (lf 972885277557686320) (lf 86321394720907)) (node (lf 62125695688721) (lf 8265123225404600696878) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106587207) (lf 882808887433527356) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153056760913527000) (lf 6567788569145960087572) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1946361877) (lf 1080963977066709046) (lf 8707709980683172020280) (lf 1946361877)) (node (lf 1531963) (lf 105012487651336) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 127550328922192) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 1098959680724140052) (lf 2105535) (lf 2105535))) (node (node (lf 103914386137229) (lf 1008885487810838544) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 828743701672427540) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 846751500763168776) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 909830483788398628) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3506545) (lf 801734195516145706) (lf 4630683653)) (node (lf 3288637449) (lf 981902372551442456) (lf 3288637449) (lf 3288637449)) (node (lf 62128917192783) (lf 122607492284464) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663525096) (lf 801717702841630732) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5301985295) (lf 138551552344088) (lf 1098989367538040880) (lf 5301985295)) (node (lf 4094107699) (lf 8265105217603160948794) (lf 4094107699) (lf 4094107699)) (node (lf 15101272279) (lf 945863680263340100) (lf 15101272279) (lf 15101272279)) (node (lf 16846315707) (lf 909808493555744788) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 1135014320964337722) (lf 8707854095871248138296) (lf 14429642899)) (node (lf 4362575931) (lf 990866691188293640) (lf 4362575931) (lf 4362575931)) (node (lf 876647) (lf 1099000918718709842) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 846767993437601828) (lf 8657969217) (lf 8657969217))) (node (node (lf 188431) (lf 7600842263873569800208) (lf 188431) (lf 188431)) (node (lf 15503909063) (lf 972882532805312532) (lf 15503909063) (lf 15503909063)) (node (lf 16846266603) (lf 8707610875103090622472) (lf 16846266603) (lf 16846266603)) (node (lf 3506497) (lf 972886377069330468) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 117658683621443) (lf 846774590507466800) (lf 11208351879)) (node (lf 12550758539) (lf 7084387479601361141788) (lf 12550758539) (lf 12550758539)) (node (lf 120410953375891) (lf 127556167467056) (lf 120410953375891) (lf 120410953375891)) (node (lf 1024117) (lf 76971183046668) (lf 1024117) (lf 1024117))) (node (node (lf 44531361882121) (lf 1080953531236483100) (lf 1062977062656868400) (lf 44531361882121)) (node (lf 4093943829) (lf 8855446067257749012544) (lf 4093943829) (lf 4093943829)) (node (lf 120410684874907) (lf 945864779774967878) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 9002812830075578630164) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1946378251) (lf 981897981551394894) (lf 9002956967253887303740) (lf 1946378251)) (node (lf 12953559197) (lf 860285394758287372) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 1062977062656868447) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 97859890708516) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627507527822) (lf 8855301925681393827856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1044953874094915720) (lf 6375735332) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1639378441600868452) (lf 8560090965708674318344) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3342667) (lf 1062968266563715108) (lf 3342667) (lf 3342667)))) (node (node (node (lf 5033517067) (lf 927831143100301328) (lf 972878680487821360) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 8265123215508996046876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5570600981) (lf 1004423675128807474) (lf 5570600981) (lf 5570600981)) (node (lf 16577896681) (lf 747678904554389524) (lf 16577896681) (lf 16577896681))) (node (node (lf 87970662154376) (lf 1008913530592428078) (lf 9002902918560800620594) (lf 87970662154376)) (node (lf 9076653869361651925158) (lf 9298167937122211463254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 972888576562495562) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131196) (lf 9002857866071852417044) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 33537050976269) (lf 1080983768276009050) (lf 9003056050843736145988) (lf 33537050976269)) (node (lf 96718788228421268288241712) (lf 1004423672578670604) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 666607514057605128) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 891810587452260388) (lf 3391773) (lf 3391773))) (node (node (lf 15100813457) (lf 783712100156669976) (lf 15100813457) (lf 15100813457)) (node (lf 129207314768011) (lf 6375997476) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449731119) (lf 882780299124572168) (lf 7449731119) (lf 7449731119)) (node (lf 3424599) (lf 990883183661023270) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 9002812839971183280166) (lf 286725)) (node (lf 417827) (lf 981870486713761816) (lf 417827) (lf 417827)) (node (lf 15906611403) (lf 118760074313764) (lf 15906611403) (lf 15906611403)) (node (lf 16040943823) (lf 9002893888271801679880) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 981891930814890000) (lf 882808885621522480) (lf 11476885643)) (node (lf 131403384938639) (lf 9298239962830412316700) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852466245) (lf 882806688410271800) (lf 7852466245) (lf 7852466245)) (node (lf 16577667257) (lf 846758097832935444) (lf 16577667257) (lf 16577667257))) (node (node (lf 12013707411) (lf 837769597188259894) (lf 8560280139982768406578) (lf 12013707411)) (node (lf 4362543159) (lf 9298240000213807661152) (lf 4362543159) (lf 4362543159)) (node (lf 139103053766813) (lf 1044957722653294666) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056887) (lf 8560172037099036901396) (lf 1056887) (lf 1056887))) (node (node (lf 85837127537679366701088780) (lf 1135030262339436640) (lf 1044953867785797712) (lf 85837127537679366701088780)) (node (lf 141300197728441) (lf 1099000914021089292) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 6936642379230459625480) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 1098976173398310948) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3228009) (lf 8560199068592405823526) (lf 1597587)) (node (lf 3288653861) (lf 927847081589604376) (lf 3288653861) (lf 3288653861)) (node (lf 100949364644900102929465358) (lf 860288695038050342) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225344864161882050265136) (lf 9003074032256896827400) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10537279629) (lf 113260637044760) (lf 108857020432432) (lf 10537279629)) (node (lf 1466419) (lf 8265069186607118663734) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1004421476776607804) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153055660596461752) (lf 7969741118750436147220) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 85771907383428) (lf 878307492936286266) (lf 8560172056890246201400) (lf 85771907383428)) (node (lf 103916399648939) (lf 882780300131205128) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095537232) (lf 134155384815696) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023647) (lf 8117540251321749930004) (lf 2023647) (lf 2023647))) (node (node (lf 8117288054694580748428) (lf 6862891436130552741904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221259480481796) (lf 882786897200971796) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145191) (lf 1044909887320260616) (lf 16175145191) (lf 16175145191)) (node (lf 3424567) (lf 1044938474622779428) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 945849385739485226) (lf 10000375941)) (node (lf 3825606665) (lf 1135026961187029016) (lf 3825606665) (lf 3825606665)) (node (lf 1513262256791076880) (lf 122608700391472) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16443662547) (lf 972854491231846412) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 864780749122306076) (lf 129749620490288) (lf 11745222795)) (node (lf 4094058517) (lf 8043708263219759530048) (lf 4094058517) (lf 4094058517)) (node (lf 51133398278219) (lf 1004423676336767044) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 1044916484390125588) (lf 2072701) (lf 2072701))) (node (node (lf 48929945329673) (lf 963877535526600768) (lf 7748515319844572790844) (lf 48929945329673)) (node (lf 68723570860061) (lf 1062924286098661384) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 1062968266563772504) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 972868784883023908) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 6863008529720864587792) (lf 1564833) (lf 1564833)) (node (lf 13356277897) (lf 1004423673115541524) (lf 13356277897) (lf 13356277897)) (node (lf 16846250187) (lf 882780298319101960) (lf 16846250187) (lf 16846250187)) (node (lf 3227973) (lf 118753162035236) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1140924423) (lf 878287698908119056) (lf 972875381952888880) (lf 1140924423)) (node (lf 15906201741) (lf 7600923335263932383260) (lf 15906201741) (lf 15906201741)) (node (lf 1089988771729391762) (lf 1004403883919212594) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896983) (lf 1098955282677366796) (lf 7986896983) (lf 7986896983))) (node (node (lf 82209907429028706310520840) (lf 878301994572759086) (lf 828760193340211250) (lf 82209907429028706310520840)) (node (lf 11363716799950966112276) (lf 8855401038958056620110) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9224371956382669815962) (lf 1004423676470984774) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 7748461254658811691028) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361547) (lf 1135020366734786638) (lf 9003002003250161090620) (lf 10537361547)) (node (lf 532543) (lf 882782499154460684) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1099008066416705644) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 111055640854564) (lf 3326221) (lf 3326221))) (node (node (lf 6509830173) (lf 8855364976076177129488) (lf 6509830173) (lf 6509830173)) (node (lf 12175256455500754599946) (lf 122607894986788) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177957) (lf 8560117987306438590472) (lf 16175177957) (lf 16175177957)) (node (lf 3178833) (lf 1062977062656868388) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7969822193439333613606) (lf 1106053)) (node (lf 303109) (lf 837765192095219736) (lf 303109) (lf 303109)) (node (lf 14832672909) (lf 120952655151140) (lf 14832672909) (lf 14832672909)) (node (lf 16040714415) (lf 1044909887320621064) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 1080971122617221136) (lf 972880879511109680) (lf 1155085)) (node (lf 1071961176664227982) (lf 7600923345159537033262) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241689621) (lf 122607895183416) (lf 6241689621) (lf 6241689621)) (node (lf 16443580633) (lf 81369229459476) (lf 16443580633) (lf 16443580633))) (node (node (lf 12013756563) (lf 927841589735833654) (lf 7231970454783723536440) (lf 12013756563)) (node (lf 3825655833) (lf 1004379691844468744) (lf 3825655833) (lf 3825655833)) (node (lf 1135030266232520860) (lf 1099000918181838922) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007727) (lf 7748542319452104507412) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736230924) (lf 702640708586242064) (lf 8117540285406610391122) (lf 85837127663781805736230924)) (node (lf 1153027620231151776) (lf 860278798225293332) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257831) (lf 7969660047360073564168) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 945857082320945188) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 8560235097389424853030) (lf 1409359877)) (node (lf 3825606695) (lf 1080969471201902616) (lf 3825606695) (lf 3825606695)) (node (lf 131405532717199) (lf 1004423674323501094) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107241) (lf 7231790286609372577804) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286285) (lf 119857706909720) (lf 1062958370958917680) (lf 1286285)) (node (lf 133602945163411) (lf 9298140897932261146678) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061472918) (lf 1099000917242314812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255332443) (lf 7969759133148945661972) (lf 8255332443) (lf 8255332443))) (node (node (lf 85771907383428) (lf 981886984287633466) (lf 1044936275599687736) (lf 85771907383428)) (node (lf 102816351084699) (lf 1004413776705437704) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471083827036192) (lf 1004423677276291154) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1827007) (lf 8560280123490093989908) (lf 1827007) (lf 1827007))) (node (node (lf 270363) (lf 8043483056850111528976) (lf 270363) (lf 270363)) (node (lf 12027736550504854511682) (lf 909808494965243924) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 6567788562548890320904) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 945863679390810148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1062942977795948586) (lf 1105927)) (node (lf 10920724719606016802824) (lf 6862972507520915324956) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1728595) (lf 122609103093808) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 747674509326467084) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 927848736091652124) (lf 990910671452045360) (lf 13892968591)) (node (lf 7852154901) (lf 8043744292016778559552) (lf 7852154901) (lf 7852154901)) (node (lf 104576584825608357357895706) (lf 1062972120760156228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 6936777493816350752788) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84628054144109948558278664) (lf 1080969474624847936) (lf 7969903270327254335548) (lf 84628054144109948558278664)) (node (lf 8389107741) (lf 860268902083624972) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 1099000919121363032) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 1098969576328445988) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564827) (lf 8264979093723850162192) (lf 1564827) (lf 1564827)) (node (lf 15638143173) (lf 1098983322371915796) (lf 15638143173) (lf 15638143173)) (node (lf 1941613) (lf 990866690986606600) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 134148203872292) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9731907717) (lf 878301992559493136) (lf 1098976173398310960) (lf 9731907717)) (node (lf 15839084684) (lf 8855301932278463594524) (lf 15839084684) (lf 15839084684)) (node (lf 5973368901) (lf 882803389875388466) (lf 5973368901) (lf 5973368901)) (node (lf 2023639) (lf 8560117989505461846028) (lf 2023639) (lf 2023639))) (node (node (lf 79724190736521) (lf 878307492130979886) (lf 846774591849726002) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 8855446074954330406990) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 1062972120894373958) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653501) (lf 8707691946493453205524) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111123) (lf 1008923977362178134) (lf 8117513256112264724548) (lf 14698111123)) (node (lf 1581247) (lf 76972189941772) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 6567671468958578475016) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 120952453464100) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 8855401004873196158992) (lf 4362346513) (lf 4362346513)) (node (lf 14698537163) (lf 107758515421220) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 846751502105542664) (lf 16980484325) (lf 16980484325)) (node (lf 3342673) (lf 801731996492890150) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 7969840207837843128358) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1080959575597105176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120959836651660) (lf 127558314950692) (lf 120959836651660) (lf 120959836651660)) (node (lf 62129722695761) (lf 9002956938666584981512) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1206980094371930122) (lf 107212852920344) (lf 1098981670956531760) (lf 1206980094371930122)) (node (lf 7583703087) (lf 8265069182209072152622) (lf 7583703087) (lf 7583703087)) (node (lf 12544308438262711205908) (lf 1004423675531460664) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 17248886969) (lf 1044916484390027284) (lf 17248886969) (lf 17248886969))) (node (node (lf 1220629) (lf 981884785264377910) (lf 7969840217733447778360) (lf 1220629)) (node (lf 4362543129) (lf 74773166325768) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 122610042732624) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 990873288056635412) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 927820693310210064) (lf 9003002018643323879512) (lf 88521223348365)) (node (lf 581699) (lf 860285395295158292) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 74770012209160) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 1098979471933243428) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 8560280133385698639910) (lf 2483134469)) (node (lf 7046897703) (lf 1008919572671741976) (lf 7046897703) (lf 7046897703)) (node (lf 1071978770998050958) (lf 93464864096298) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507124990184) (lf 9002677717688710758412) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3154255887) (lf 131952334995480) (lf 990902974870536240) (lf 3154255887)) (node (lf 1089971177395601554) (lf 8855301948771138011194) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973401625) (lf 1004413780731969604) (lf 5973401625) (lf 5973401625)) (node (lf 16980599003) (lf 846758097833033748) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 1080966176089964602) (lf 9002956965054864048184) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 1004418174752014344) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 1062972121699680338) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067553) (lf 91262686642212) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 6715398548333900709904) (lf 221207) (lf 221207)) (node (lf 14430101703) (lf 945860935041040404) (lf 14430101703) (lf 14430101703)) (node (lf 8255266859) (lf 7969741112153366380552) (lf 8255266859) (lf 8255266859)) (node (lf 3408193) (lf 1062957271447273508) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 8117414162626811232298) (lf 10134560903)) (node (lf 12550791339) (lf 6863008536317934354460) (lf 12550791339) (lf 12550791339)) (node (lf 63227757748243) (lf 115455096930352) (lf 63227757748243) (lf 63227757748243)) (node (lf 2007157) (lf 828739301008605196) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854093) (lf 981891931620196380) (lf 1044956066809086000) (lf 26939175854093)) (node (lf 3825508373) (lf 8265123235300205346880) (lf 3825508373) (lf 3825508373)) (node (lf 138003542139083) (lf 909835982755938374) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 7748434233061047418900) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107194376) (lf 963883580894396494) (lf 1062952873400860732) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 122604942032908) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 1062972122370768988) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 93463857414180) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 7896071233846752313360) (lf 1826967) (lf 1826967)) (node (lf 127557845958852) (lf 122606686879780) (lf 127557845958852) (lf 127557845958852)) (node (lf 1639371844329750628) (lf 6789203534629336137736) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195211) (lf 1098993765584617508) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1812045835) (lf 864780748316999696) (lf 909828284765110320) (lf 1812045835)) (node (lf 1433647) (lf 8855364982673246896156) (lf 1433647) (lf 1433647)) (node (lf 7852499027) (lf 972882534818578482) (lf 7852499027) (lf 7852499027)) (node (lf 16577781975) (lf 990868890010124300) (lf 16577781975) (lf 16577781975))) (node (node (lf 79724123619464) (lf 981880387217866798) (lf 9002857882564526833714) (lf 79724123619464)) (node (lf 100617327796375) (lf 8855419057754612645974) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 122609103142986) (lf 8389402717) (lf 8389402717)) (node (lf 139104664395965) (lf 7748479269057321205780) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8043618171440365453450) (lf 1135024766928781398) (lf 9002983993249698086980) (lf 8043618171440365453450)) (node (lf 1581121) (lf 972854491702034444) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 7969624018563054534664) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 828760191729549348) (lf 3490073) (lf 3490073))) (node (node (lf 12953329821) (lf 8855446040869469945872) (lf 12953329821) (lf 12953329821)) (node (lf 14698504331) (lf 111057050353700) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 8560136001704948105224) (lf 1957999) (lf 1957999)) (node (lf 3424597) (lf 91264834207782) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 7748515307749944885286) (lf 1597575)) (node (lf 1035927981531652258) (lf 1008906378532012056) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129757137633420) (lf 134148203995172) (lf 129757137633420) (lf 129757137633420)) (node (lf 70926084153393) (lf 8560280116893024223240) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 9731940491) (lf 107214597963800) (lf 990899676335603760) (lf 9731940491)) (node (lf 4362477585) (lf 8855419035764380090414) (lf 4362477585) (lf 4362477585)) (node (lf 65426780905495) (lf 1004411581171810364) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153056760913526968) (lf 6789149498030877360148) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1946361877) (lf 1080971125167358006) (lf 9002857885863061717048) (lf 1946361877)) (node (lf 33539064487979) (lf 122604673695752) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 127558314950736) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 7969939277134040809492) (lf 2056439) (lf 2056439))) (node (node (lf 121506572181645) (lf 1080943082922508304) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 1004403881905946644) (lf 1630403) (lf 1630403)) (node (lf 7584161895) (lf 882780298319003656) (lf 7584161895) (lf 7584161895)) (node (lf 3440943) (lf 103359462211620) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630814725) (lf 3539313) (lf 828755793683021866) (lf 4630814725)) (node (lf 7046832165) (lf 1008923970718318616) (lf 7046832165) (lf 7046832165)) (node (lf 53331750412305) (lf 105015708942384) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 828739301008506892) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 783715955829489692) (lf 115454224498736) (lf 9731956875)) (node (lf 3825623077) (lf 8265123232001670463546) (lf 3825623077) (lf 3825623077)) (node (lf 15101272279) (lf 1004418178778546244) (lf 15101272279) (lf 15101272279)) (node (lf 16846250203) (lf 81369229557780) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 927847081589604387) (lf 9003002001051137835064) (lf 12282159239)) (node (lf 35738222026781) (lf 1004423672310235144) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 990910671653404760) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 882796790993436708) (lf 8657838145) (lf 8657838145))) (node (node (lf 86441664369572614215221262) (lf 7895990169053459496976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14430036103) (lf 972858889748545556) (lf 14430036103) (lf 14430036103)) (node (lf 15906726091) (lf 9002758780282980319240) (lf 15906726091) (lf 15906726091)) (node (lf 3522881) (lf 1044943972181000228) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 119857706909763) (lf 882803388063301680) (lf 13355835527)) (node (lf 15772115115) (lf 7896044218846057807900) (lf 15772115115) (lf 15772115115)) (node (lf 133605092909203) (lf 127550328922160) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549875) (lf 972854491231944716) (lf 16980549875) (lf 16980549875))) (node (node (lf 44533509398541) (lf 1080971123422527516) (lf 1099005860212703280) (lf 44533509398541)) (node (lf 7852236837) (lf 9298167925027583557696) (lf 7852236837) (lf 7852236837)) (node (lf 9224371956933029675210) (lf 1004418178912763974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245757) (lf 6936804515414115024916) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959660571) (lf 1008919577168183374) (lf 8117540273311982485564) (lf 3959660571)) (node (lf 16980123837) (lf 1004400582834143244) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 1062977070374420584) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 101158828245028) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 9298023783451228373008) (lf 1318945) (lf 1318945)) (node (lf 127557845958792) (lf 14965669924) (lf 127557845958792) (lf 127557845958792)) (node (lf 16175177963) (lf 9002812823478508863496) (lf 16175177963) (lf 16175177963)) (node (lf 3359055) (lf 1098997064119549988) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597722763) (lf 927848735286345744) (lf 990893079265738800) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 8855419025868775440412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852417045) (lf 1044957721042681906) (lf 7852417045) (lf 7852417045)) (node (lf 16577896665) (lf 765693303332306964) (lf 16577896665) (lf 16577896665))) (node (node (lf 1204243) (lf 1080959579020197934) (lf 1044932977064804402) (lf 1204243)) (node (lf 9076653869361651925142) (lf 9298239994716249522262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441861148) (lf 1004421477716131914) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513899808129212) (lf 882786896194338836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129237020685) (lf 1135026963804553306) (lf 9003074065242245660740) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 1044912086343999500) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1099008067021611204) (lf 6124985639985762959368) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440925) (lf 97861903990820) (lf 3440925) (lf 3440925))) (node (node (lf 15101075617) (lf 819740897712504856) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 14965932068) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 7748515291257270468616) (lf 16175194347) (lf 16175194347)) (node (lf 3359067) (lf 1044926379994775590) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 6936804525309719674918) (lf 548869)) (node (lf 1368227) (lf 1008892084880637976) (lf 1368227) (lf 1368227)) (node (lf 14832722061) (lf 118753631862820) (lf 14832722061) (lf 14832722061)) (node (lf 16040943791) (lf 945830694042075144) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 1008895936393117712) (lf 891816085010481200) (lf 13624369291)) (node (lf 855780147877691534) (lf 8855256906177794457646) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5973254165) (lf 1004410481391730744) (lf 5973254165) (lf 5973254165)) (node (lf 17248985321) (lf 882786895388770324) (lf 17248985321) (lf 17248985321))) (node (node (lf 14161191059) (lf 878304194132918326) (lf 9003001997752602951730) (lf 14161191059)) (node (lf 466999) (lf 105013293342740) (lf 466999) (lf 466999)) (node (lf 16980386013) (lf 1062960569982378058) (lf 16980386013) (lf 16980386013)) (node (lf 1056879) (lf 9002893894868871446548) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280084) (lf 1135030264486920288) (lf 1062968266563715152) (lf 85837127663781805736280084)) (node (lf 869299194305118368) (lf 105013292859412) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040927463) (lf 7231790284410349322248) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 846777889042399268) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 990883183661285414) (lf 7158066364012550996100)) (node (lf 3825524773) (lf 963875879145439256) (lf 3825524773) (lf 3825524773)) (node (lf 100949364644900102929432590) (lf 1004410480183771174) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991998988336) (lf 666609713080860684) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10537279629) (lf 113262784528408) (lf 972886377069330480) (lf 10537279629)) (node (lf 3959873587) (lf 8265105215404137693238) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 1004423675799896124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 8560036929110215540756) (lf 2056315) (lf 2056315))) (node (node (lf 85771907383428) (lf 927843788759089210) (lf 9002893914660080746552) (lf 85771907383428)) (node (lf 103916399648923) (lf 891787499385962504) (lf 103916399648923) (lf 103916399648923)) (node (lf 106389051217826615441096736) (lf 972892974609006674) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2023615) (lf 8560262109091584475156) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615939724) (lf 7084252365015470014480) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1876165) (lf 1004410478975811604) (lf 1876165) (lf 1876165)) (node (lf 1908967) (lf 1062924286098178056) (lf 1908967) (lf 1908967)) (node (lf 3506487) (lf 1062952873400696868) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 972870983906361386) (lf 13221601413)) (node (lf 7046897713) (lf 1080987063388209176) (lf 7046897713) (lf 7046897713)) (node (lf 1513271052884099088) (lf 108858027065392) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662515) (lf 1044912086343516172) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 864776894858919964) (lf 134148203872304) (lf 13892706443)) (node (lf 7852236851) (lf 8265069192104676802624) (lf 7852236851) (lf 7852236851)) (node (lf 104576584825608357357961290) (lf 1044942872669577284) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 1062930883168043028) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48932092846101) (lf 981891934036115520) (lf 7969876248729490063420) (lf 48932092846101)) (node (lf 4362575901) (lf 1062972116733624328) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 1062972122102333528) (lf 1876131) (lf 1876131)) (node (lf 2105585) (lf 990883183660941348) (lf 2105585) (lf 2105585))) (node (node (lf 1826977) (lf 7084369458605781860368) (lf 1826977) (lf 1826977)) (node (lf 15638143175) (lf 1044916484390510612) (lf 15638143175) (lf 15638143175)) (node (lf 16846250155) (lf 74772159791112) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 120952453726244) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1140924421) (lf 783715955024183312) (lf 990889780730806320) (lf 1140924421)) (node (lf 15906349197) (lf 7896071240443822080028) (lf 15906349197) (lf 15906349197)) (node (lf 1089990970752647314) (lf 860290894866645042) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 6936777489418304241676) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849072140) (lf 837765199141748782) (lf 7969822200036403380274) (lf 82209907429036952849072140)) (node (lf 11363716799950563344404) (lf 8265123242996786741326) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1810525) (lf 1044943972181205062) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 7969822183543728963604) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550643867) (lf 1135020368882270286) (lf 8707908141265799938108) (lf 12550643867)) (node (lf 516155) (lf 891789698409218060) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 5460866824533992112136) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 5369102372) (lf 3375377) (lf 3375377))) (node (node (lf 2214797329) (lf 9298086833846011674640) (lf 2214797329) (lf 2214797329)) (node (lf 12175328513094792527882) (lf 105015977410596) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980517101) (lf 9002839845076273135624) (lf 16980517101) (lf 16980517101)) (node (lf 3211601) (lf 1099005860212703268) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 8560118003799113007142) (lf 1138821)) (node (lf 827429) (lf 864786790262095896) (lf 827429) (lf 827429)) (node (lf 15906414733) (lf 122610311200804) (lf 15906414733) (lf 15906414733)) (node (lf 8855513644349823500462) (lf 1098953083654373384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559941) (lf 1134996725959720976) (lf 990895278289027120) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 8265006131814288850990) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852498965) (lf 1004418177973239864) (lf 7852498965) (lf 7852498965)) (node (lf 16443580601) (lf 945837291111481364) (lf 16443580601) (lf 16443580601))) (node (node (lf 14161240211) (lf 927848737836482614) (lf 7305757431078695960632) (lf 14161240211)) (node (lf 532537) (lf 666607518017028104) (lf 532537) (lf 532537)) (node (lf 1826911) (lf 115455096930384) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 7969903248337021779988) (lf 1007711) (lf 1007711))) (node (node (lf 86322065875085) (lf 783705503086870544) (lf 9002984000946279481426) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 1004393986301149204) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 8559955857719852957704) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 972878680487821348) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 9002956955159259398182) (lf 2483101701)) (node (lf 3288653833) (lf 1135012667535654936) (lf 3288653833) (lf 3288653833)) (node (lf 131405532684431) (lf 1044957720237375526) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419347177) (lf 666609716033650700) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171471) (lf 119859854393368) (lf 1098987168514752560) (lf 1171471)) (node (lf 133603213598867) (lf 7600923351756606799930) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 891820484734795844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 9002776801278559600660) (lf 8255135803) (lf 8255135803))) (node (node (lf 10470203524) (lf 981891933633462330) (lf 1062950674377605176) (lf 10470203524)) (node (lf 7010609527555859234970) (lf 74773166686216) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564942040) (lf 1044950569250971730) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445859000902036996286) (lf 9003001981259928535060) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270359) (lf 8264843985735028801552) (lf 270359) (lf 270359)) (node (lf 12027664488512300269574) (lf 1004413777510744084) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 6789149491433807593480) (lf 7449976939) (lf 7449976939)) (node (lf 3522875) (lf 972885277557686308) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 1098971775351783466) (lf 4764803079)) (node (lf 1400875) (lf 7084333436405832597532) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 12818448432) (lf 6107619411) (lf 6107619411)) (node (lf 16846315699) (lf 7969741114352389636108) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 963859940924637212) (lf 1044953867785797680) (lf 7600842263877932630150)) (node (lf 4094107685) (lf 8265105220901695832128) (lf 4094107685) (lf 4094107685)) (node (lf 121510733439179) (lf 1098986074036666436) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 7231925398996240449556) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054252200188107210772) (lf 1080971125838446656) (lf 8560199080687033729084) (lf 84628054252200188107210772)) (node (lf 12953559227) (lf 666609717040283660) (lf 12953559227) (lf 12953559227)) (node (lf 1892515) (lf 1044956066809110620) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 93461709930532) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826971) (lf 8855274904083629555728) (lf 1826971) (lf 1826971)) (node (lf 14564237449) (lf 1098959680724262932) (lf 14564237449) (lf 14564237449)) (node (lf 68727060930667) (lf 1044909887320358920) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227975) (lf 972892974139195428) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79174032212100) (lf 837759150552727568) (lf 846777889042399280) (lf 79174032212100)) (node (lf 129754989936780) (lf 9298023790048298139676) (lf 129754989936780) (lf 129754989936780)) (node (lf 7852466259) (lf 1004410480989077554) (lf 7852466259) (lf 7852466259)) (node (lf 2023607) (lf 846753701128798220) (lf 2023607) (lf 2023607))) (node (node (lf 88520417976457) (lf 927837191689322542) (lf 7969840214434912895026) (lf 88520417976457)) (node (lf 101717107957927) (lf 9298167932724164952142) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369947) (lf 1098987168514957382) (lf 8389369947) (lf 8389369947)) (node (lf 141304224522429) (lf 9002839851673342902292) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627467) (lf 1080981569252753494) (lf 8560235113882099269700) (lf 12550627467)) (node (lf 1564859) (lf 122604942393356) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 6789032397843495747592) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 127550328537124) (lf 3522833) (lf 3522833))) (node (node (lf 6509830161) (lf 8265123208911926280208) (lf 6509830161) (lf 6509830161)) (node (lf 15772278987) (lf 122608700391460) (lf 15772278987) (lf 15772278987)) (node (lf 16980484325) (lf 7748479262460251439112) (lf 16980484325) (lf 16980484325)) (node (lf 3162451) (lf 828753594659766310) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 8117414160427787976742) (lf 1138823)) (node (lf 100617059360903) (lf 1135002771930857496) (lf 100617059360903) (lf 100617059360903)) (node (lf 129755929673868) (lf 129749620613156) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129722695729) (lf 8117540244724680163336) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1206980094170578948) (lf 95668450738200) (lf 107757508788272) (lf 1206980094170578948)) (node (lf 35737416622097) (lf 8265105211006091182126) (lf 35737416622097) (lf 35737416622097)) (node (lf 12544308438262711091220) (lf 1044957721445335096) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 17248755897) (lf 1098959680723779604) (lf 17248755897) (lf 17248755897))) (node (node (lf 1677893651) (lf 1008906383028650038) (lf 8117414170323392626744) (lf 1677893651)) (node (lf 12953526455) (lf 122604673597448) (lf 12953526455) (lf 12953526455)) (node (lf 778319) (lf 120952655151184) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 1044916484390387732) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638229) (lf 963849490866044944) (lf 8707908156658962727000) (lf 103914654638229)) (node (lf 614467) (lf 1004400583371014164) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 801715503818375176) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 882808885621522468) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 8707908129171172032550) (lf 4630618117)) (node (lf 7046750217) (lf 1080977167783411736) (lf 7046750217) (lf 7046750217)) (node (lf 1071978770998018190) (lf 846770194809847850) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541484) (lf 747674506507878412) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301739535) (lf 131954482479128) (lf 1044946171204288560) (lf 5301739535)) (node (lf 1089973376418857106) (lf 9298023806540972556346) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332287348761) (lf 107758515519556) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980598971) (lf 882786895388868628) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 1080971125435793466) (lf 9002983986652628320312) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 972852292678778888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564909216) (lf 1098993770618060882) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067521) (lf 801731996492808228) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 6862972500923845558288) (lf 221199) (lf 221199)) (node (lf 15503843527) (lf 945837291984273428) (lf 15503843527) (lf 15503843527)) (node (lf 7181262891) (lf 8117315064743311228936) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 1098986069003108388) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 9003001993354556440618) (lf 11208302727)) (node (lf 11745452171) (lf 7084369465202851627036) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020456222074355730) (lf 118753631862832) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566579) (lf 846753699786522636) (lf 8389566579) (lf 8389566579))) (node (node (lf 26939175854089) (lf 1008895937198424092) (lf 1062970465587003440) (lf 26939175854089)) (node (lf 7852204069) (lf 8855419045659984740416) (lf 7852204069) (lf 7852204069)) (node (lf 138003542139035) (lf 108858027147334) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792886373586534460) (lf 7969795161945964691476) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269787) (lf 963883583041880142) (lf 1098981670956695612) (lf 1269787)) (node (lf 16980091067) (lf 76972189679628) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 1098999263142862940) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 972870983906312228) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 8043645186436697161744) (lf 1564815) (lf 1564815)) (node (lf 118760544960648) (lf 122606955348004) (lf 118760544960648) (lf 118760544960648)) (node (lf 1639378441600868458) (lf 6936777487219280986120) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244363) (lf 990910671452045348) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2885787659) (lf 864770297789153296) (lf 101160438923312) (lf 2885787659)) (node (lf 26941189349415) (lf 8043744272225569259548) (lf 26941189349415) (lf 26941189349415)) (node (lf 6241804309) (lf 1004421476105519154) (lf 6241804309) (lf 6241804309)) (node (lf 16577781943) (lf 1062926485121794060) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970662170764) (lf 981891932828155950) (lf 7969876243231931924530) (lf 87970662170764)) (node (lf 135801968418983) (lf 9298140915524447191126) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 945866978798223434) (lf 6510321693) (lf 6510321693)) (node (lf 139104127525053) (lf 7969840197942238478356) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1286173) (lf 1008926174237950042) (lf 9003002007648207601732) (lf 1286173)) (node (lf 35738222010417) (lf 1004421473555382284) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 8559919828922833928200) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 846774590507466788) (lf 3522841) (lf 3522841))) (node (node (lf 15100813469) (lf 9298167898639304491024) (lf 15100813469) (lf 15100813469)) (node (lf 15772246155) (lf 122609103093796) (lf 15772246155) (lf 15772246155)) (node (lf 7584211023) (lf 8707709954294892953608) (lf 7584211023) (lf 7584211023)) (node (lf 3359063) (lf 945847186716229670) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 7969876236634862157862) (lf 1204363)) (node (lf 1035923583015338118) (lf 1080963973643681816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 134155384815652) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 9003001974662858768392) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537246859) (lf 107214866432024) (lf 1044942872669356080) (lf 10537246859)) (node (lf 7583834161) (lf 8855446057362144362542) (lf 7583834161) (lf 7583834161)) (node (lf 103366625961301253300994070) (lf 909830485197799484) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153056760913395896) (lf 7231871355800711905300) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1677893637) (lf 1135007172595253302) (lf 882806687403638840) (lf 1677893637)) (node (lf 94902964506261946789871642) (lf 1004400582565707784) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 129749620613200) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 8117513229723985657876) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730837) (lf 1134986279256260624) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 860290892853379092) (lf 1663171) (lf 1663171)) (node (lf 7584161893) (lf 74772159692808) (lf 7584161893) (lf 7584161893)) (node (lf 3457327) (lf 945859281344233508) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 846770192460939306) (lf 9463472261)) (node (lf 3825508361) (lf 1080981565829988376) (lf 3825508361) (lf 3825508361)) (node (lf 62127843434513) (lf 122607894986800) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 846753699786424332) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 819744752848519196) (lf 118753162035248) (lf 9731956871)) (node (lf 3825623061) (lf 9298167921729048674362) (lf 3825623061) (lf 3825623061)) (node (lf 1777879) (lf 972885278027612228) (lf 1777879) (lf 1777879)) (node (lf 16846250171) (lf 945837291111579668) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 927847087293972544) (lf 8707908139066776682552) (lf 14429642887)) (node (lf 68723839311931) (lf 1044940126038065160) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 1004423677678944344) (lf 1892581) (lf 1892581)) (node (lf 2105597) (lf 909818389160312868) (lf 2105597) (lf 2105597))) (node (node (lf 1319067) (lf 8264925050528321617936) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 1004421474092253204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 801715503818473480) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 1098987168514752548) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 89619861536784) (lf 891810587452260400) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 8264979100320919928860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361344659) (lf 129749620613168) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980549861) (lf 990868890009862156) (lf 16980549861) (lf 16980549861))) (node (node (lf 44533509398537) (lf 1134996726765027356) (lf 1099008059235991600) (lf 44533509398537)) (node (lf 7852236821) (lf 9298239982621621616704) (lf 7852236821) (lf 7852236821)) (node (lf 8191345281055680184474) (lf 972886377539240006) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 7231952420594004721684) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107144219) (lf 1008919579315667022) (lf 8707836083671761879100) (lf 6107144219)) (node (lf 139101174472861) (lf 828739303625916428) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852597349) (lf 1099005860212703327) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 103358119936036) (lf 3318163) (lf 3318163))) (node (node (lf 2214830105) (lf 7896134284241535614992) (lf 2214830105) (lf 2214830105)) (node (lf 127557845942408) (lf 105015306240036) (lf 127557845942408) (lf 127557845942408)) (node (lf 16980484331) (lf 6936804508817045258248) (lf 16980484331) (lf 16980484331)) (node (lf 3457359) (lf 1044956066809085988) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10403029131) (lf 963859940119330832) (lf 1044936275599491120) (lf 10403029131)) (node (lf 96218744414351) (lf 9298140883638609985564) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241853509) (lf 1098983324385181746) (lf 6241853509) (lf 6241853509)) (node (lf 16577896633) (lf 81367081975828) (lf 16577896633) (lf 16577896633))) (node (node (lf 5570453523) (lf 1080971124630487086) (lf 1098976173398556722) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 8855446081551400173658) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 990902975072010314) (lf 15101305051) (lf 15101305051)) (node (lf 9335178535360133824700) (lf 7748515297854340235284) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51131384569877) (lf 1135026965952036954) (lf 7748542346939895201862) (lf 51131384569877)) (node (lf 96718788228421268288176160) (lf 1044957718492545036) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274567) (lf 666607514862911496) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 972875381952888868) (lf 3473693) (lf 3473693))) (node (node (lf 1008911880453062800) (lf 837755296490422296) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14832722117) (lf 115461539381284) (lf 14832722117) (lf 14832722117)) (node (lf 16175194343) (lf 7969876220142187741192) (lf 16175194343) (lf 16175194343)) (node (lf 3391835) (lf 1062940778772693030) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p33615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c960821e87b7015c1ed52c58e5e0a140ed52c380c2165c1df52c18192031401352bf8a9a007410f52bd8a221cf429452bb9d86423c0bd8e5ea03b17f43184ea59d4a11bc24484851dfd3a96752847d08f23c02752cf1d092245aa232c3a108c93a7e74f901f09223a9274fc489090a3a7a751d2bb1d46124480e52bb88fa11e474f52b989ee4a628ebc3730182475a95bc1e3067a05740c352b588fa45b28b7c49108fa45ba959c1e51036061c3c1c7bf0f054a660f89298a5630584357844f099549ee35b83309c9f49ec7d68e8708ee3ec2296c5110a5917fe752901502f6393a2fec5ff0bfa1562957c51103ca13dc29452ad95a2113c56b52ab80ae4aa6020806ea54f3c1c8ba847122e14a96797917708f64642232c65108c94a8e28e8675077612b2950c51d235e4a1c33a84aca53f3aa4817847b20454a765e88d3b08f6334a8adcefb22b611ec8a4529ba1463b2423d90ca88cb044423252998a221cf4294920d06fd4a5e1cf85c90ab10cce1b78332a52b16cc03b853d04a2207c3ccc7b10f314a4e0838466a523005400e806ea51f4a0c943528d803201ba945c47108f630241e78beea5134a24239846b1f5d4a267e7847f1f593e7e7d18f9f08d63e82943c05704414a1628d851d08c14a0e2ca85910e5d4a0612a8330a4ff0e840838464a4fb1adc199527ba4f63a3c2398e92a4f7123423d8fd0a4071d04901438b8e8a0e2a93cc3a108c949de85790bb0842431a93ac2070b1a0872939c0b504f90cd61b78334a4e30dbc35b8334a4df059c0d3526d83e6029605280f6851b0dcc146526b86da07d41c352698512490630586070ab114de3a68536871f1d441c742538b66080c03b924104a6499e8e487609adf35bc6e080db1ca935be06e80df1add49967598dc1028a41ea931c71d0e261a8a930c7330da5497e1b786430c8e0cda8e1c3970b6e470c709c20300f6094a3e3c80d0f8d38067098e1f08f2380292ec5490a961b0a92dc5410a861b0a8d7c597235d49660918186a4af1d4429a52558e8a1bf2929c75103fa0e32928c5f906d60a6c05a827aa49f21244258834a49b030407b435f86be492e3a2838ca4931cdc1be52478a221ce4220852aa48b07e41c652438726159c1d2524180ee47e291fd21f0e7e1cba91ec39d0a3e14741df52378ea248da91dc6830d2a1cba07dc07b04a103d607d81c301e948e614a829f137148de28c81fd0a6d48d691a823f04663cf291ad00904523e228bed2350ada15a48be52359f6a15947db5233847608bc79e52319ec208a47f9522f822211a2175c36905d5481e1b29206a45b00c41d2522b873a017406683bea4530bbc8d75227804e46d415682fc8f37214c3cd52259cfe08a474c522390224886425877aa43f1acc3588558a43b3d9c7fa82291b8d486e2e0860e843f081c10f51af840e46ba90cc36d0e960c5c1c7521786da0e3a90ac1f901f5484e0af84cca42317e414a8628886b147c0668434a41f14440f892070a5648363dd88179032205a905c3690616481a07cc1f901f148263a586b10cba0d7437d520783e20e02902c6af02c20c82901c5fd0e5d48063288111056906ae320866b0ab106a60d481bf035547d629e91f50bb147fe2c28051076547f63018636a3f7041402286a5833604921edc06107b51a8635287150d411fde3fb88530ee147e601580db012547de3aa87c0a3eb20a4421881ca3e7185c2ea51f18c2a16c42ea51ef8b6617528f6c3a50bb21f14416c83f105947ae0cb8124a3d30b2c89b51e78cf2050417e47d38fa6210c3e051e59bc6036483d51e3833a049a8f0c64f0d820ada8efc679028212aa8eec7d310861d828edc67b0d0e1cba8ecc17d0131475e301828c825f1ad42704129825e004409451d58a3214da8e9c6810d261cba2edc58d05e2017c11045d78bb614e42eb463ba39a049231ac6350e2e18ea8e8c5b10bb1473e2ac860f0c861cba8e6c1030202076a21ac60d0869472e1b9828a8e03147c30684388dff1bfc3898700a347082c8d151c5800e000c8e247d98a3e10d23cac7d90f291f2e42187d28eab1d543e551c990861e523f8c7cd0fa91d763ae87f0a38f001c00088238afe0ec23acc75910451f363ac87cca38b16c41f351c387ce47063af8796a37f17648dec7d30fb3210c414428786e60a1a3afc75f0fb11e464218790a377041c09651b9902a1dae41c876aa36f04ec09f8026a36b04f409c8026871b0db41c651b38d6a05a427051b18c6e15c431c51af80c208828d6c51b07da10d28d4c35103ea0e321bfc36506fd44fe30f861b227d468e0828647056946860e081c9034d43b60e181cb034d43ae87591a9234539c68d08e7105760b3c7be4e71a1da0af47ce4e679cce38fc1658e70a35346a47d482bd21e943ae87582d305760b3c7c251a5a34a0b4c1678f72a3571c6c3898167066546a616082d71eed467e8cf894f10f20a6c476519fa33e23fc14b888ca34f3d7c165905aa347468c875d0eb058e0b747ba50eb9f2a0b0c87551a59eba0b7484151a39f0e4384165911ca2cf459c30d86152121459e849861f22cd44268d1906b0c3e44228d1c61b0c2a41a28d0d0e51f160b0c889519f85320a8c434519d808a04b26b3c46d08fe3c7a016c02d1ace00ac0178e269acf00b46bd80351acd00b60168033007235a28cdc1f106f9) (ReplayFast.packedGroup 6 0x4dc6265846f0d9d1e2e3b5878aa6df14b49b6d2d302a949be3b288308d6702b42f9926f034e1bf40b286b304be09c29b5d359248d4da6338872e8c97192c39753678bf609ea9b2c7bb102e14b29abc16726ad4d8e2e3825ea6c302d42fc876ea6bf0d2c39b837ea6bb13e439a83b2a6b709543898717066a072c9955359902a20cc3b5880f0f360a8405a85f92422210411b80e8a6af09549aad32b0e3e0cd2191c6ab06454d4e3a68798a6a31cdc1bf934f8daa4d3640f87b4a6971f8440e534982d24c2a977d2ef0c4d4d1e29692d302a54d163a1850725e54d0e8dc852ca6831e6c3b3533f86fa4cf69768152a67746d417f53398d8213920acc159030d028e0519337813a009a99ac5eb0c694cce22082a325ed4cc61f08418a65f1aec0b582af066d4cb6060932b84aa472a994c83d0c4d4c9e3fe8778a64b48843c353238daa213e3c1884ea64305843578322a63f097c136531d818249b298dc057043d4c662c6821ea62f04d40a953158a0e14d2989c16909c54c462fb8424a61f173420e530d82be13cc35484cca6170fb42715309814e07cc97f530787da10d23ccc1f70f314c160b986c109c54c0e1da84328eef04740c34707876a10dc39184ac8c5705343bb88068c4b18ac3838624a6031cec1bf52ff818603da97ec0c123954bee39e837ea5f3488c0c452f78e7a0dfc90683b2a5eb20cc314483d8f7a20f2979c1fb0a694bc618a829d06f14bbe972852ca5db1dd43dd52eb82be1aa4974c44f09954b9e1d992e5902e20ea971c7dd0ecd4b8630191caa5bf18348e5427d8bf609f296ec58d250d4b6e6e58dc5090a374a96cc6a909954b1e40f8810a58b46e407452b1846e3dba1c7c36d071d4a9e05381a48f33142429a478d8f321e32950c1f5242d4a56029805503b54a3e0de881c8edf039c313876f10794a063008436a4e7005c03752698c0218c292bc3b50959492605b80e8a4733d842b58f72a4671cd427c8528a46311e475b522d8bd647f2913c60305111ebe3d7881aa427044432882b6a41f003400c812ca4170dcc962520384064a528f6c371244d47661c991ec8517081c14551c386e649a28cdc207251d215e10392c690ab081c95048539d4a4a9a428d2332461212e01991d886cb0d9490748498a264ac2422c6b32405210e03d91c290830dac939483f86e64a0241cc2a1247120de28c925690470d949244819872648b207dc5b701f520362899212900b0e54411452b8e7a482a1c0c365070109ee1b5827a84a3080c12843eb872e0faa1d9c5110a550eb61ca83ac85db0e541d9421586d20bb2100c201042909f61b5827c84f30dac13c43e7872e0f9a3dfc36523350df61b2837c86f70d941bd437986ca0de21d2c39307490ebe1ca83ae87630e541d844578732115a264c5130991133628984cc884b145c21244c78a26131a3c4c7bf0f111ef63df87bc8f5f1efc3d747778f7e1dda3b7c7bf0edd06f640c81bc8f0320643c047e190321f823d8c81910091db640c876c8eeb20643ba47658f621d923f5c80d0fd51d8e4068762906720e441b47df90721f7a3cfc8390f3d1fd642087f48f4321043d047fb90821fea40fc84b10911ffe42587fe8fe7212c3f9478f90a61e3a3adc8530eb51ff642987fc8fbb214c3ee47a990a61ea23d1c8530f45202e419880a8fd320fc3f447d7907e1f5a3f3c8450fcd14f6421853c8ea7210c3a947ef90861fba388c8550e21207642b87108f1f2144388453d903a14f23c6c81f0a7906f63c681bc8f171e2c0de47898f1e06f23c2c78903791d6e3c281bc80171d6c00547578eae002a3a9c75300151dee0f285110a562044425877b02ba061c42486ab0da6203c42987a9059a0c8218fc367063d0c861b3832086470d9c19144cb8a26132a250c5150941127e28a849e8847145c21144278a2e109a1f2c39707c90fa61cb83e887c70e5c1f145298a2214a2292c5110a49149e28885269acf121c6b352bd83e24af293dc36f24f504be28d812e8a6f146429b438b86da0e2a1c7c1fd071d4a1e1039286a52f082494b527d86de49f2949c3a1252548a62cb9228a48f07bc92352078e7a481a709c5b71c254b5e0fc924ca45f194491751e184164782902c367240947fe1ca91fea36714148d9428986e60a22147c373051d10e628f843889bb146c26e43fd873e0ff2219c51f086510c628f8430886f147c21b42fb86e20bea17fc37105fd0c061b8830088c30e84230433786de0cda198c36f06610cbe1b7832e8443081c110421d840e0872111c20704450ac610582b0856b082c15a4469874211a2231c3a108c5086e103821a895f147425744ad8a3a12b2255c51d09550be61b882f885fb0dc417e51a986de46a215cc20b05710ace10582b2856f082c15b425f8412097a1dfc39d077d119e1d08466894f147425344a98a3a12a21c4c36d07110e1e1b683868a67146429944e58a361392270c51b09c1137e28d84de89c7146c27145318a3214c2297c5190a5d14d628c8534a5870e74961528587424a121afc1f506bd477e28e91dea403082c90051e786e2479a2edc2070bb54b560a792d390261dce42087728517086c110859105154b4614380c9018201ba3c3c78703791e4e4208792a59f012409247a590821e92966c6030c654a7e0348dc09d473a8c94f52cb82524b260fa838ca58f)) (q (ReplayFast.packedGroup 6 0x1b040b98334940b28149f68a069b031d249794d738b1a2ed269bcd3705960b346bd4d379b020b846cb4ccf864a0bbc1584c7f8d6a137263cc54b044131ae1248f7298cf036c04c4c5b80f2024a60dc16909c9304619282b6978301e45e04bcd8afe013c1d84bc18b620f9a5c6c57f17192ed6177822097471adc37d4b9f85de0ad25ccc67927dd2e561df805907bd2d6e03c85b1237e0f9a017c035005e35ca5a8c37106da0c625a6c4cf252506865a88bb5034231ac1648ba283432e7c5a88bb503422d6c1648b4c83432e645ca848d092231e40d08c7e97330b245cc8bc1059606845e64b99891611fc5e68bbb0d220af45cc4be783c64dfa0d0c36f06da068437a8362973f2d445da8be718ce0b245cf4c0b8de22ffe2bb866097cf2d445da8be697d715bc01e83a497cf0b0c16d8b9497bf16cc2ec4b878aee507a5a8cbb517be2ffc5a88b87058a2f9a5a8cbb517d62d446678bff17ce2f8c5ef82c718361a44602804508da11fc62d4bff976a2fac6678be316a234dc5ff836f06da304460581a106c61bd460d8491170e471e083919c9a6f11b423c8c050d22306a667cb5106de0db46678d37238e2ffc23d8b8703360d8a8e3cd37199e0dbc1b68c1106c606846054d379a6e2f7a667cbdf199e34de15d8be6999f2f7c6678bff1822302c37a82c1183530462468b87008a3042667c47908e6306c37a8c0a98b72ffc605810723c530460cd91ba976b2ed45f5836f06e24f041598b870c8e124460d4bb586de0dc49e08c1128520dbc1b88c5b176a11e4a128bcc98b73044a14836f06e20b84159864708f634da608c2a506de0dc49e08ccf05c22e8a5c6c04f18b52cfe59f8c11171a08f4121941b1635471603d85b708420f9a62dc42107612cfe5c6941b28a6304462d8b3e8fe310848e287f1238d516631c80f70c3e03744f254578fe20f9a608cb8d28363042a2ac29b0546283a608d45318222f641248b12a8a72e341b8837324e951463229278a89f0dbc1b9944aa89b19142ac544b84e609a4a24c5bf04bd316e11d8c5aa88f133c23054458c8a49faa21c00d003204aaa20c6f30cc150fe15982b10a9650f600c8222999f0dbc1b88ccf284a31aaa1dc1a104d550e603b8092a86f1724044825ea86b16dc1f354338a2e02ec0de543186e20dcc2cb806104450eb62bf83aca85f18542ea542d80f616dc1f4542b80f2025aa14c36f06e2044432882b8a84f15748f954258c8e0acaa11c077012d50860ce919ca83f19143788660a83b15fc02782ec9863128c93f4c258082308e083812a97a719149494b8d971a308c1b8836d17a60af418c8c24971b0dbc1b882b32782191c5c68c3105c22f4aa0dc37106e6506602b821a90470d24411541786ce1aac3c754158412081c144541388ba12ba325c64f0c95504635586d4a81f3b8c89882e11f154e9e01392c1274d50360f081888a6f07ec29b53c583de02dc9e2852ca817029c0f981a6a813166c1ec540782e61b0427053bd8e6a4ef2a02c7490d3d02fe05e80bf004d50063a49400a62b1d0c98a483782ba1aac19041fd83fa20daa01c73509d60ecaa00c1f70a654ffe0fd91d4a7fb0d6c1c653fb8cce04dc10a53f98f4a1eaa9fbd0db1c4208ec7f253f5847e3dba9f9c74b242d4c8e1a293229bcb37949f98f93047641fa9f9c24904863d726f2cdc11bca08f46cc52f9a5f214a29f8c241219d4fbe0a084aea68f07ac9a353ed89d6282a9f5c1eb02a5042e087810b03b54fa635484ef24c14f9e0f483490e6e4f96188837ca7c70dbc0b381daa7c305a41f984e2a7bf1834066843685d704dc17553dd832e47329edd3c121d54bee0f892faa7b30d842f980ad04e54f5e0b3927ca7ab057c2789258a7a70784220873909ee4daa9e8c0b703c210f49ae93cfa372039a3c5c25506691dbe39c81ef0edd035e3c580e681ab05741b381e101ae060c06a80d90f0b1e143b9814a81af1df43bc87730eb6035c0a553c7a78e05b415853b98c1a4ee29e6c28703a20c029e3d201278e0aca9e5c11b03be061a3d3c6a90da91dd63ba87a6a75f4ebc0c353c98596374a9e3c64f09c14f1621293c38fbe2052902c2a724094f0608282b0a77f050425652c78cb613d43559261258e491a9dec529258e1b4a9ddc3a1073e137a9dcc0cd05190bae33382eaa76f0fd40b884e2a76b0fb49da47e38cb6048c79747898f121f8a971d2e301d14ed6389871709c64ece0e587d8a763213c0c453af8f021eb2991c15d0d564c8c0c453ad8ac20e929d5c24b0c514ea642786d28ef713e43bd53a784ae472a9d2c15f09954e8e0e584e2a7430234136539f84260c1c7f75355869e4d5296fc0cd25bd4e7603c8037074a4e6e04993998eca1f220acc7c90749046608c8158a72f0ed421b533da67a0e029cac25d06694e4e0209295004d4e468b08ef70922451a9c7c041271b4a54037538ba58e14a29c4cdf3202e08a47d153878ee61edc1c0530b8d6a4c2a9b6c1e5097204749b692aea5ef07c497b432384b60c8a9c2c24f06694e0e08e8184a7031ffc408537f86fe06249bec7810f751dbe2fb80b70edd4dee3a6922c8e831d042f491fca6b7018c1ec5355a6b609541c681bf03864d529bcc21706470aa4013416582ba0c8a0b1c16302ca009a9bbc5cd04e50c8e1a28322a6eb04cc0a9524b83f2492a9b9c169034d) (ReplayFast.packedGroup 6 0x290c63e8c8d08ea349404681d9038e0f041e78cf101e60e545a54c8da852323423584811a7532366a684751a5131f6a148cf908ea34323c4c789084930ce21e80b703de4d0c0744c2f8a3a147c2c0857f184e4b0c6584c158a3a147c61592c319c12f2628e851f18664b0c6784b7f8fb63564a148d2d1a0202340ec81c71792331468c846f1a7e0f3c1e080f316fd2f2604683a308291f6e3ed8a42968700dc04b81598eca0562556d2e50c4d290e04684148fb7507c04685190a3a147c20c8a43155a1f6c69f8d2d1a322d0c5e483c519ca126c2108ae29793346404681d90a3214740e3851b01e62cf406d89ef089e27aa5a1cd191a7e02340ec851d038e12e42598b4319ca0f140798b3d01b6265a5a1c51d0a3e108451847dba83e002c3ed8d291a22148c688808d0a3a147c5a1842119ba4b0c1e28c29046e2cd25a1c519038e073c28d851f15ce13c42778a7315de1bcc0d347db8a32146c28f84c508d634543ed80db16720f14670842115ce13d42208aeb0bce2ba23edcd1500f202340ec8519038e146c28f8b4301e60f146708c09084200d457383e509ee1f6c3b280909687146428d8b4309ee27ba556ccf919fa11ac6804a43811a1064a0f81d9038e0f3c0798aad19f2340467a8b2d1486036c28c851d089e13a44f54aad811a07640e383cf01e60f04a0f8aad1a5a34645bfcb3d072a3392556c08d03b2071c1e780f30782507c28c851f148613146888b3519ba036c21084e913c5290e04681d9038e0f3c07981cf16fe2d0c55681a714852dfe28c851b09ee13ec2f98b00955b0f3c2bd81d50a321c9428d86f30cc21a4432382fd155a29045558309191a036c5904aad8a36147c27a8aeb148a2ab421e830919192d0e28c81c7039e146c4d689ef034e13d437989f29487146428d8a7b09ea17cc53f4a03847a2e4a4d5c7590b41047e08282b6822f191c608400b9a3a045c6a1800b283e34c408f846b1aa1047e50181171a86002c08f8cc9283e34c428e851f07fe34142c28ce925860f14617946b1685161624d84210a32147428f84b915c5045e005811f1992507c69881d9038e0f3c1e08b431a3a33a408b8d51081a0ffc5bf80f31a0a0e5606d84212919045e08f8cc900160f046748d1d072a32a4a0f8d310e421c642738585081e100c6ae86fd1a0a1b3421081168b0b139c08f8cc91a3a002c1e78b43072a32a4a0f8d3103b214740e381cf0a362dfc0d380f301b606044d5844f13590e5600583951aa216145a18a431a861a44a418c9694870e546a8800b283e11ac6984585823e3324005941f1a620f3c2358d42872b002ca0f8d310a32146c37a850d033e2f241ca84711a850e5608f8cc90016280c1e78b430d22050c64b411f8016507c69885190a36519c2398bc91aa2047c65486f523c5047e60a800b283e34c42368d430d220b3c64b405180a216141d841178a36147c57584c508063412005ca4319920e6c6b08a030a3a146ca478bc9023e11f4244848f022e34c46a18d51245e51fc63e840d07820f3c6ae820507fe2dfc68e8ce9168634141ca804f00f2108400587d71781523e6b081d9038e50a4698847508de35446a1840d07820f3c5bf8d1d01e633a45a180db291a10841ff8d04a91b147428d851f13be113c4f04a4394863582a45c19f025152260bb8128a90f04d40f584b70e6a521696a85289487124423c8a431791520e11f8c14a903036c21089e0a8ff12442058cc8a3b3159c8ec547d8a36147ca3ac0890b920ff2a38c10528cb191c15b4a398dea1432501d4651a8651c40ec81c70a3651f46988a0316fe28e4682948119d20f2468e80f31686036c2278998947351c4a3e8d3128fe51d439487190a32146c2028d1d0c62113c51c8a40a90351c4a3e8d3128fe108468e547f8a36147c2278a32940751f469885190a3651d450186c50a1a10340ce8cc908f62f22a3ed2850a3a50a45e486451ac211941668c7ca8cb51f4a329471089e146428d84b3148151f625887190e4a1a6a521d4291a6128e621d8a42940751f4a3a87290e32147ca3f8bc91472142c68e863128ce332420683ff1a0a52040918a02a903076428c81c7084233a4a408a47087e266c1e280f2a90351c425983c11a8528e6a3e8d1d0a32292428f8a390e521c6421d8631149551fea38851b285234c4a3f844f148951fea409474a8fb51d4a3f947d2903142c094547f979251d42059467199151f6a3a8d1d0822076428c81c70a3e28e4524843d01ee267aa3ad4751aa213d46a885190a3613bc52054759aa2146428d9475148a13a45245475982a51d45e48d51059231f4a3e84771a6151f628e851b27d951d6a3a8128a8f717cc37c547586c251d2a3bc049025551d60e381cf195251d4a3b81a7008a30541618c7d28f304140955477825251d66548bc905b63052502ca0528ea290427c8a44a8eb13b42798a48a8e7191c330536781764d9aa38d45d1a3a51be28c851d0a3e28c451e843b147d51b6a3083b2a8d708a460a54698e521c643195467892211ec6b09465a83e34c297ad2f50701518e39c8441248e51869728628a8bf1cec1bd545d8e521c6431c52f5a5ea1ee2a2dc43f15c5514e177831896b32d645bf54298a3a146c9f7541f8c8a4a129f7c10708c54fb61d0922e96b32d5411e8b58a6ff1bdc8f1c19f0a191b5e39a86d6a37f))) (q (q (ReplayFast.packedGroup 6 0x51a46a38d150c2a10845744c21808204aa5fbc00716320eac2cd83d4972731dc1648c0896c30a84074400796c2001c3488bf6800f0904125800717dd2d866108b611726166c61d800516aa0b3c5b14c3b85aa30be1688be898432e4c2cd802d0746280c3528a3908393066007806e96c32e4c2cd8691165a2d8260ad41f0b362f765968b7297272f74016859b140650a45c98c0297bb1a445ee4bf7987e08f45f24bdd8b3600b42398a03008a2fdc60a8c95057a0b3c63d8bdd194d30560228a39033a11445e24bf7808a2f946078a39033a2fa409682bb020a2f825e4c19d02512d1e291861508422bb2596c005005b00b45968b47283e0b545e48cbd190e11c43488cc09793507c243847b1a521a446474b47965a00b45a382e119a52d1e596802d022a147428d8491253a0e849178c3a965b00b45968bef0922307a596cb2d283e300a596c02d072b11ec5f7402d963200b41e78c21081610341ff8395168e12242388b2d283e34345c28bc91ac92d1e2b18cfd16ee34546468d46965b158c5b98cf91a22323469a4395a51630246018489283e307a016cb1903b2071c28f859b185e10341ff802d283e102ca3480f3072a090c5aa8bf7183230545fe4395962e0b845a5402d822a00b41ff87290e32166c1ca8b0d081618c45968b46872b0ffc0ec81c704862d545fb8c0301e60e545fe4c2f985e311423b8c0304862cd2622cc0f04862cf2617c39b0a3a146c917941f185e123c620cc1f18770b246404c2f981e30a66ac82cb18f53086610941f185235642448d3e9853123c2418d4c98433084613c48308ee34a2610cd2d08e234fa60ac0db084218544f24b9781e60e52594c51d0a3e2e5a58ccb291632092428e851f18924b0c6104bdd83361142594cbdd0a3e147496183c5184e0f2460a859b1652121c5014b298a3e147496183c5184e0f2460a942908da2ca25eecbf3047a3122594c51d0a3e30a49618cdc9633147428f8b2925862c625ebc0ad02492f36022812a8d4b280c00294290d4a300c5aa840f08222fbc2398c0e96b315dca2046a594061a945ac8411179a325415e82cf18f647ec6534bcd881e104466294291a5a1a442368d3e96b300145ac4b93a8521a4464782bd059e31cc8fd8ca28d4b00145c98b5914062f340ea87190a3a071c392851f07aa0f7c1ce92c3172a01642a786a50602099c5e2838d06311a960228721039e0414a38802701021a9419a4bcd940600145ac80450d2204a4095819b020a2f165e282bd059e31a25e2cc83058631925c9ca0328520014024840f16e62e4c3488b6102560af40828b5c975f13d45754b9388d62dda501cb8b1406002a598cb9507a92c76056812893e30c443edc14f25da0df2319cd09098a34d2102c7db15090016002947d0c6608142008b1d13e22f5a58ec03717dd27c65fe840100162fbc9d687c90eca50e406e8bdc93c3007c007812a8c670014a3e863327411f6e58184ed160918ce01a800b0ac618cc3e483a50fb518ce28d80050a3e16f41fe801f00e2003c31980350eca025c0bb812517251f6e00284010c663112102c00528fa4e82002c00b000a08f410287db000a002c4f0948b188127860e3871906720e34120822b058630fc610945318751fc628c851b26fd18ce11e800a88a304140924005840a1f6c5d78037000a5174a14840b197a002c622808d03b2071c65c80f70c3e03744f8400580161ca438c86330009001e1e78b16800b00ac01b9429178a001467c8cbd166a0f1466e87f11a2100164f0855d006e001c0018005196a311461785b123e620a43e5853d08a20fa24f0c9e1189a185c64b49e1838e076404680f70aba00ac2d88b1d18a62cc430b83c523e633642bf89e0963b00ac3f8861513e2037458e83c5189127c628e851b13e12f166848ccd168e2f146904baf979a2ebc60c4cc9879e105a5d7c2050fb6102c5d78bef285211e46014cb1884201425d7cbdd040a2f3460c800b199232c45d78d0c996332c4664c40b17dd32c603c800b0ac22ebc69283a5195303749cd4baf8ac205645d74bcd8fb62f345fb4c97989a02340ec851d038e146c67a80f701ba27c25e6c5cd28522f324d5c9ab0f852f262ae8d25179232368f8842110521f2c5e04bcd80161574394871917fa18c48f88bcd165a20a441787cb0f8e2f041d2842117de0f145f94c7d80824a3409549f193e2113c4f64bcd80f215748f8926f23f12cb62ae85190a3a2cb459a8b3100f216c430a91f1105220bc3e5876317820fa462d843d089e2be25e2d4291a6a147428f83c5079e33b46a385850842126c5184a39833e146428d8a38975f146428d86f10a1a05dc04b807917ed2e5e5ea92c317e52dfe3238c0a948707c439e8381241a4af23edcbaf0fb62ecc2108bb3011a002c39481d90e32071c28f9459172527864d5882a8fb72eac005851f0a3a4b0c5c78231172508163ed89e1178a2ebc5e8820509162e9a3abcb9705962e2a102cbd1001608142408bbe840b08145dc84c5176602340ec81c70a36147c1e083cf17562c440799480840b0e6c03c83970a3a146c9178b97250a118c102854b01fa00641e7923d16222eac5d9802b0842013c3ab87cd179927863ed808d03b214640e3851b0a3e2dfc521942918fa32341e083cf01e6325c6888cdd166a108406d89e309d2278264bc7db16fe) (ReplayFast.packedGroup 6 0x352a64c1bf0719528e27d94a2a98f179c31a525982ba0d0492c54c589824ffaa61c20704160beaa09c1df0a52204c40887732442504c0a747118a2a35d435487ff0e21530641b834502ba4eba5bdc60916f552fe39587290c751f6e18887daa97b12c491b47db83d21f6a975c13303d60c2497547db82360d1c3ed54bb87420e7425354b984160e8432885589d133a249b254b7859a3dfa96ac4b903d6047496a92aea96b1abc0b084caa9673a9c1128e94a96308ec7ec535f8412081c9175031a0624d7aa57d1b7095940c611e9030a30b08f48c254ad854a194a818c225206152ae260923690470c3c41140cf819e076aa54c65b02461252a46c4ad291a129aa53c1eb02665282a52c6a902be528e369884f909e061a9c5d38b282147ce1a487be9b7308f41128db8a05347cc7e48225205147ce11e91f2a6270924117823b1e9114162829312a9434b54293549f82820c02a4ec23b1d291b5e9c586d6a317462c11e8fcca93704dc2504e3581ba38d2a47c7170e46523a959d2b307654d5e18b869c9d13092411d8e889f0731cc30f8c4d989a3a267448f831fcd31ce6398fcd26ae3a329b2cddb26c9526602c84329f070b341708f82a92f1cd427a8528a92b13fc2975493837e1382a48c1eb0c41523e260869aa91b04ec2334e039f6608ec7014e0d9c1a092411e8d9ea90707241804e0d9f9208ec7065481a5da22aaa3fc7390a5951f639c85249d13313474a4c5398a63a22a37c11d14d5188639c86210a5951ae13a8222a8d30ed43075467821a076aa2ec6cd0d9244f2a2cc17302d6119aa29c14105fd50ce0e084ac9d533a6c1658ea8a30f04348c3542f8ffe1ed26edcd371b220b246ee415582aa363a0c5c18b035a06320aac2c91bb505460aa81af02a1504e0da81868ef71cd43bd522ba58648ac14353fd80020e929fac4e50a193efe9268fbea7c3022420b53c59eea0b3474153c3848e08b47a453bf9f9a0b64746533fa27e44bc30b912ca503017c1104d93848a08b46c94f519cfa3d441668f589f7f4a0407b4f7b83d24cfa744cfbf1d120b347bd53ada4260c029d3c5010df14e860b9833680c3018410f4da59b2608c46d2530b80be4c2a9bfc71f0e521c5c39185db24154de66d0822f1e894dbe7ec86171fb54d9669b8da8a6c32b2421e8ada955304d40998aa8a30f0c9c15b4f19a6c23c62782d1850c2e461a63dcf0518f63cca9b0c61f0c363cc278ccf190c2e3c5a690ccb91a414d7e7ec82311e894d7602b805506014d5e1668f7ca6933d3473d9333859a3cda985c2f104414bc601891d8a4df07c49374fcb9f96186c9784fcb9f963f92978c6171f914bae08d92e5a5aa14b2945c121029d4a161a982b6a503030c30747bfa57a48343df526f8e7a4d943df409983f2485a04ac09900060252925c071012548be06082868c43205441986209f97187c7e551fb8502183a8f9c2311e8147c6a0a93a6a3db07ac9b751e384164de28e8c29b26c146ce2aa91ec9a2b19c468a46a589d21a928cdc0370749319e0158c66a1ff1574a1750fb887a4f123b7c43f0edd1f8e27d87e28ef70d0c3bd4cc5a836466a2c3c58719892dae0f78b6a8b0b13b42c24f0b8ace4742768c36b286539ce1aa93569cbb07bc9994d7589e24baa6b2c1e725e100be01e802e9ac319c4a094837868a20da6aec50327c135660f1935e9aab07949ae4d518a024c2a6a3c503269103ee10180fa8f7f1cf43df4d4381864a0269fc51b236534d60df81cb01ed34c66988d3512720cf446f4d35867e0d2c4614d31924625441a288c49a5b3d3473d84911e7934866f28239048e369268ec0770b66094268cc19f025934562ab8555236e009c1de84ac9a130fc406384329a0b19e49df4d018b0e16243974cfd83ea4ff267ac35519db09548df4ce9810201f48e5442787664f0c2134ce582d21382670c2d505b236a22fec7230e3e194c2fe4cd38d72334a66cc1c903820692669c16908b2140c2704ccd8b820ff2662c5b90ae2156265cc0631bca32d6122824b27e9325e64b8ca7994e036c06f8e5c994f35d406e8dca992f42fc70480d91ce5323609581a498f7122c2488f2c98e731cc16482e121fd31ce78d82cb1da5314e62982cb05923c2a629ced105c243ea626cc4d22160b8476c4c4d85960b247994b1b967e08a41128b1a9893147c06181da915707a40a748a9915222ac2ac4c4583c607b40f4898c9877048c0908a00982b0a9c1724bf79e2a3f1c170918897bb0d749254b7b8c0a15625b7c4ff07da4ed429a81bf0386138c38f87d896d70a6c05a8441279e491a1b2c73d06c92d1e05b843f0bee109a596c73f0d352c660fd80f695d317dca31458582be1612572c9df087627b2352c4b310924e04293463383ca061a2c2c1e50311131640d87bd240d00b617082cd17c1001e2cd8007098a00b45968b76805b1314a0f859b17ba18cc58c84c517ee166c24d802d022a00143528b7b28d20ffc5b58b6f0b0a51ba016c59b005a280a319c46b182a13165fb941f1632103426284030e521c6428e851f0b36103c31886331a3234b46808d550c2a108424d8ae48c671ca438c859b0c62146428f8ae90c6611ac67c8b471a212ba623587290e32166c31885190a3634d468886150a462bfa262cbf7081a100ca0f80071632146c28f859b19fa34fc69484c5081e)) (q (ReplayFast.packedGroup 6 0x2aad1c74923a94ca639d932906f556862dd923aa8db1ce40f2946cab3f05f40c08eb4ab230e74ac85505862a0c2c50e4aaf94ca2abc1a28aca950b0cfc5424abf957e5412acec2812325566e39c873515bd2a3614a8a8c94d313dc2748a68ab33566414f8a6b15ba13cc56a559995fe2c142798a80ab2f159c8cd51fb8b8647eaab6c56f2ad9471e0ce91c6aaa31734aa8552583ce5492a62c7492989141635a8504a8a719e4a2940618b2e01826b0c13b1ac1357635e8d5ca7af0d649eb47898a2e1e22359c50b0d655186a30947eab2b3ff41138f6ea7e34fc47b5559384563fbaac8c58f0ab1563e1158ffeab1b0ffca75558baabe12142438ec8ab13103413954e3a9c6477aabfd0292afd561e50a84b7153156161da8d04ab07214c752848708da3c8a867cf6b219e08ac7fc5569aad23ccaa5fc041297d464e02b956a810f021c26d81749e67464c23d8f32a49b4934ab5556988f2124484c822b1e414a6e84c95691d2d426623c84911d1d3afe84c8ebf2535392e730822b1c9555f6abe9090ab035604764848b1d6d5606247848d214555fe7b390c304563fd2abecf5f04563fc2989c7e71056175a556c739155a51f270ece1d2626090c1149034aaf7164410e5571aaf65522aacc4b715a140562598a3e9be340546f882291f414b9eaac8291053e2a7a3c6c5b70f1a03ea958c73925ce189a6d2cda5256147ee2c891fa9c4337441218f709b7736ec81b8fe5045238826ddd5711b4e08ac6dd5571848655c2abdc83d2a894c06980883d246150d603d9434aaf311c42419190aaef1224240846f1e3d38766db8da304563872989cfdf046e3d1a6dcc20904d536969898db91b4955d62b58fe69eb33d642488e7caae722d44b784b7130155c67a582371fc955be76f8eef08f23b926d5c23f1b5555b62b385611fc945e62b185690ade45e2ab5c591043d48e691c856d0ade428a252c4a509c944d6ab5849108f644d2ab5d12708fa448270ace8f1d2e11e47434d8b9c2a361c6c584791b213856ab5849108f63852ab5ce0508fa37f2ab4c47b1fa9559e30a8dd0aacb434c2488ec0aabf428c84d84891d6d4ac69588dcf2abe3652958d56525623cd2ab2c24304523ff2ab1cdcf04823652ab0c7c10f960fa284cd29b08fa124484c555f848608ac6d55019a03237d46cd822b1b61406680c8fa5046e3cea80cc22904864062aaec7d307cd556e6e58ff904523daaaaccadb052a2a3aaabd557129e0a544765557853e0a4447f55559b963dac12190ceaaa711b42428e14aa3b1944a8e55518ace45f2a9fc7232976129c22c9240a9fb170c30754f3aa7e53caa30c73928c153cea7e94f2aa9f07c40f488b0aa9b3c7c23c8f02aa9728b408e8a6c8c67057c2768632aa931cec1c052318e76189a75fd2311d7d4bbe39c92eeaa8f1fec24f55458e76188aaa1c3ed086555061ce839b07ad027612b809d04d954fea7e81e903c6281a55fcabf067e0d2c52f4abf957e0cf4541553d8152105aa9dc25502ce0d5419a55398d56057442755378d52057c27984caaa6b0acc875484f909e1b5258cc0a916311ebe6aa87af02c951a62c79468982b1e8460a551baa522772a83c36304e5088ea8c8223069a546a395c72b0e52170c12f95070106076aa91c26d064a09caa8cd52305465462a99ce6901b23782a98c20904d154be1a689dc8eef13ec3bb5529aa52269c1a289c8a5474a8c2ac552d86820d0c537552b868e0cec4d2418d82360632a94c33f06962692a93c2db1e3554960f481df134d548ea8c8297154154860ef950982365422870cedd21c20b247c3551f83e214b2a88d51113b949561ae92548bdf17bc2ac54df8242196c24a52558be64952a50c1eb0a4e537ca50551d8222119aa8dca6d0536293aa19d43323a9546656f829b1525545e1ae9254aa2b0d241a389b2aa2706fc29a429991160a6443a551193860a644fc550f83ee4752a86d50d2a1e0a8ca88550daa1a27d2a87cadb052e2a7aa2ad50f28aa264c14c898eaa230a6c547550f945a267414b8a14aa1b26fc14c89d8aa17485c0e082feaa130a9ca60538b89f24e2a882c72b0e520424a334f2d9e5a3f7c1649104a5ff07ec97f5507810a53eaa82ca6b15660d1456e55038252044aa80c58f077d45568aa861722a553fe32382b4a9d7030c2195197a9d62ad41a08a6c9e0b3c1430f861b232d53f60f881e503d62802a7dc5c304bd53e600f82b6a9ef2b7c5368345156952bea5d94ae94c70cec1a3834914c553d6136827306aa097aa79ca2b03be29aaa78c20904d9535e05480f4831b0d1ca6b937d031953b608294ed017d53be0f1834729ae4df40c154ed8aaa0ad2a75c34706762982111c22305320d1c1a48a5284470d1c1a48a8480ff1cac38f87290e2e088a03ec07f00fa076aa74c10d064e0ac2a73c2a705d5088e9418222a9cb048c50354e3828252e418054e1a9862422979c4ff25e5504e08e84fb0e6a12e4a0954cb8382532a546c43b1519537e40881b524420612a6ec2ef18e54f36104820704164f32a6dc34727a91dd63ba93faa9b3084c9fd47758eea4faa6d9cdb304763d02a6bc1e3068e0df2a6ac4590ca5534e0f7843d0a5936d611d8db4a3e713d48f954d18a96154430754cf838212aa09ec2fd05f604f410f54cd8e6a046c27c9412a997074407b40d58682) (q (ReplayFast.packedGroup 6 0x1d543eb87c107ca000c1d24b15909600045848b5309ce2e241d6848509222c525c4c55b0a2e144c28887cf0eaa1fa43eb87c108860e9430a800307ca334258ac5430a2e144458a84430c2a34cc5e58d45186233aa58ac5430ab6145c28987e50fce1f2c3e183a500060f946738cef080e33dc6188cd4961300042cd857d1612575430f841116ad2c262ad803d074a57d43e080dd0f962bfc2028c4a95ff145c2898afe8003212c2a18001171215c466d87c118c21f2c5848b45162a34e423c8b2b1666133c94982e1161d2c263e187e70f821f2c28b8511161234e422280db01be2e445a9840717e92e460328b9099cf101c5d64b918f8214543aa8517075e2e425a7cb71169e2d9c6188b7497231f2c69c84790a862e446778bc916e230c45b34cdb8ab620645a28b15007a490a630cc6109162cea630c7c10eaa150c28b851508f2121424584911a7a34ac5e18c312bf2338a584cb092bea304e06f8c5e97132d04630855b08f234bc2a18b49252612445e34b498a2e144c2678d0310321f043e58d3907ca356c03c841116f90006425800100b2013460985170a2a122c248847917121f043aa83af17e22d2466d4b8997d6490c6068b89180200dc8e38b52800300049548ce699df12142458d3d1a4e2d3467d4ce799ce12445c44ce79826575430d8b9185c22e42609c00116122fac3e08755182615c467392a905c22f2a673c5170a2a013402c83af19d5304e5848beb0f821d5428b851505c22f1c609804d00b20ebc6734c1388f234bc5f587c10f96304c630c48b1a9d304e2a385450a86145c2898041020e4a4c01384cf00e20f946814b0998c2304a000c0d10002013402c85170a2a1444afa84450fca1d541d78bf0800303442a185170a2a1444242849108f22c24afa84450fca1f9c3aa87c3248600041d78bf1171230046188c06961303442ad85170a222c24af983a499a3354c5c084071a0d2c2601e8b0918c315c460b4b09807600dc01485470a8a143c5848b7d178e03bc07691cd266d307606e8c42979f02040134b838c36310a5a4c2e1184a2ea2570c755075d212e60e8cd115c22f3c28b851319de2d2463087e50fda1f2c3b28d5f1706036c4258aff1a15212e1ff884b1aad357e2078d631a72100c6854d398a2e144c2d883e298c334e46308d5e9a7333bc5a485170a2234e43e787e92bde111269cccef1692307466885170a2a524a677cc1d19a234e4afb87e50eaa307466883ad078a33ba1d6c5170a2a0eb2afbcc1d19a2318469cc3d11abd2bfe03c83e495c334e46b18c1d19a22b846858aff0fca145c2888445081e57fc5c14d39983a334469c8d5f15c2342c28b85130a2a16c41f187d50f9a0f44afe5493878657ea6a5c615088534e660e8cd115c2342c57f87e518c3145c28884430c3e318257fc5170a261f2c1f183e50b6201e46b1840f17052b8660e8cd107fe2b8257ac107004d2b86afb8d57183a3344024839b0a2e14542888ae107ea0fcc1f68af512ba2b8c8db8aff1a9611ac69c845925470e6c1d392a295ff358c60e8cd10a2e145428883cd1abe18541e783c108862d2467787e50eaa507257acd631aae3074668804915ea0f346af86150a2e2bfc934c7490f312bfe8dd81270206138409787130e3e18c453a84fb15e12bd629794010a621c4c8dd949295c3355c60e8cd100922bfc5708d4b280246ec2358d3895c32bfc28b85130a2a2bd425d8ae095eb57dc6b18c1d19a20f346af861515fe144c28a84bb24d22bd257fd5f71ac6355c60e8cd10a2e144c28a851115e62b9c1f89601079a357c30a863515fd58060248d4b08d634e40838d15252557fe06e8c60a4d31d3493455fd87862d24afdccef2bf3013c1d755f7983a100466855f58a2e14445f595f39926111260ecc61183a145c2888beb2baa1f0c3f382a10889575628b85112ba957c631f8456abdf037c63055ab8a1656aaaf6c745071157ae2d883e8ab1b0f0cac6478d84061e32af4c65d0cbe2deaaf3c3710cde1cba7bccf7905c20b2c76755e5a062433aaf1c67509593de674382cd1ef1578632582b2a75f05749d78164abbf1934324872eabbb11d47d655db8916576623c8fd08e9f122c2488e928c07180c3a795d78bd618daaeacbeb1926110aae9c58d0441324e3f487c48c83190c320872e84fb02ec13e4c91992632440ed55d18bf6084c42055cf8fee1282976c66b0cd215622f7c31525d917862f085eeab9b19b4ae5c3b524ae074421b55c998b647745e0554985465522976c069053a4fac9769206ab8f1d2c04c55c5a5da5522ae1c5a72b851ac635a86b10e3a12fc596865f291a0eec90f4e3b8e7238eaae1c5a9243d1be639f86f8ab830ed49ef4e3b83de11042964e279c4e0b3471d55bf8cba2cb2adec213042956ee33684acab73117c27255b78e9256d6260852eab6712b4a57809f234156c686990d908fe428aac9d5932b2b565412082351e6956be2de83fcab5b164c3974f33a82a009c9608057051931ee799916f18f5403e1128239201d0a3e103828ea60307b4980558b873e0e6c20d437f83da0dfa8bdc64508c13cce799917aaacb1424a00555fab165594aaf5581ab02427486c84911d85564e83f95931eb956ae1b085f30dfd56a61ad9244a75b050468291df00c24eb2ad3c0ad035109be046826eab4b084c7f84007800e) (ReplayFast.packedGroup 6 0x2e9427183fb0b4e15625dbc5170a22257c4ae85a70d792e9628a85110a2e2b8c5c1884b0006156c03f8b7907aa341422d84cf17122bbc32c85a72502140c28b8511146a156c425851514e6049c08e8e9f174a2eb45d4844923fd2e26280807e9707156c28a85110a2e56ec5714b8187e614042ef841296f30f440218d41090212242378d4f178e34bc28191ba87f32dec218843707f20744af1855892ef072c21584e480ff156c28b85130a2a144403f897715e62b9c5c18aab8952129c0e88723086d25de2ad85130a2a25dc5bc8aab15ed2de603f855b16af568c33694ce96934d3c1be49778ab62a6a03fc55b0a26145403f897716922a6c57b4b498ab601fc4bb8aab8e9227a691b85150a262b349ff950f13d229dc51d834b155648843da8d649557144c28a8a3b037206cc3bb49778ab601fc42585170a2625dc1da8aab0cb62baa555c55b00fe2a6e3a185070a5d25dead181c12b7504fe2428cc680ff156c000884b0a22144c28b8ae717064f7c54d851515e634145558977074234245a481d1236e04fc21b83a900fe0f5c02082131d3d2d26af192570e4619c421883ef0ab1156e28985150a2213042ad84bf15e52c2e5858cbb09222eda585c47916ad157e21884330e460744257455b8abe000c4258b0b1692156c5b4c43108661c7c0e584e49693157c5858b49165614045b44b498006212c1e383c10792331c5a0856b09162d246a74b698982212c28a8511097e2d9e32d8afa96cb14045954b5788fa2e925a2c50115f52cae21884330e3e4e8a593c4dd09be1c7c9d94b25814e105258ac17326712c2e2608b098a2a144428b84bf15c5277e28084dc8d7b1ae435e85588fdb18043ec455f8a2e1454288855f07da12fc2608ae28b13030c21b455f897e144c288851509822bca2adc3c1078e331c23c8d2e87d7196c577405d8b1219c42ac40039096157c2ad884b0abe1fb40018ccb090a3514245849108f2354c5e58d3300ba128c67583ad0eaa11243e08d07074a00dc1f5405d820e118c26791c7082d000e3f6805d1612102400144498a2e144c5c4405d96161fb402e89df0007212c00184491095277e5b28cb315fe1f543e687e716d22c941e48b1480bb2c2c3f6884b080a2c9c66184751976123c5d2810716ca145c28a8511183a11143f28755075a32bc2518c3108c6152c1f683c913be2b8c0fd80f300ba0efa593c55f09162de401b83a50f821f0c3aa87e7075a2fc41e48ce296171fb44258b27161610145958cbf091634f2585c55f082a2c2c2428b6519662bfc3ea87cd0fce0eb45b4848908de32bc5928ba5197601048dd85030a122e0a593c41108122c9c595c4850902330a593ccbf000633ea585ccbf16ea1f4c67d47ed97022d14207840116162dd467d8aff0faa1f343f38b69166e0f143f64b0b964e1f943aa87cb16562bfc5854b2b879e14545f68b2a964f0f3c5ab87d50f9a2c2c5b483c1075a2c9a585c3cf0a2a2c2ca0e83c116cd2d5e1e78b5697e32de45b48b3a96af2d5c5b48aff16552d5e28b85111616111406f8b5697db50741e08cd496d3145c2888b68968b2e046a285170a220f3c5a283c119d60eb43e787e9182611125c0c84b0a2e14445f684811aa610341ff8b811a0e2bfc3ea87cd0fce0eb42228ceb01b60f145a24bed881e102c200884b0a2e14442408b7919fe2bfc3ea87cd0fce0eb42228ce301b60f1459d4bdb8e9214ba587cb3709122c3a5e1cbc3091234f25dec481091e2ef25c8c5bd0ab12da606d844487d70f8466840038abe145c2888b6904ca000c1d287c10f861f2c3f383eb0886187c61a40038a2e144c2888003007a0f945ed87d50c3e1f9c2214b698abe1f4c24285170a262da41d2881900060f943ea8b910f9a0eb25b4c5170a221f0c3f384430c3e2d5a3e9c03715fe1f4c1d244498abe2fb45b480370892324c1d244498892312a5f6c26717ea0b7464f4b9196ce2c2c1e48b748893145c288861f01ba11221f5c5170a2601ec2db83ea9707145c28985150a222bcc1da8ae6969f16c469c91bd0ba5209e3f387d48c63145c28a851115c618043a386308fdb0eb466f47eb8c3e317a2adc5170a22185422187e70fd620ac41385d50a761682000c3a700021fb45f685710ab6331a3f6cb4f0002145c2888ccb0fda2e443f28b8308852e463e58d39080e32ca3f6c00110962d945f687ed05c22e923f6cbed0a86307401a85170a2211143f6876528720b7461c82cb193631b40828c1096a7196c5ad4b4f8002212c5a78cc70ae2332c66186c71886145c288861b2626110a5a7c00116112c561d68cae96132fb42adc23d18850006425800116122c542ad803b0916150c6a98bc3169e12143f28d3d0eaa0eb46718479186234aa2adcb150ab60e943e187e7169e122c6a94b4f8a2e14446a54b158a86145c289848516a61f043aa87cb075a2c5457f83e500f611e45c882e1169e0b741338265186d2e4628b851116a61f0c3f384430c3e2f6a5a9cbeb0916303258acb1517e2575430f8c46962b12145a98b91162a576caea84790c3e31525c8cc072baa187c62b4b5397ea575430f8c4a962b128c2a1853f08c249e400c83ed077d2c26000884b0a86156c5848b15006e121423c83a50f821d543e583ad15fe30045f88bf5180e133c2518460962b212c23c8b0916a6104458a4b898f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x145c288807f0a2a2b8c336809f0776011c53986e712be25742898ae700021954387850f037206cc3848559146a04740948b07178e0fac577923f108a16e4576861517950fae1f58339068a2ae412e91be88b705c422d409f80fe011c000809f1612144428b851515c634145528a35061a29cc4ae851315ce19b4add813b023a4b3c5d48b9b0d1e0f745e38043075a52bc3e7807107ea1f5c1f28bac813f144403f85170a2a2b8c25f86e700fe145c289851115ce257c4ae804707aa169c35e83d70a2a2b8c6828aa5000228d4186866d0a2e144451a8a730a2a2b8c28784ad038207440e9811d0d1e476ca5f8b9a808f01fc28b85130a222b9c281800100fe145c289851115ce145457186e7109625744af80470ab635742ac867507520eec25f94af2b660fd43f58418808f35742ad8047013e46dc25f92a2909702b4000807f0a2e144c2888ae70dce10742ad85f30cc11fae2ad94408dcf00042bd85770ae61b9c6ad8ccb182e1facaea46e7800215cc425807f000215dc2b985170a2218d45764505a7621b4a03fc9e90a0a000c4b5807f0a0a1c4c00086550e1e06e40d987090a2a14449da8d470dce29e457d874b159e10bc51e49e98a0a1a24000496b96de01fa1c3c1f9070d01fe282807f0a261454288874915e519660fd85308c630fb41da8b2a8ab7190c3228ce48a0b156c03f85150a2228f403f855b0a26144428a8af30002141453c81210c622bec69f9445160e1962318c5150ab6144403f80010a0a29e42898af30c620d0c55d86c11a8d18c636285150ab6144403f80010242141453c851315e618c433086431a8d18c600085150a2215ec2bb85730c622be44258ccb179632aca22819f1a6611cc6a9484b8c36185462e45058a2a14442828acf06da04740bb86550e1e06e40d98709025219642528afa8cb31454288896b12da144c579850f0d6a57a4af3872f154e19fc1848b9a8a0b04740bb85150a2225ac4b6851315e61c3c28781b903661c242828afb0d6a57a40948311160e2e6c33f872e8ab701fc2898515098214bc5b789e90a0e2bda0c6c3110319141632a84a5869a0faa217c34b07d501fe03f81d107f719b425f925687d713ec9d4877680ff12fc000807f272e0fac32283f9876a2aaa1f5c723076a523209fc39f0aee2e4203fd1ad0e3e01fc0e483ed094a10ca03fc72324ad000e38b87152b95000600087490ab60004a4a807e800301fc2ad884b07d60fec5c08b0b00021f641da85150a22180457c8b81086a2a5c14a955f0a2a144432d8afb0a0a04a2000c5150a220fac58583b512d60edc32c83a10002212c28781d7085e000c93f86490cb648fc57d40038002156c03f83eb0cb20e8406183f91616212c00183fb027e0f2c58780df2abd2c2e1f5884b0ab601fc1fd8b810a2a144421884330e46074492b8b6516cd1966425855b00fe0fec5c083eb16d2212c2ad807f07f62e041f58b2709ce2c2c08a80010a2a14441ce83b5076e25ac35e8977183629e45a285150a2225ac0d98b150fb22aec3918b7b295a53021fdc55b0006212c1fd865907a22e0a1fdc84b0002156c03f83eb07da0fec0018b33166e0f0c21884330e46074406380cb24ae0fac1cd807f00021454288896b16f6117c1d48026966f35042448bc696670fb41cd85150a2201240838b3316560ed41dc896b004e1af49db4b33820e0124281812c87f31454288888713d60ed422c83f88cb3212c2ad807f07d60fb400185150a222c9c2068659166e11bc6978b3b16652cde1f5855b000614542888d41166e2cee1e1958d01b62aac4f5465996e211bc5ba43fb87d601fc1db860907da10c21f5cb410b4e2de45a083c30a2e144400080030ab601fc28a8ae312ba257c32c83fb1096144c35e8b8908b215642d683eb19be2cdc5d28cfa87d701fc425865909022df41f58b3a96fb145c28880010006156c03f851515c625744af8b7907f6212c24086bd171211642ac85ad16820f0c2898b7d19fe338c5d2c04f075e1f3c3eb83e296fb01fc42583eb8a22145c28083ea9683145c001855b0cb22de41fd884b1a822d0468184811a9e10342058b7d1ab6036c01595c8971313940e484a907862e0e6a0846f1a5d116e0b6802687f72de432c85170a22257c4ae851515c601fc2ad80030002212c22d8d4107ba11bc1de83bb07f634ba22dc0010a2e14444af895d0a2a2b8c03f845b08b2169c1f9855888b7000403f8b790786145c288895f12ba1454571855b094e0fcc02e43fb88b61164267855907f6009c0248bbd17852de603f855b10962de45c0cb81090a12042378cc3099e32ea5c0ccbf08f2122c69384cf1a792de628b851110960fac28a85110a2e2b8c03f8b7912ba257c2ad865907ae0f7c2c5800108b22e042ac4b798a2e1444000855b00fe19641ef83d70b161454571895d12be1af427281c916bf19b4255465990960004001855b00fe2de428b851112be257428a8ae30a1e04fc1e58bb70cb212a42538b0b039207040e9813b00ba13941fd9392827f04fc6a046598a2a144428b8ae300fe212c00080030ab62de44ae850f1a0a0f545528bb71706010401f8a3525ba2ef474f830d1786084c2678a9517120dcca9f8aef0cb248ec6448c850fa62d7a5c1c84b000201fc28b85110006156c5bc83d5176e1454571845912be25745c181c9236e) (ReplayFast.packedGroup 6 0x301466a8fc921fa0b2478b4cd5847a3a342438faa99a328b4aac8ada99970ce47bd4cc78d6e545a661c1e903d6079c4fa923713b532fe5f6811123bd32be04e8026993f10d40304c9b976e0ff2630cfaf1f9e11ec7484c5789722be2623c4b323e52f3e6238fb093d30f2c1e486a1186e084400385971922498c6308c950c6a0f1403091af2bce1d244f48011007e0104036826d04fe095464f8c9b18ae0ed4a32896b19b2119c5e78c0d1f9608e499f4c0d933a0a745164bcf8c6a2f3c5cdc4b917352f3e6068aa693d330dc8d7806107960f243508211000e324402c806f01824bf465781f313d22f3a657cc3700c2016403780c118ae32561038c3698af0f241e58c91192a32bc61b859718ad32ee09d8b5e98af016491e83cb079232449318c6100c246bc33795e70e7e4cac62b803f2a0d315e63083cb0c6a0f2402c839d004e46d41b182fd04e604442038c57232e3e7c11c823d223132be6578c9e99671a8c39f8660995f165c61b4c9f87960f246488c9f239632ae0308c36993f0f241e58c910fb230dc64dc059077e0f241e586a100c246bc55291e702220954a324c95878a0e74007801f186e165c030885719d24f848e54c918e461c5c3514c89a2f255b47da855d1f65321632e865f0ab131d61ad926a98c3318461b4c6d88821dea630c3c9079646bc5a2c74b1689317e16a8f18943f287c1848305145931769c88c591de2121477d4c59890e12248a447f7826a12dc0a987f7093d315e14f8c572a5a2ea455bc34d156d2f3e5e780f698af459c8aa4ba38a1a1072551c7451745287e50f83111545312e78384811e05311e6238e911fae041c9444c4788da11fc7e881071d25164e2c9866d077d2f3e1048059073a00fc5e74c37878a0f241e595e5185a311c61b8225189531561df854907f9312e23684871fa6309474a4c37988e0f2c8148c371886186c1e28c2d2ada0f24af28f4917d61f1441685d50b6230a4236848708fe12148168ea7206a074c81c4c47846208f41e483cb2bca0f14616846d090e3d0c6128e7a9887310c118823d1e95310e7f28225206d30e63378300986f0f141e483cb2bca30b4236847f090a30dc11882251fa63f7c5c38fe6986f30dc11e902d206a2e1c81c4c379e9a3d0c5c38f46986b2c542864c2d985a3cf41188fb2985b08f41129020985330a411e8225204930a67e182311e7d11562a88454952308c4723483990722a44149829113b52a464e0829d152111761ce83bb027612ac22e8558983b306c79c82311f25306e11e900e982f191409f408184e602041354ab98ac2037455c45e98bd209aa60ac03700ee024c3b0876523921f241288c138a720e92608c061235e4b7c8f392c2981f3f1430f8fd8981b091c11c8fd8980f10f451b4c05a30a3f12600d0c7217e121484b4bf581820a323f6c0c30fd9143e356850e97e31d1c9164623a49e188a5f6c679293d2f2e83682c91d912c2e5858fb6978f133ca8e445584b2470a175c343054e48149fc82ea8733013c1cc87550ea61154a0e4aa5954a4b0a5e1c22124ea016c8e54bbd8af61982233c645099e119a5ddc2cb05ba0b84766417982f20b2416d90f482f33bec1618eda81c702dc28b87b70f761dcc3b681bd029605e407147958bb21e54709418982ba0d140c44bb78a8215443304bb5801e00fc98f4bad853e0a844ee4ba994c654b452d41a7815a069a5a8c6450cc107361b78371175235240e6942518e907360e68c0483a7133c5e941cd83a6075c0e281cd057a2d446484ba9980a0dbc1b882e105962eec9e08c74974b001c3204b198a3a4da257ac0c1163106c68e6812a81d7010457a40e581ca06c40754b9b97360a7414f89f497372b3c25a8a2a9723120c2408ec896272cfc589822f17b11fce29484970fe620425c4c73702be13cc5f34b83816e4b8c5a344cd87664e042664b81898247525bec35d2bd92de61668f7296eb1d2c67e4b718a7e152c3304b698542084c05a85f910824d040744b67844e08a46e04b659b563fba5a2c317168319bc3514b3d89a2118259dd1352add2cde2a48551056e04f2599c15103d24e1a593c20904e12c3e20a95af08392c2e7bc90f905923c1a584d39901292c1e2b7856322492bb62b0957495d700dc55cc15901292a9e891913308f63b9a3d5c4210f550a3e104828e954b477c8d74a339a0a0184a2949e986e204e4a33896b8cde0bf2425c03302f6025a422c1e903da266a3f5d59f1c5205fc72b4203840601dc3a9470f981e1c3c3f58b3c8e1f1c3c62c8239044a325461680570b1a2ed43478c288ff34e6c40c47eb847631623d5d55d17d51c3e005823d18b11b5e39a86d68e1305b40894705854e20dc0918c150f551b9e27c81e52779182e71d920d2a91156e27788488a1f13c49d244a589e24f5499388488943070490b442f8cda129a1f5c7050e06113c25084cb03731ffc3fc41b386e6182c397407f9ada35e41658d68808f079497c4001800213040234001808e48dc03f80010caa1c3c28b8513037206cc38483eb158a12942878aeb0a1229c42178a328a1f141c02344a597b6011a1f5c047013f1d24a4a404780fe000428b8511008e027c51a85170a2229cc08e868f02520c4c5cd409f8a2a144428b807f15c612fc336804714e6000432a870f037206cc384809f2b7e2bbc2528a34813f)) (q (ReplayFast.packedGroup 6 0x3a541308e9e8eff07843bf8189126624a449b82a127a11dfe0f0877f24421dac4088d5512be260c05b82a101cd3b6e15388369d9b0e6c1cf84130bd63a9c4c1843f12bd3a9e21e844112c51dbe6ab88cd1a7e0e6c1cf8413011a17342f581fd11ba2364150876e9d3f0e7c1d093bb09ba072c38f91ca9d2b0e7c1d093bb09ba06fc389838c92ff13b44bf4e539cca394c1658e389ce30e7c1d08c7e9ca317dc97740d58a2e0a9c4708025002a22ec092813302360c2406a8eb09c6f1d141a994c924f9235646a84f309f225e246ac8d909d62352703c5f308251dde40387830eed35e625f8d538cda52ea3a0c90b173225122c2cd5307360e7c6bc8d530bd616141cd839f015a105a2c2c4e71aae250443c8d5326f6252c21e81ef119247f43a0873112a60ecc40892210b0936ae1cd839f1af317ac20945838246196ca514165868a057435583670e6617dc21f80b70a2e13ec0c493230a0a1de42e887a90fba1e3c32b816526222d1c2c1878c8b0b13e41cd839f0742105c0468189124a2c544a3834d0b091dde3bb88a29adb130454d4d5f8cda12f4a5d4d539aae25044a785f710f210fc05b839b073a0a849488d5f12a61ccc6a98d6d01d21db441d94090c51358e1a294109abf4a4443c8d53129e355c4a0843f016e357c6b1894a9adb079c4514d638a0e0e6c1d08dfb1c0e11cc7054d5f8542277c4a381ef01d21dac40a84e9248d277e1cf83a10d6a277a6abc60d1aad356e49286a9162a251a6abc39d073e033421c4d5390f201a44514d4f8b560f626a5d18d22e611e48ca4d498c0210c26a3c1692775351615192308e0303343804d41a3564b2269fc39b073e105269ec2dd1efd34ce0128015025606a2697d465242604340974d2b862e0e22693c3170cde0bf40e092188b4714fc2a585a32039342e8d793b89a0f44c47e682cf22ad340e68182dd02f1340e6818e97058e3a02681c2c505be3e12375c6eb0dbe1cba67fc4050fb1135e26b817499f707e490c4c939926111a675c1eb03e228b260ec1e509da4aca195c5c70656097a60dcc1b27863072548cceb044a2a42675ce51047a38da585cf791615339e0fd95a2986f0e741dd944d16bd1b5e330869a8b7707ac36b40e18b7216ec39740cf81c230da03ec07d019d3066054806e8bc30eec088c67929c5038607083c907960e741038597235e04442f086732b7d044608885eb01c11b5e32d84b90dad044660c8111255603841e483cb19ce2a9467791af258619e42cb8207073a33ac7c1865119c533de150829f132533be2bb8b5099d73034350869b24521d24675812119d133ae60684b919b133a67958e9105963b5a673cc1925860f2455291af00c24d54909831723cd3066070806125be098c066860d265610d41da8059022201bc01f80112556165ca188211040e0f141e5839d260e101467181a908c63064a328ba52b6e1d2c3458ce70fee32ac72782391db9339e5d68e710c3e3cb4acc84eb09f211044d64c1980b20444037801100c24c1c60c92ab007e038421a8405035205d41e480cd235e0f2c67386a1062e56dc0ff4ce780b2165c91e91af2862076c98582f521d5338e2f885e30ab1337e4fc829d15bd306602c81111831336e1b1826899b327d466ac29d15b5332e92085590b7e472a36bc4f50dad32ae09081231411325678980dd1c61044602c8597040e03841e483cb073a01b403080c1015234d4088802723e2095c39187170c1a022c5528c170d35044603080a92996016410394310b2e48f48d780e1079232ac0888aa5086a325409f86730c8e190434582fc995f0ab43294c95879246bc088806100da030405494cb1a6a0e7402c82072862165c91e809b079604a408982ef0d410446070806119564bf4131806d01824cac00f80a925ae0e7402c82072862165c91e91af01360f141e483cb01d6044464a8435182e17ac62e8f83232d325610380e100c246bc08583c9258619e464a4cab80c2081c070810b07921c8c30692c3192b17c422e409b82c607cc0ed80f7013646d2560c73f0d452a16267850c821716e42df92fc81c301641ce8c9519560384036810b195d27a621a8aa482172a1407089e9186e165c914930b0216044c0548d34821730dc4f48597250e0bcc02c923d195603840608373192a0f2c1e4839d021607e407781f319864bf4995827304b22b041b14cc3850209b2560cc8516592a1665580e114c34c7409440e180b201bc66a80e107963f2c4f48041186e3c6491482c922111fdea7b87f714c20d2c56047f7867a2a12070ccab13d20f1402c8c370b2e4c2c943923d05e60384037800f002200fc1b9935504e609b41ad8383070a09fcace872f03b605d426b841c81c30f241e5863519aa038402c8cab078a330c3fb89f5079618d44ed8c370b2e27a49438303078a0f2402c806f1996003c01f89ed082e107413683b523be172426783fc8fef01641e583c9078a27a4655863519aa038466183030756018c14e8adb087a2b241da930715a2303495687f6998718d4661829d15362b7c037803f083a09cc13684e70a120ce4127825514da552c9d78ab4998718d454d89f900de303401f841d04e609b427385090672093c12a89b1139e04749d740e1998603844ce4ccb8e7a018c0378c0d007e04d425b8ccb04e533564f483cb078a0f2461b92292556) (q (ReplayFast.packedGroup 6 0x139c1c88b6b129506b60c28953035a252c2838d3e872306142838952835b16144a7887901aa23b428784e716d606144a981ad0a02251a0d6c87901aa16148cf894f035a07bc47685f909ce4ac41cc9247030a518c2ae8b5b101e1e6c420858124a216cc3fe895310b20e4428591f511921ab4406450f8b0a253c0c289531ce2562c4a385cd09d21ffa1ccc879035a07bc2c2894f0e72035447685f9233e02d40c2895310b20e4427392b1248e518c213880f102a15742bf879b0fba1ff43b59251262203a403b85b7005647d42ec850b0a0220a446489470732143a2c2c18512a60e6c1cf85e7082e21e40c289530c66141c4a581ad0a1623240f084e701aa23b405a808d0b0a250414980e70ece1dac3cd88152ba2149c485866f100518ce0c289530bce1e1a2fdc4b12b0506b6220843d129e16144a04185830a232405681ad0b9a1dba292c0a7119106b63ef894b030a232441a8d47128e13ac31985fb0e6a14443a080d511da0dac331881d0f1e205c3d888470766149436781ad08de132a331c7df1296061446488351a8e251c27586330e6a1d0433188030a4a204440f8870906b1f7c4a587350e82139c41a88718cb61b3a41ac4e70c6617ec3ef894b0e6a14443a080d511da0dac4268847102e1e3c2928663100712c425994bb128918ce319894f0fbe252c0c288c907360e7c2c28941087a21e405385eb082d18ce3ef894b1006139c3ff863301aa23b42fc8735030a23243a08503128e21c431392b1155a20ec41a81ad0f62207c9b848718c220354aab48038fbe252c0c288c91a8e251c27587ff030a23241cd839f164918ce1ce839f087618ca3ffc0d511da17e43088879233e07bc22092b08fbf0614464839b073e14243cfc0ad08291e1e1cd839f08251de609a88a28eef0e741d08b99121604cc4514741873e0e843558d5a8bf70354476839d073e17d42fd8431128118cea758940830b06144a581e50e6a0e7c1d08633162a2494352c15d068a1aac2c14633830a252c4a386331af22512319c4f903ca1cd42598d75270214a20c2c185129e357c4a286a5128e18cca6288788d4b1d2427f9513277518ce0af851303c2035447680b50bf21ccc1b5839d073e0e846ba844f0e22200c3ff87770f0e1e7c3ef8345093a49445a3884322fd061606a88ed06d60e6c1ce839f074216144a088a30a2e02ec0ef8dab09ce13fc2f58947082e057c046811d030a1de43fe875b1aea04cc3a04585873a0e7c6a442b9815209a206ac0d50572161431988c907420e7c3528b15128e057c4a986a910e2252c39a834d03ca160a352c6a510e32bd406a46a581aa0ae42c28633124a254c4648d5712820e6c1cf894b0ef610ec4a785eb2a7918ce0fc86a503f200742a69219044248bc13092d68c0723544bf88e08b0b17cc06a839b073e54f215cd31d01ab161431980d505722dd4301486586a235023a8cbbb02f1180e3a8860311ba355c466843f0aaa0ba401282b5003a153411082a1060e41dc00a8025112a4a4409280691b4a1a3c9b247ad83ce01a45b042b981aa0ae42c242f385e60882352c74b07190ae62aa802526aa0adc6938b75118103562c286330ea2139c6ab8555004a0e741d081e10d4a4d543d680d5056e0ae4438890f120e145c05b834302360d9c0ae81870ef21d6c098813510ca244a15ccd27124103563d693550ea2355c012855505d20ae40bb889112ce035449d489183c2139c44889290a2e02dc1a68309113e057c49784ff282624ca44fc13306d24c949e5489183c2139ca8447ad8ea2355c3d680b7114d1eb69aa87510f5a2274438c555004a0adc69347ad9aae21c49aa87ad02ba227a438c517114d1eb69aa836903c222ec44f8871037a1eb476d48718aaa15142a9854d073a0e8409881371152219633684ae8edf0e6c1cf84168d4b161430185850e8a0d741c681c116fa0c0c9aa86330a0e1d440f084e71aae15542a285530a9a0e741d08891011a140443885111d4e1dbc6dd88af116e227c35286af0e7217dc923836710c936ee08e84b9294121c60f0895f126622cc28b80b706ce0574438895ba64a4e0a448c58506ba17cc1394871873a0e84099813512322e644b648659152203c25786630f1d1dbe1ce83a11252257c4ad88a70d4a047425c8957294e2e6448747519b76222492983390c0622343a88cfd26aa0d744328871112205743b787330b06077c4304dbb9b76180c4464dbb96ea21940f28d5710fa139c2fb873908760ecc408881724421d2c6ab887d0a2e0e741d0935510e221841b3815d0ede20743318dbb1a560e3443681c10cce12bc4404dbb86724f2a3b7c39f07421a9c35586af112222143a2835d29921392319c5850ede180c3194d339fc60b2488346339aae21f444681fd111210ec699886d1b7612c4430877f28fa2044910874b243234ac0df81f506724eec4328885023a18ca6ddcd3310da19bc18b874b0d3e34ac1ae8e9e9a67223443081fd111204cc186874b0e7233f443092d510c91dfe27b84e910ca351c442476f8b0a1dfc3b749379b76387436690188eff02b41ad8d328edf16146ab8d3f011a4d543b781fd1d9a24dc3bf8e951d3e25fc1cd83a1252222ec0348e009d3f15542a286609d2b00742a6874524aa2df41ae838d0e3e070c1468317044125fe4bf89868eff2354301877e926f) (ReplayFast.packedGroup 6 0x6341ce83a112be09f43ce87730f4a4fec4b6866d095e22cc09881e902a50856093888d014a247401086ad031a35e4a628971116e260c333813727d61dc43b987a30f6e0ddc10a412781a24a440934377842623fc29580d4824f2484093818d2a8213046bc80210d5a25c44c188b70cce04dc2f793eb01aa1dc447f87a32b79049e052839b073a353c48e402180c60ddc49088b7031a5504260898303d635e40528aa907321ab4012839b002a0e741d083d90d1a1a6489a8b3b029e049c3b980211026525c4c5437786ee22dc034888c86ef018c49040a5814a0ddc03195410d320e6c1ce83d886ef029446e869106ed23760c688dd063923a6090844f1191237605288e9002a2374012812b0d3224ea4a0c33b1ef524ee1cd83a11d7e24a67518c2d046255a246ec015004a0294095869925220e641ce839f05de4afc5f888b711ba258c6268c5318e6048411e84211d1523a605295410d2200941cd8015074204ac6c544c58e7a131246ec0a5062e029c1ce83a11732063445b8971026a0c74356818d0982260c0909481240d02961ce83a1173224ec4b888b7026a24a447486ad031a13044c1873d0bde4b5444688dd03e602940e880c1257e23da49dcbf10b564afc0c24929814e1d2c06a92bf094223da492c5eb04d5243e27b925891230a4444c480d83de06341ce839f0e7238ec4488441102a243c3b588a7101a03a2356c925125213043564929924a0e6c1ce89290b5624be94883d892530c4c0c688b310c222dc71d844103de224439c881526b220cc44c8d57114e243c2fb93aa924b0c3c18195c7014d24861cd839d1a9d243e05b843d258a534a485cb6716c9241e260940491ef19bc17f48ed8e6a14a2474c18d063906e647481b90ab523a6227949a8ccb1994a0e48e182ba160a46ac39b074245a4248918291a33c6c23c8efc91930e741cf83a11e1a3c442108f0891470e6c1cf80a911451316262951e918307ac97248bb90c20e6445348a38be6106a44fce7d1d560b2c757487986a21dba438c1351155212e0f792c490830e7c1d0878f282e1aa44748b1511ed20d6453813512ad1d061cd839f0e8106362588d5303192076942838a90070a7c1b2418d831a12c440e880312da500440188d10aa615342a2855511520634012839b002a0e84093811d1ace3c0c2358efe831b21e441a8841031920d62588d52831b20d40c694bd014d0636425818d12ea2074283896c831b23442a9854d0a8a155445481e910e2023427387370319207629085550a8a154c2a6884110392256139826d069e097a448c2a30536035444c487190e2200e43c88408a6f0e6c1ce8537100521c6438839d09620e84254839b07ae532c948487190e225b443cc4b1298a1ab2438c5550a8a154c2a6881c90b30d2c9e5937d27cd212e2aa85450aa6153445484b90a1225b2420c4b3096a22ca41ac5550a8a154c2a6896d103b12e4454480d815e10ca401d29107ad1ffe337869e8fbf08a41128dbe8f3f08ec1128dac8f0f078c0af81868ef31de411c822d1e891de67b582271ff11dde33782fa8edf059c19744578a2a144c22b475b8e9649121acc1bf09c90c7618e875b06c215542a28661004a005409583588eb715540128545002a04b43ad866106b11d6e1cd831d073e1d6c37986f508251d6e00a8025025a0d62367d1e921cd0dde1cd839d0d1e0f5218ec31d07360ddc8a38beb0f8a20b4367839f229a0e6c8a385550a8a19843628f0b0be6457a367c025002a4584170812b1ded0dde18e83770eb60b7416182db0d9e2fac3e2882d0ede0b6c16e8555004a151400a812d0cc23caa3b7c025002a0e7c362812d1e563c3c3788f0b1e511d7e91b850c8eb70e6c1cf86ad0e8302a420a46cf8736005487b84511e011ab694895408cc711049ac4377863a0ddc16e82db0aaa00942a280150a1619840958f2a86ef0e6c1cf879e863b1ab43678fa1073a3eec1cf8fc107363ebc0128015063a391403c83770ec21d943e587c9074a14e403c866286ef212c04b8e9102ee049218ec31d1eae1ab43678fa1073e3f041cd8faf04ca3dac7ed85670b620e948ec87c50d9220b47ee85d526de1a3c1bb8f8e8d9f0e6c7d78025002a00dc01d8e4517ae3a42356c025073600541d0928918c204b40cf8fd6863b0e841cf8fc10736155401286ad0f2e384c18d82b71efe0c747d092891fae318401280151a311ab61cf8fc10b6e01ec1ce8fbb0ebe198e1f384211f8918ce01b807901261d843b287cb0f92304c1f341598ace05621bbc33906ee029c2c2c74b071114962b388188a1f0b2c86943eba6f208946da43918e3a1c4c34f435987360e847529175035b3cac23d918e830b306cac9415786d20dac47240a78722252c28881ad030a254c06a88ed06d60e6c1cf8399128202ec0ab850f004223240f285f306b2105c4a2808d0eee256c451402193be00841cd850b014e2c3a1acc50f06b2203c1f5450f830a254c01081ad0732277c4a3839112960e6c27384ed0a4a2c3a1f5c3911296228c25b813502ae06144a989df128e0fac2944359835a0e640ab80d511da250405d8391129614441b587790eb5055e0c2895313be251c0d6815702be058446489250a160d64a054399873a0e7ca754391835a06149a28952835b06144a9839b073e381c0d6808d0b0a253c43c80d511da)))) (q (q (ReplayFast.packedGroup 6 0x1e0495b84e702f21ab43a1947a82f31ab41af88eb12021b5445e834b0e821eec3d987810f521e9447a815311ce0d8c41b87a3022a0b340bc47a586be23ac0af84f310b2225a3d1c35f11d60d2c0f1815d03060234a9846d58daa1e761af88eb0622225a36ac0ad0f3a1ed440f890106be23ac38288e7067e23f436a88670f4623e427a8e5c8f471aac1af88eb067e008c00981f70cb64fa493088f509ce05a464646d58f461e743da881f12021c1447386ab06be23ac19f88fd0e7653c42e693090daa23bc27385f72652360421d88f88f470d7c475829f11f91e763a089008eff02b4a9846ad8d5a1dba3bad26701f51dbe2ab85470cc11d061af88eb27ce225a382c20b04120d543b746ad91fa1c1445e85ef06ae1bcc473815d06be23ac356873b112e1d043b8c08d29e11d061af88eb03c6046c0c192210f6a4f92382c3610bdd1ab61af88eb0416082419c927b0676239a2f4c35d041217a21afc35f120217ee1ae85ef841217cc135435f8942238c1af85fb0bde239c2ab820b0a8e1b1435688bd06b60a9c33090f48d5b1ab425088e30612225a356c4a111c60d7c2fd85ef0e0a239a250c3170416081c17d82f90e2a12822fdc5fb06bf17bc473834106860d7c48042b984120ae22fdc5ef11ce082c00d80130bf622f435688670e820c5c471889700de0a9c034835b1bad1d062fd88bd0caa082c1ad90ea8d5b1d2cad4435f86be22f2301c11b112d17ee0bb80230026225c09285ef11ce082c10385fb062e238c153811b1d023a6c1128eb08bf7082c103877711c60c24153811b1d9517be105820910f222f42ab8547069e49ec1978901037e072c0e7834d0bde17ec3308179841605e47d445fb86da004c31d45ef917a0d3410580230026225c092811b02e72eec742415382e6054a2ccc2a9066d155625b88708aa719f4344872e8a9b3dac2388f688a8b15bc2b08f6e8a6f3b045c88ec28a571c8c38b869a895f431c1d0cebd05c23d9a1cfc66b0b3106b675288530bf606b21ced1a721290e6e242846f22d90e66240847f08d645c21bbc4f109f613dc580431d8fd64aea10ace6f22a205f4779418d83ca078c0f089d882a7082c10486c1066d050e0f181e110e9049e3a395d681ab050c0a38dca814f31141bc40a58e764bd2012ccf71819008639d8b32803b07a4ae288aa802b063418e8025002a35e401084e7098204ac0a9801d12da03540908214803b054c00a818d063a00840528025025613041d0839f162a1ab41cd839d026a049c4998121042a0ddc59d869907b2018c00e8151014e1dc418b87a329ce246200ec01d0d5a063439d894086ef007435685550a8a1a4434686610de23bac30a8eec842b1ab41cd83a11e223b8c34888d0824f054c0c68d790042139c00e80d5024e4b4ca3e4153802a063418e8d7900420294012812b098215541d0839f162a0adc2738545116603544ef866118e5049e00a818d1af20084012812b09ce1ab41cd839d01aa4fac093935a814b063418e84c11af2063418e86ad004a0e6c00a839d074202944b68979025622cc090844f11923b944af8699073224ba052c02109ce35e40c6831d003a1ab42aa80250a8a154c1cd854d002a0e741d0812b01aa049c1ec8063014a203445488af1176113c46491290d222352093c18d063a1ab43468699281d035600e843b088222ec06a89570732220206ac01d0e721ab40c681eb026a0484a4240219af200841d0839f09ba1c4c9dd81bf0a6a39c46a3839d16562c5400e8555004a151400a812d0cc20354093843b119a1f8c4b341278aaa15143308015004a04b44c387e311b103562aa85450cc20054012812d056e31ca010c741031a0c7400e84c101aa049c6ab8153111223ec14d802082a70e7c1cd84130b9a1054046818d063a130406a81271aae08541ce84310bea0054012812b0742054c7274215803a1ce4430889903de11048e84153803a0e84090815308822204442877f089e3c7a0a9c01d031a02941219490824f0074356818d114e257c43e883502423b3439c88c081ab0054012818d063a04ac26080d512da25e447488b281ab0054012818d063a04ac260839f07361054209801d0aaa151421d85f3015a19843018bf6814b007439c86ad031a04848f64021802a009409586ad07360e844598ebf02421a44759401d814a1ab40c68021024e085400e891d111a35e4a628971116e260c09b81eb02a61dc43b987a310264fec10988ff01aa4af4a4b84e71146262a0abc6991b4900763a3801d0a9a0884012839b002a0e746bc85ab0a560ddc1ea8157014e0264348812b1275055e3a386390bea00742a6822123ae055c356818d0522224447288fb11e604cc9f585110e7a199ca6387711082240a1bbc5ab003a153411092911b4908560938021003a02942a682210d5a063410a8d7906ee035405384af0a6e21b4440886910c204dc10987748a6f16ac3a38025073600541ce83a101320f54348812b1d7d12be2958889095e2462295c4c10a6d12be2d58747004a0e6c00a839d07420264a6283d511f61a44109812b1d450dde6bc801d0a9a08841ce84af1a86475ca62852b123223ec10983768a571ab40c681f1240e1edc3b987a50a56244c98b889c8a571ab42aa85450aa6153429588a929b22262295c6ad031a4dd2257c5ab07360e7449743778d5a) (ReplayFast.packedGroup 6 0x40fcabe82290b6e01ec6e1840f0796422c84287ab210d05e6aa7894903d62282071c17302c2038c1378161051e05e4104953104d61024844428f8efe34c2138c1690a06502a137c77f118907ee9e783b282f30a4405740e381c605840b981771a6205e427d80af040e082480b905504ee423a0bcc2091b72104413440e382c205cc0bb8d311272038c057816112a20a44104826b211e101484440e382ba05844a881e3015e0a44105820709ce05e448f8bed12e609bc071898509da4bec4be87bb03f625947688135117107ee1f6914b1f36148c114822b229a37ac1e9914e81c705844a880e312ca082c00d8207002609c40e081c303f60c0403787150e46406429783c7086d038e105820717da25cc0f180af05220dac13881c103f60be444788b906063594034813501c509c63a4853484df081c0b08951015e0a447f8417982c225440578291040e56920b9c17902e6247c1058209065e059c46f80af042605844a88291040e0d1c7f8417984160824197816702c205e41378349118909be1a6817982c202bc0bc821304dd05e61058209065e059c19886a702e6054c0578909122a22fc14881e309e605e2137c20702e605841838319200d05e65c4826f26a1058615c816082e7082c103820906620cbc38e948282c302bc105820724a612941af8161111e26240f784410e724d6471d88b900d212dc5b4897317da247a0b0c0d706be494c2528173111605844bd8153126a082c45a806906260d0c6eb837d054e246a0b0c1ef015e02d4288820b040e0a3c45a8069062605846d787770426246a0b0c8b5015e0dac105802300261a3c18b93651236045409281330f0a1c140b0893482e7035c92984a5015e0a540bc856d11060a3c27586a9015e17e439a820b00460824009859b10be14cc0f585b50b9a09c404680ad10c604940af811b02e614122dac6230f4d15b692984a501ae05e439a82070412054c43786ab0ada16d430182710b9a102c281886303ca0d140ae884f27163164243828f0d1e48d46f4460382f2054c43786ab0e6a217c29981eb015a238443145b5840e14cc9c4456d89ce13e443180ad0ad905e605782950bf21cd410380b503de11049ac92471aaa500c27385b5011a474407385cd0eda24dc41d81788b6b02bc05a82950bf2082413885cd0c4e20ec3b687ad115a224c2b6c1f526e509be2e6826e8a67082c1048343069a21bc43c8862894b2614252820b04120d0c1a6893110f2235a252c8870036081c0098533094a01bc6d844a5910e14cc00d8013094a01bc6cd453380d222c2252c0af0036004c10982270452245c037837d862e377a1b4c2291b850d7e1048924851f081c6d241bd8e2e070c90b41798b3618a2066c0ad29e102be0bc82070412489c0bc80cd26be02bc14781bd111610f44b0428f841605e4a0a871f0412081c14381cb066e1c8c9e6935f00264b4490e828f054221bc43582a70f3e3df2147c20b111624d448d828f116902be0bc935f015e081c10480131302221c15081bd25a24872190c949114212dc4a1428f854e01a46ec41bd815e05e406681bd0307060c44341bd815e05e406681b9888210fc4ae4183887621ea0b2c4f925ed04deaa2883d28bd035e00d801300dd0336066860d051d02be0bc94150e2e1e640bc9415040e082414381c30e2e14d40bc935f282a081c9dc8209244e0a1c05781c30e464f3410581cb0e3e0cdc38b85f509ce4754258931509fe12ec190836903060234208826b0672035c4b9892b10b6233c0b2896e81af05e4a0a82070412489c1438723279a082c0e5871f066e17d406b892d06be230a06bc51702f250541038209244e0a1c0578723279a17d41b381b911be262448f897d03c2057421f81bd0cce04dc35780d70c324a3a0dcc179282a1c8c9e682070412489c0dc885d11a625ec0b2c1e102c906e642481b902c2201c45f878328190da6447886b10de220c0dc887e864325944868955124e06e44ac418383060c8445f88c311a606e446f4321864224b41afc905126a24e41b486670e661c42190c20929e217341348339037a246c4bd81b9131106f60f081bd094a25f20dec15d06ce078428b86ab0e66358c42688470fc206f43c7849d168d06e633381b8830725cc49588cf12de25a435483450e6605740f0858282f308240bc81831249094608d806902a1060e19089010f3a094445e855511ce05740bc85eb06720d7c47581e329e202340548867053a0de43dd87810c06060a190c2510d8a240445e835f06c61e940a988f4863f48843da837884a305e4128935311f109460bc8251015a17ac593425184a20d8427a890084a31c14473877f06720d8448086ab06be23ac39b87410f6a207c32d86d282f31ab40bc82512b5622f2171d1651f460b2c87842518c060d7c475834703c623f439d879d06fa1ee441987b30f521edc3d081790aaa239c0ae86c50a6653bc19082e305ca0c7c353870d0b6a15b401a80770daa094447c879723921d8c414943917be11046a24555841608241ab927a8a670d7c475834703c623f439d879d06fa1eec3c081790416081c95b82a709ce238c2aa88f90e861b5438e830102620704299889709621f6a2aac20b040e2fb4478835f11d60d1c0f188fd0e761e741be87b70ee6155444b46d586be23ac1a381e311fa1cec3ce837d0f76)) (q (ReplayFast.packedGroup 6 0xa9e3b09422853304d44f8426f82be09ba14bd063218e0b2c7b342778416081c13b415d9ee63d6c16688668287082c0c14127a1063d741659058819b02bc09380cd052602bc14a888a824f057414b876f01c61bd40a180af0416081c427859b0d1e19ecadb8777024e245c48d886b29c207bc2fc830f01490a5e2fd876e851f0fb420c41b983de039a0b9c7390c51050e0a185570a8e35b433041538e921f640e18b808287082c10380cd109e1a3c33d82fb024e246c4358441122d049e0578207273d033606680d78c02049a066c1b902e6050c06680d711aa054c0aec5ab109d054e0dc814302a610f400d80cd02e6035c0ae88b10416004c0378069030736549e48dbe82a7054c0c142779fda216c79a4153828606e40b980cd01ae235445280e30aae008c0098277024a232c08d8b5902a509de0bb88e48307229406681b9028605cc06b815d051e008c009812b0242060c32d85e912c9060e104820b113e02bc42482771d9105763a695b50aae151c28386610c71035e4b0894d087a52ac4c040cd828605cc0dc80af03da0a5c0668961087a260406b88db01c60ce4091815d0a0e13fc4c4897b0e6e196c2f7415d8026008c06b812d11b6038c19c85570a8e22d41bc896f09762a6c4c486610fc5035e071833903ee142429888b509760de44b740cd819a050c057829701ae17ac05782970046004c091812d02a7082c73f8eb10c6a0af41658eb30d1e2f2a06bc1430046004c092889301ae048446c41438286038c0a9834f10dd054e0a984a110d5054e057820b0036081c0098213054e3fb479b806f0f3d050e0b9888b019a218c0a1815d111e21d439b80e3067223840a988830d52237a0aec173111617a40dc8d6d110e05cc445828f02ba1554437415d8e7a179c0718339015e0d8443184f702ba0a443b88be682e706e40c1837f02e635b444741738c22038c19c94ab053221d43a484c12aca14bc42f886302e6139c27f811d0f76220c3c0878686ff02bc14d843f1ada2594399837f295624fa1bfc0e306720dfc3dd8781114a038c19c874909821e6429788cb09ce13fc08e878712b1239607188cb06b624fa471cec91d620b2c73f48e186c6038a46fc15f0b0523660348d7e819b17ac06641b9837202bc07188d906ba237646a829110e9236606b82072439235614980ae8c731d342d5948f0c7106e63b7820b0046004c0958c72830706e40c148d38d72117c67248c58a0605a446248cf8ae61982466c5a90b4e1562464c889034923160f992a691870844941858d000d23067d482cd1eed22fe0658026917b1bd4322945924f922ee2538d050ce20ad245cc7230e2e1a721bcc121062212d409a948106f122de0248c229167163410385730d0e476c32088af8b8e15622c7c58f2b5922b63238112802b0054665409b802a026a455c015190922a600a8ce28b4700542d14455802a1152075c01501d51af600a86bc80bb005402e445b802a116a453c0151e65058e00a816291470054ae146b1802a1ac2450c01525d9227600a933a91370054af44323802a0c8a44cc01516f517f600a85fc8b0f00542c34897802a47c205fc015017d224600a9240911b00548f14889802a4e4a051c0150145215e00a8856910b00548e14881802a48fa0d5c015035521fe00a921e90fb00548e7487b802a46d243cc015236d009e00a80268ab300542ac487189724a2a436cadd14d64ebc55948699a6a022a326ce271c9111a632684d108d1217636385d6909b008c009884d10ba219e0958e7e90bb213c105885d0456218683482cb21b92176427820704163fb442dc2cb2001213608a884f04162134626822b10a72de47ad484f840e0614009820701c61dbc37a80230d2257940958853109e216c2418f6c90b7082c1158859859241a2429c20b040e3fb479a82c91d31213e73f822b1d8921361058207109a3d341649004909b082c10382e12665212610582071d5239ea423c30b1081211618383131135210644d8911096e245a1b5c36b082d20f62708b0e906f082c1038c38906b0794487439b89020e6a414c0c319fd207e19c8d02901b0d2c5c447ed967e2e92305c22516cd07c60f8860a8fd712fcae645338aae14ca2ccc16b0b311f863a58d2a8fb7193459e47b996362c4a3dac56f15d91eb60f88844897b12f45ab47a782da56e23d2c6692b7d1e8e39e959a800300045d8479d800231423cbc001196d1e160008b2e8eff000468d47638002345a3a1c00118e11d060008c8a8e2300045fd470580022db236ac0011a3d1b4e0008cf28d67000468746ad8002348a333c00119ad189e0008d128c47005413a80af258118661a295388c07079495945ef89e652922dac3610d6515b610594ec8a6b0d34a6645338ce646ca282c4892af1129619d952c8767078ca6d437da5be48aa1b5c41d0a060ff21afc90b1e6a3d741198d94853302bc14c82970536253214cc299015d0d0e69a940a865f030c3ec42b9815e0a4414a894c81c717bc071428f929221d421e893e84df13cc9e541738e6e0dfc6ac886282c3000465040e382c205cc071828f12a2248c1a1816107c202bc103826f052a0a4c4a688750fda24fc15c8f3b047636c406790110842404a15cc0af041209dc1128f52851f038c0b980af05220584a98826f015a34c2137c20904d654c41038ff11ebe) (q (ReplayFast.packedGroup 6 0x71e29d83e682bb47dc65840f38c2a47ba016c0572631002e0af8c1c800f0d5c286400585fe03cc387948b000e0d840e7800b000a0b8411a84b104ed002e00380f30e1e075400283ff1a1a10345c2815d06c207640e383cf005a2e5c00541d5800e075494e415d800a0754003839502ba0f1c50182e107824a721cac00706c2073e60f847d171505760038bab05c233c2002c00705fe03cc387800529160d82016c00716960b84588400b80162eca002c2ff01e61c3ca458005000e11bc2388bd0800b057417f81cf005a03cc3878c7718120e545df819f020a50840968b77001a00146b9851a82bb0bfc01680f30e1e057424d8c77177e04140cf812489370574003849b06c211bc5e8449b8a3e0bfa0aec395000e0754238815c8017001c0054395800e35341708c08801734941708bfc800f507c24d800700160e54601400b800e0bfc079870f0dea00b42bd86610c8e2f82003c547000e08ac005449b85fe03cc3878a39039e1a3c50142ff805a03cc38785550bce146417f82db140600146108105025206745ae42ff85fe073c34881d51946126c2388ca48a33073c17f85e70a320754601869108e230222aac2ff039e00b4079870f0bd22c8c58b8b1f05b62c4408294210aaa2c322f4c5e700160bfc11b80068bcf0bfc2a3c68f039d0bfe01682ff183e320465682db17a204146108b4b05fe307c11d8c6285ff073c2a385e705fe1a6465242ff88de0bfa2f3c02d18d22fa41708ba1020a03cc387800528422d8a2a3c2ff05ba18d416e82df171600b45f0851d820a51da17fc1d5180634ec16e8ca283ab1134a0f942906c1073e11a81cf1932075464182dd17c9075617f81d504da08d45f2802d18ca073c64c82e1173a041407994210e1d0bfe11a80f30e1e073c64c8be505c21fc45ce41d5846a073c64c8be505c22e740168c65064a047c2a5872503aa4f0417f81050e5230fc11d8b210082015c44b931a839f08d40e7800b000e08ac5f241cf846a00b463281cf0ae6191c079870f0cc21bd42fd41cf8ae608d40168c650c8e082c079870f0e5a1c840ea8719039e1c9451c91a328e2147417f402d846a00b416382c50586307c5f2868f0a3303cc3878a03000a2f245aa402d8a320b2411a8be50a320b2408a82a5005a1a44a0f8b9308e2300a28cc2a5046a146428f8b9d14061a3c016451f81e6522c3874519893614645f4449b846a320c3478ba101e61c3c0028bc916c508d62f3849b001608d4003449b8bce147c346849b0a8d147e2f38573060603cc387872d0e42075438c81cf0e4a184451c94c305fa0bfc32394710a3b230c9ca8558893703cc38785e7283e0c0c0ea851d0e4a147c2f4874d0c721d5c16786111472328c17f849b258632723abc5e7283e17a43a6863905aa147428f875725862ee424d8baa8e9b08d411982270016300c58b849b07962fca2f4c30f06260c0c38c851d038e485c51345e78e9a179c2f48105184118e6601849b165117a63a685e7020a03cc38785e9183e0b4c5f4819f025a012431c45e985ae08fc5a545e78bce17a46404757971e0b545ea474d8e9a307c16c8b8a8e9b0b5416b8bd08c7350a46018c1f0c6b11e45f74611860603cc38791a314722f145f082bb17d117ee2fd8611173a0b3c5d0461185aa0b6c64145fb97ca30bc5c545e985ae2f822f3c2c1057a307a2a3cc0905aa2efa092c0410249146628c8cad05863202298c49b23fd146e61582291671146616582dd18d1128606d87f886c3146c28e802d27da05745dc41a7936626b427589ae81e7069c079847708d60d8425083cd02522efa250c0f308ee069c0948a0286c303cc239846b08ee12840ea8725174e33043488c8706c2001c1088bef05fe468c15e8c6e86c31a3425040f38942507c0d380f3197a12341b040f38942507c0d380f306c304a45dc40f38942069c1b0941f184e0f3c59a8d1101e62dcc2018cf908420f0466e40f383b214640e3851b011a05f406d80f3135e13a44d644a18e321c84273947b034e146428d8377094213a42778a828943146c28c837714fe13d453d436186c213c428c851b0a3e29c427b8ae686c3146428d851f14e613a453841a7834e139c0e381cf015a06920d3c1a706c250a40d3819b022a151c27784a10a620d6c5b980050bce323c2f486991a5117a6240868f1a75179e28c8add062229222a3c4a1034e0ce42738519038e073c28d80ad06b60d840d28ad50a8e0c4452045478a361464580865b0e6e50a408a854708d6323c5b98d3b0aab1a3c0024547822a146c28c851d15e6290414cc1e9053112860d3851b09ea13a42a384a106c20d6c56c45478a3a146c1b08af68943069c1b084b309d213d40d383390a3612849378311148912860ec926d0941069e27381c7039e069a298c5190a3a146c57d844f16011286274851b0a3e0dfc21e8bae86ff13d44f94277973a280c34c8bbe82bb34ec1708c02805b00b43ab8bd0805b00b462041438962050c21d84b316be28fa0a1c4b109662d7c518400f801e49ca066c03f2719006e45d813b0951004e066801b002601bc1bf814304ee082c0118013045205721bfc01b002601bc06680e30416008c10384a106b60dfc0928c7301be217c431822f0476046c73d44a191ba02ba1bfc0cd01c6082c011801326ca0d6c092437985c23b2a17dc6b5274d) (ReplayFast.packedGroup 6 0xd045594a5f94d60cec52f4a5385220d2c19e8a8a949b0a44526833f14a5296639b8b4885d72a0c52c8a7914be0bac53d48ef84ba23bc19944a5894a2ada57dcafb1be521e643c84aa810b021412f494f929e37347fd82291ed91176011845c92434a9449092b50e5d24260eb8d3512112bee8b182431f451cd65658a2514ca1cd49b64af78b564cd233ac67506c1168e3a385a290a704544294af5a20a0ac2485c60b1eba36641178f3886d33d7c1b48ff08c17242c305823b047236ba576c2070e3a19dc28f46d99142250c36c836092e330f41128be291173e24112900886530ca415946378c6e222c4b84a7d94fa41ea567c853189a39fc556c22b1d312aa670b8fd7047643324a7c94f1b6e08946d14a8f87d6556a444c8891f392a16124823d1b411de63bc888e94ff469483788d91d69213e42788aa94fb378c522c23b1f1d28e609a933c9407015c1cf49df8c8e0c024d6d40708ca1b024c5c211043a14ee59f853a8da31cdc368934d27cd26261558318930f0f242cb92c3154a156422dc4590a190ef61dd83bd08b526160e4808b10f5260e3378bff0d39260623281ac92ff0cd40b58887066125f67b7897b85c24372469c40511a656ba4bcca93149e2a3ca098a0e863f0c7c6f249759c9638e24b9cf671d7a0b5483b49719ece3fd4113907692df3d8485182cb20b925b681e90771fde41d403d907292d313a453f4967a33625962bf89aa92c7324c92148278842111c41394348b6f3d147dd8fc100f716dc03d842128ae32c24b0c3710ab219dc308813c92bf10845e08827088d25767af90910486370a0dac4eb0369256e7af909505c23ad23d5c5b70f55256617e89550e2a1c8c8d848bba77e22ec16b8f1a92af079c4d749558cee0bf2484c6111211254e0678d0525b9254627f9474929f08ec1178f468d7f345422e8d608d771afc35d88cc929b16343b781629297048409189fa929315ac2b795511fd1245e19b86bb122d251e4818f2e840b081427c84eb14f9251639187170d3d162e2c595e28b971c742e5494391421a6a4a0c48f0e5d172e2e586768d831b049d0493f87e21f621a2c74b068906960f981a492771c7419483008ddf50f415a46e38dc61bba49cc67706c124de38e832905f924d61b982892396016c493493380b60882498d3c51f2924be18c8c90925b1cfc31c492b84fe0c02493c53b0441006e900801a924b12e448f4923891a1cba490c72f09224a9233acb190cea1562435cce910d652dc7ee491f896a27aa13bc277097212d4567491d89de2b5248dc4e909ea2b621bfc4e906fd24660f58992922f1afc2ac4915a65e0cdc360846092271af4a6a49118e7e0bea487c4cf28e91bbe3778360921b2a1420b49098c92044a482c491091e45ca481c4870912120c8bb46778cee19cc2ac445b8d7a116c27149018b8a0d8247fc67f0d160d82376cf891f221234741407f81ba037c03f46e18dc21bb41b048fd8d0a1a5c1b048fb91421a7247cce6f01ba03646f642f38b2a0bca17bc211167e184417b80e10ab11bee39f86fa82c708840b1887b03b523d638e87130d3923ce74182df1f2923c688e82e11db923be1578558911322248ab48eb847a08ec6fa48e991421462473c6410ab123967cd84211f3123860fc80f6916b53442c347fb85b23ea2265c6110ab1127e0828026836b1aa44768813101e1fec3fe849f036a132a429c8b510a5237e029949891bb15ec5a848db8242048c4c648d985aa0b647b948d58d7a220a0ebc1c503ae03da465c0a108322326044826c91871af426e48c182ea076a45dc2d505b23f3245ac2e1179522ce41687ce916300d462d48af87ee009a452c60f0c21224e393871b0d3d223e83d8f8f044a403231bcf8b20ee089480545fd8bfa18da445c22d04723d02444c2e11de5221e30882b4910717141fe48818d9a175a3cac5b30f2921f635e84e290eb484c98293ec90df0b6c16e8ec890d733a417082c92205219e43382d5057a3b4a433cee305924392431cfc702fa390a42fce3d1f2205f4741485b85b63aca424c2cf057a416a3fcc2c905aa439a0b7c16f02d6009a3f8c13902251e7e1ba8a6306c641ba0b8c01f02e2478427247518ea23a123ccc75111823a123c3d2970b7e105a3b8c72d047608f4711476f80be016c0ed47578876266a250c03109411d36255813b02551cbe397874d1e46122c77f474d88e611d4783472faa9a3cba1a8c08503b50d16337935683471aac1a286e682cf07d40b3835103451cb67b990dd0486374a394c28129f51c9633684bf0d451c861b68d270c7218444574005800a4e32066c00501991c6600288b28b1f00142c7470f800a23222a9c0050aa51bae00295e080fb001403e40e1800a0382372c0050dd5026e002809a836300140d8464b800a474a0d9c0050365192600295de8c830014320463b800a568231cc0052bcd18d60028d008c23001432545fb800a4f722f4c00527c5179e00288888bbf00149c74555800a4a522a3c005241514ee00292828a3f0014662451b800a48ea28cc0051101126e00291da87cf001443e43b3800a18ea1cac00523990d86002872e83b700140ed431f860632d4690956285ff078c1a3831f076509de51584b3144d08d6450869e83b300140c7863a83ab001410386d90dca177c9418558839f152c324931b0601)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98c19a47d998fa557a2f7ceb91d7632c474c411180b201bc02080290796105400780130be217cc2f18111083e10d41db806111521f643238ba10a8a0e943e091c90f962e2418d825f0bde30ac60f90b68fb310d4030841f24721a842958bed11c6250c3ec94b90e962d244bb8989074a143412f87c102ee1f2c04b85ee8223004c2f885e3114217cc20a955f170e2a94613868b17fe152c3218b31022212ac18c81c919fa4fd25c4cc2f04c655f45c48e7f058a3d6a5c4cc2b171130d65888441087654544e94c2f985e30ac7b28e131e9d30ae1158c2a985f42dc709904a98573a641648fec984f2a940c245ef9eca50d47a7411b823617ba60fd435209525ee4bd8ec4983b0dc433780e091c7214c4714c1385963ac2606c54902164c6a01cc03d007124e61b8893882f7454473a817b1e292eae68593de956b2eac14f8ab485e70bccace83609813075c20e84170b120d8426a83fc973b09645ce44fb807a13ea3c3c5490a821e1a457c2f90fe222ba4b2d0811caa41c483b907f20e600dc92185670c2a2592601d08120ee185483f4bfd87961622185c2772a0a0c5418584b314352fee13b829f17e72f7c80a8a4697bf12d462b4bd9804a12e45e2ccd9157f0a845e24039806a00e47164a3197b22f7c55f87f7097212cc21d8a3097bf42542448eb4859b2f7c1664bf1a18e17561659062859b15742ea882b0eb20b342c085a097df19b4add94af2996003a5f6c71d0e261a6a5f4c61517cf563c7b84bab975629b25eacbd5107104ee25684a70276119a5f2c0bf11c12f8e391871f0ca622625f0d1f700a12f7e30a8bd99d7a1224863490f882e243c20e4bd58022003c03788a70e464d725e8c473231d2ee61208a4c96273a647f9847b1fed29668388eb308f641e2526cf611ed211ec73f4a0584ee0c5450290d504823db2501c01300de280c2ac4847864220dc42349798e920f548ea867b119a071407041538e9201641e58c910d4614bc2c9840502a525062cb818490db56c45dc909b091643323dfc8391122186239ac5052aee3bea30cc00f0022229c41c4291a5ce1e8c14887f7149a0a5455a936d141d0a4697387a305221efc4bc82950c311886a7987350fee2afc14f8aaf087617dc8c58621047a42647d547359626456c39a84e712811cd6a79873514b20a7c30f916f10d9296656d8a5916091cd63d187bf0e6a10ec30c4bc5853e27625dfc50d080a1e9c4344b9b9736009236cc73f0db12eee12d802697731214240909c8a9b153473f4bb59d3211c47fb4b91972214dc24490d897432e8484f4bb397660a5415089c2976727e41498aa094eb29d44d8843d15012ec644c8436974f224414640339cb200cc75b44fb806e38e2148c291052a0a7c5d38a4e852318645d5829109f62a825d7c4d909a210525d5c29114a12e9e14a84fb15252ad614a8a4e8c3328b45368adf156a077c08e84fb0c310b367f68e99059a40025d2d25d0a752e867f9822b1ec10a2ea0d8057283203041454b9d843215625cbc40b0a5d2e4e8558ffd2186412c03d90b6802300449464b8fa2c23bdc247915c971701842cb837c97132e2416d82c31db12e2687982c91df1216676288591edd2d8e7b090850586417207dc0fb238250b22efcb630322177a5b3c2d505c21eac3488b66812f15141d287c91c961d94a11809700f241023a8c3172a15081629082048bdb207c3a841d58bda0752079c55d01e52bb627d94a890e307ac43840159702005255cc71515d924162448904916b18b445a41cf8ca2073a4b8c037157111562a084548d63228c358488597022212445c97111150ca63278328970b079491947a78d721e9a5c0d35f002514ee108853a96f730dcadd4583869a160a4f8c1e913e12a3614f8a8c96f32bdc7df4aeb85464c022f0c5e11a091e362b08aea872f0e5c3c646798cf24eb231dc5b90c750c8e105832296ef3e4c7c48f8b1c7a217c55c4b739d663d74170908296cf42ec93b9435209d16de5b385b7044a400c165903296db46a461a4b6b880a235441e4b67a14e411c85f90b300f63fe25b2c079006e32a25b1c1250206177a556c2e1155a3b123d5cf5d1caa41c48399077207a41d403b87aa90b70b6c16e8eee866b41bc42d8f5c82d705ac19a494788fe251a5b0c4851e5d240e5b0890318952d868b99175091e3c025aecb4b1dbe11c489045b79eae16dc7e24b5b9ec63d9479a8f6700f63d3a5abcfff215a14c48644b559fe6089c7b04947890a251a5a8cf5d1d660b2482c4b4b88da121c7724085869e0e0c5da808500091e1e2a887869693428c7b082e11d6d2cf645d940e9627455c8a184911de52c46588834916252ce616e82c71f012cd6187831314552cce4758d9b04923e92597c23b1c112ca617e94c310f52556a588e1885f3255410382f8964f422c7ce823d22a521a601380bf10d12c96136952304bd2c367518b0d1d7d248e23b892322e12c8e11c8dca9643378411d8f8a963f0f1c55249618c5a18bc2c6896096370f245524b19847a3baa58bc23d22592c4e1a68a6a96232a0c1a38adc961b08c463d4b0186c602fc936489da986227255bd43719b523be32484aa866b038c4778334956704340ed4971967e089c1168bd8911725c459f4747911641c234ec7470d392a2e05e825e94a7033c1ea4a4d94a6293252fca5f068e) (ReplayFast.packedGroup 6 0x75c1e88b8100f6102c06080f703e6010c69a805702520574ace852b125e224443488dd0c8e1fc20aec12925fa4cb4131831d1752423475a8483211d01ee3d288910db1005620b8af7010a01ec0ae81d72b8e18ec20a874b03f20e341ad835d069e4b5c131868f1a6a15540168cfb2996005406795bb29d601b42d3860f0dd616dc190856d815e0a54ab94321977e23320aec15d06422bdc00a82b900f6021406794eb00d601b42d3856d09970ae4a6581d709961de22b6c8b50b0e4c7491784150be615b2265c68309960c62190caf7002a0ae403d8571010a015c606802d0b1a03042ac80f700da07cc190959d04d221a4997832f8be60d8a190c08500f600b406080f703e615c457b858d00da303400a82b90ab24b7402b8a8682bb021457b80152996033cadd8bfa80f7294c00ac0150cf2057420b8679065e005404281d70b4e0c840fc874b19f6571c1c6868f0c760d3c1318b790dd62d6c50185b917e21b5c165900100f6413a36bcfed00f640ea2dcd0af0596417a190c32f0b4e0214036806b082a1734a6586792b7653ac2cd801515ee05e419088b50b0e16e49178b7903e615b437881292abd15b612b80270f4e1432190caf7010a532c197859b0cf256ec2e6856d02f302bc0bc8847064255cc2fc95708adb0cbc36b866f0cf615b236bc015010a2fd419785a70ae219e4a7594cb03ae2bdc265856d0d0e03841f3456d810a01b433c94cb2b76005418c86d704c629fc87584510ada49b236bc30b12d9132e2b888f706021a5431d84ca8cf30f2c197c3d5082e10540428d35065e20a4984871f0a561bc45c393f4865f10540428059065e00540eb806d0cf22e54a80853f0a961b944a0874b0dad25061978679172a075c20a95010dca2fd44c383191281261e2a7854b29960c04544886904d20aa40828363118a49744c34a8984c60c8ca7c944a930f034443482690b320d8c0bb8ba112ea1e3427d80971edd19e620a94cb16be2e1c350852b0d362fd43a58319106e32fc33c8bbb10d10cbe391832f0b2512ae9cd8bea802b0214255802d018203dc0f992dd0b1a015c03685a9082e105400a85f3130e2a1e0948854916322c473282dd1ccd280e7b29061059642ea4c3c02d018203dc0f98057040e56745df4855a9964bf444b825712121a5429944ab87aa021410381d700ae01b48d780610182026ca6583cb086a165c598866f0956105c20a8c0d170e2cb42f889868e3708f48cc82cb22011116682885485d72c5c7c5415da17e3dac84d90a721663fe40ae8bea810b2bdc0088085088a0f44021871b246e18641758b89125e1f964248bd48e371114021806f11be015c04280cf07a2004c57b95e517de40a422dca91123e03743ab4445810a033c008801315ee0f54222923718fa009420b841509fe178c2f895a3119a22840e084ad08c606b4347864705f24b743bc8313088f2d2c3a34445810a033c1ea801315ee16a42d38417082a2e5c2f985e311522284222868f0d0e2e1c32184a706b22fec3bc435999fa485c1ac850c888b004c04280cf07aa16a420b8af70b4e2e5c45485f3082a31f4273801114061d2c38d8cfd08b62f7c20f843327be070c1c68263069e0ac42db8c731616314c5d98447088a0a4c1508a87142a2944a908a88888f1f943f387550f8601445f58d2c888b11142238295137a12dc4c74bdf8026105c2f188a1082a17cc501874b0d3e33f41b688a90a1a1af428d94d126aa0ac4639886b1616247c3ab8487090a38d248fc91f05422f7a48fcc1f123d1d5e4ce87571329307e25b8ae4982b4d54a68445b88b610ba501c83914063414add831903a225141464b9798fa105c04280cf07aa169c0098af7283600b44a992dd04ea1c6c01288a914061a1c3208bfb2b3a048464a8ead1e0230547184a0393022e6c43548a7886610c49ef81c303a21caa3a8c74b0cde1d4238dc66f0e960c5c6938c1d0d3e191c4664111964a0c02042c01302220f44021806f010a48dcad18749038a2e242bd8a9b176e198445086470c824d7449742eb8e922e5a042c111008601bc02b83c507a2004400995e505d62fbc1d38c7d010a51444248859059b30ac2a6408580de015c0c280130022003c29588a7059a250c38d8084859b09b463e806f00ae00442d6855104ba0adc42c8c2b059a3dc2042c27304da003c00988a1010a2c949ae831885d704441e2804300262bdc00883d100de015402b805311be2fbc2bc95e5081631f40c295952afe17cc2f188a114065144330868b0a96191c461935d06320db467e83e7050e4d54131831d05d6050e25c81429407004c007801102220f141e8804300de015c2bc85e31142061463e852b1286229c501874b06324d744c4825f17262d6c556c22b155a4002088c111082d25e62e385c311fd2126a91946482a72e74030411180262bdc088815307aa15c463e95a30b4e1d240e081c3038a14bc219955f12f219ec3478b870aa2191c1f382f925ba0a1c1318a59109215320a9c111246e01641e5806f0082557cad18749038214bc5c386f1097a054c33f831917fe152c3238b95193e0c025c4d48f0e921a845f68b138c720c624bbc68f20ed1f6675e82e1218d0446088801307aa105463e85e30ae222843ec8b87094e233432385a70d1e29642a6822716264a1c693830f05aa09dc76043358f56)) (q (ReplayFast.packedGroup 6 0x4540208c7d184204a4a65806b29d6041404d83e501824b9c20a84e729160544593918b058e0b747be41518f462a3467585291026206c3b987bd02a2292c4118a2c82e3025c0b89029002a1a44a6e8318852300940908c7311a211947884171802a130425f869115ee025c15c829101a201ac03682f308d102fe1b88027017e05c404d850c88d330b46148a910f6a4e72179caf7002a025c15c8291082a532c69a8697063230741b882ef08d21f6c08982f288d3033ca758697057223f42d6853b0c1e09a498e85f304990bce04b80cf29d60c641b880150d221a5c2e68af7057212c40318869017e093c179809b0d4e11a436f850d04c62c5431042918d2e0c6460e8691019e20e401281210be20a441cbcc2d18522a443da8b6523350a4613a82ef0432314c5858c4d0bda15642bf87b5047a098c31e8e8b072e3d6204bc01507a6025c0e7ccc9002906ce75f846511c5025e00a83cf039e1cfc04b8303036622e447a892d0a3e565204bc1cf012e0a4400a83c92996075c0358c210252007c08281f327ae03dc06083e528921eaa1f2c1f30d0a0c64180924d0dca1b841a1433592f63dba148c01507920a4419a415d82ba3aca148c015097e073c34895811d7e1bdc23288530bd9073e04b94cb039e0c0c1488c21025204140f9896b01ee0304a0c81848523025c69a81d7002a2bdc26083c929d6105414886890cfa15dc6778bb717fe152c2ab864307ce139498e850c8523025c00a84bf039e0c0ca658ebf08ca25acaca941905160e7c53f41cf812e034414881cf002a1a4491c80d1184204a40828177082a522c5018b6309f60e943e48765012a22c471c41cf812e01b400a84bf00d6075c06882910d2e1a44a658319106e1a1469a95811d7e1f6c23288fd060249342d681f304d221a448a8362812f17cc04b41b38de2105204bcc7d012e06cc6778bff0c8e216463e8bb88367005463e8097060612fc00888b92b2a3afc23292790a964a1c98d896b03a2472c1318a7e812f005463e83c9097e004404b907120ee395483a907309f615141d2807908421f043e583e50986118c52c409795ee004400a84bf098231f43488697063210541b886850792004c2f884af0366124c21988df0862072c0e8806f0e3e22648c98029039e194c5d084e5055614344538177012e2d6a249c6911d7e11a493c94d111f906ce21a83191d7e11a423284630a06134c0ff81b306020744143826304aa256c61a87f6836706cc9858546863b03440494291a0e23d7472a907509f601e4255415d85b6098c837408588c63afa00ac08519ce02140eb801505220f141e894cb02ba0c7496b8b45283209b4ae388e1017a22544bc874b03f20e341a7872b0dd6034420c948b205230a45488c430c36257c629431d852200541e885b70522057404294cb002a0f14add83d104da09cc20c85991e0a579457b839f25ce1e8c2738ceb0a52204c3fa83a32636152418e8cab09260d8c286844d1629166657b8bfa863b49b41aa8a8a852305740428015078a010c1e88af705224b5c5a2941917ba1d2c0fc838d299656ec1ad85e302520c742b695e4863b1d2c2bc94cb1a6a2f944a188dd115a2ffa148c5f315ee021400a83c507a20574a6595bb05222fecaf2410b8182042c5fa8ba711420c72148caf7010a00541e283d102ba1734a6595bb1a6a018c2058bfb0b72166498d854b17fe2fb4350830305de19e4a058333052119e606882630e363eec7e08c0f1f8a209c7ab4599802a0f141e8804315ee15e404285b902ba532cadd8bfb05724c74094824d04d256742cc45b9a50e0c642a58bff0d41166602b889704d2095ca658b9d12120ab4299868b10d50936060805704c60d8c8e5828b10d21c7c2cc415d802a0f44042824d25ae2d14a0c81d703f2571c47080bd0e960e340ae826d069e2254a7d89790dd61064a458ace849b057400a83d1049a16de39f82730aaa106437a86a10a562c4a2d6c0572b3a0dea2aac6dd17d9138e1038057074e14ec1bd931b0c0e15621bdc639124d09360ae8085002a0f4412690cf0aaa09b4139839f29e2010c1e283d129960344337830109c6548c909811f056e0d8c00f817704be0e9c33085ad2afe25d404a87610eca1d544188b570bde43fc4be424d82ba1064042801504da09cc1cf94f129960f14add83d100c60844a0c931b074e15242a5948b0cc21a844a1830305de1cc44358273067209dc1bd87b70f2609345e5885318250e7e98e832184aa0d8a0aec085002a0f141e8815d25ae2d14a0c90cf0e9607e41c6826319fa102c5ad8b93025208ac74c84831ff505762f9815d002a15e404283c529d6010c1e88af70642433c205839f0a565344330439fa99656ec1cf85e3299634d40eb8213115222842db940b0b72190c47f81848b731a8418c830108a22e42109c0af106e211c420821306323fba2dbc5e311522284271855586320612271c30105560ab4580432182ba00542bc808529960f14add94eb07a234d457b80630422303455c931b2832102c2a58bff17da1a8434d84e306060bbc39884610a1e0c84a058333025228c2190c3390641143e7b5850f20c90c8613b837b0f6e1e4c1268321090211ac8654321a1b20b2c833415d802a15e41e8808529962e04060810b114205745fa8ba7063b14ac4ef892e82bb00542bc80850216) (ReplayFast.packedGroup 6 0x133c5d7845f083a14ec4544201863200cc57b8c7d034b033c0978bd518a62c2c62680290afe1ed41d2861f135504be17784651251042e4418ccd0c71013667392ff0e92158c97983fc8067005401984c10e9214bc1ff803309820c645c487490a5e0054673801108ce477cad181c30382003c009866f06e20f5402c859908520edc47f86410b8a1b6c26a813f0d862124180932b00c100ce18c866f06e200540198043009a213463e94cb00d6042c2bd868b0252308404d9309003e04140608301263615242a5853b07fa1ad4330410b802a31f469a88b7079e0f145f6852b0b1210041ff80f389c206f2026c033079e0c641e28d05060600540268d35299601ac41b80f30af61a2c20083ff034a11943238661025e042c0ded47504d9069669a8015299620dc3378371060210040d287a509c61b7413941a58af6010c33088dd0a96044c98d809d004d042e44c858881e70c6401983cf002a0ffc07982ef17225792079cb9110d501361e28d05008619bc174801515ee0044037804d00ae4d740798401109103ceaf2869b08021cc419a8be717d22ab42ae8cd11ec63cd41cb87ad070215fc41088250f661d543c8882d0f36201410080f326cd01ee00f836a8067005418c837100f6158c0d294cb1a6a06f40198129184207cc00f8c4906d500ce34892390066042a2b1c5c10b8a23f20dec07b0d2206940688015037a04a46108177020a48e472980950eca1f248cd896e8a8f133c75f41a580f61a4418c801518fa00cc91c9581080a042e4718b4905de151a01dc4cf08c500ce019803b006e38a203dc07b00da532c1ea8059063219bc00a810b18420414083812906024c2458d415d9a6a0dc40949309013602f4075883c82170c64a6588371a6a03441ea866f2abe1a2c0858c89083a05744ba8ba1060200dc1d287c90eca492c323868b07aa0dc401382a9197e16641f68429076e0fbc47f884f24b615620aec41d299620dc69a837124520184060809b02ba007c1f884671549057641b80270226133c8bd83b5121a220c666892c821720dc33783710b7a10142bb8b7b034a0574180810b0c8e04fcac8858f0db22a2455b893b04d105762cb92c3027e10a4320407b87aa016400a8af7002201bc014804100f6322420e815d2bca2e841d287c30eb2158c23385b717d216842c08bb48b6f212442c459987aa315459884d50b1d158e6448ba10a8f0e943e18759072f0cd45f48aad0b42160479a415d883a0f5418c83710b2e48a4030815d07da10ac21483ef11c61a2c47f884f0c82143473986c282bb2a94487826c80f70f5418c8371080a0574af28ba100f60e5c1f684290fd6118c6b344158c8204fa1cbc4050b7a004c1ea866f06e256042bb868b0bc20f9ca80854b0db22ffa03dc5bd00260dc49dc81bd0aee01ec2f08b310a962ffa0dec4052b01057600985972452057421488e3027e1a2c320415d8b2e004c5528c1711c5025e0e782ea802b025c00a83d302ba10548144097837a025cae38015079e0f4c0ae8397082b025c0de92d706b333eca0c41bd802a0f3c0de8547012e0c0c1c78417082a31f445d86f1170e2ffc3a5864306b1151e0de801507a6057417581bd0022005404b83d30a3f55fc95584938d220c5c63992870a962e7a0decaf7002a025c1e9815d019e124c181838f037a091c18987570e9603741508cfd18fa32ac7194493802a025c1e9815d019e124c0de8af7071e0f4c2588c7d09560a8430f875702423baa255c38f18ea2df453a84ab0eae27d429a89f889570374736823d1c79124e00a809707a6124c0ae43978d220e5a249c011079e31f425f8691062e0e5c943854b173e49e46268b0b047a4a6a1a2c61f047a32ac70a41719ece0b5463e8ebc82bb025c0ae83032b8e05c218ec8d91cfe0b5c7644171812e05741818015079e0e3c0088417082a1d2c63e8389242e565437b81f50a1a05c45ff8cef0d720d620b8c74b06da0d140b841bd886606f4218415d802a0f3c0ae90c31cb6425c85890770ac200dc1d280790f921d9418e80150d2231f42574469a5560bbc75e824d8592418a0aec015079e105c0ae8097002a0f3c1e4824d070e098c3d5424d82ba025c0fc92d7002a0f241e7874b19f61a441c6941904c60934a458414849b2d6c5a48beb0f821d543e58b670bdd057600a83cf082e00541e483cf049a41fc7ae8e5520ea41cc3d590710ac6466c21087c10eaa01447f792ab02b909360088015079e10543488c21012e0c5c260874b07922d2427d85f304990bce16f8f72849b48e45a483a50f821d541b681710bde214c9008b6d056105c628f871f017f221c4714097802a0f4c00a83cf017e025c0b881cf848e08e47e44171817e2bdc04b80cf01ee034412382391f7a391c7e18fb3084218ca07bc313004902fe0e78015079e025c067801509622bdc031817105d602fc08a824d18fa04a4a7581f301ee105406084e70a160544973424d8252142420a40bf82e22bdc04b82f3082a17cc04b8c1b09ce033ca758015098212fc57b82b90962018c05f92e7151a05440908a3f1496311c51640bf80da01aca658d350982030407b81f30a1a093405f92870516152c12a8c0b2a6902fe26084bf12d6119405f84e50f4e1c4c4c142f3804a048458c8e8282e32bdc04b82b9019e0054258806306321a44260837102e2))) (q (q (ReplayFast.packedGroup 6 0x31f4ad195b7038610dc4a28467176a089c2a6413b80462bdc1748085027e07141e593df005a1de420f83f70b4e16a4009801507de1074450855918fa04bc323813b027a0c2a0e2c13f15ee0ba40428011004600541ea805908520ed4037804107fa498c35095a30e9256dc0e2863908ce221c5a88a1f22120af42a643fd883a00ec52c83fd08b33dac16a8ec087fb0c3c13b413f85d2008c00a8405027e56dc00a85bd002615c420f8af7010a0f2c9ef802d07ee228446685a707fa305c3238aab027a0c2c3bc43fd883e2bdc04283cb27be00b41fb8011001e004c4498945086e072c0e185e706390fde8388f5d20e63fbc5f08bea827f005401182e907da2bdc042801107aa01641db83b500de010423180130d4204fc323885917722d42174c00f002a2bdc17483f710720ff420e826d0b9251d412a836b0a02541a1fec015080a2f6c57b8015004a004c011831307fa169c60b8c7d17b22a9a1fecaf7002a10142b885bd0b4e31f459d86ed17b252e436743f785d2003c0098023002a2bdc4458c7d0b52169c46a812f0cf61a1c24d811107ce224432383f596a20f96189830f132628b421f8a24872f41ec838834588fe41f2174c011004600541ea8059019e01bc02080bf03f3309c20e8467025f0c745b940bf8026309c0c28597182e1a82048c26d0b922252042c0cf27be20e2019c52b017d008e019836d002a1d2c18b80850122008c34c8691079e12fc2b188e1017a0db4a658d3503f231241fe92d7071a0cbc1ad812904da10144d693c7025d008e57b801500660db43a594ab010a07e447080bd0122033c96b838d065e532c69a8c492b760ba434786830b52169c1e8811116f20ff428d86bd004615b4610834485d30e5c1ea4091810a00cc47080bd06da532c69a81f9189200543a592d7062e0e3419782e90ac60ff425f83cf0d2203441369239080a26b49e388e3184204a408381771ca625bc01b919b0f921d940488077208a412423a904e85d302f4035801515ee0ba41cbc40104d90cbe1a7943685d3532c69a8c4905d21a3c34185a702222de41fe851b09aa21b2174c3d50b261a6c08883fd059a2d6420e8599099e2d7a166d4d10c8104462e08900810b00cc18b836d002a003c00881110d321a441e784bf0ac631f40428bab28320fb42318895080a2c32042c11118fa0054019836d0ac60f3c348869929560214008800f062e1d2c57b83fd055a3134585812f047a133c94d42ad86da221c1588c15056904be6268b0b055a08f43a74111806652ac04280cf0022003c18b801502222eac09783ef07da2254200840507aa1a3c1978aab2a3a21ac585847f090e2d82088c033295602140678011001e004c00a8af718fa04441e8804300de2fbc02b845b20610446a558013062e0db41ea868f0d0616a42d388d50a361704666921b119a4d54158886b0ca62c2c2678459123e1d5c06e847f090a39e2042c0110066005408882cd0d220f3c1e484bf025e0fb404242cd98fa0e5c019831702222eac0078015059a0f1417442cd98fa00cc18b81110022004c3a5836d002a0f5421483b7110e0fbc1f688e311fe190442786c3027e21945d141118022003c019836d002a0b3434883cf0ac6308408883fc859b31f416683978d1e0302166c01500661d2c18b8c7d0022004c1cb83c5008610041d3806f17de015c0de83f312865144a7f82cd0b6d0e5e1ea80590b2646bc34d95e5174253fc42c8c2b090e39fa1a2c98110d50cde7ee84911d210cbe23181ac85d3010c0378053086e17042008894855b3134585823d0c9a3a5c7f1817d12e109c60c8870e82a3030c470412f80220db4020812500de07d402985df086e1c5c96441118a8e5602079c02d022100ce01983190cde005457b83cb0b5203cc15c8201299601ac0368271013701b403594cb1a6a169c34786950cde0dc409780bd07ee022404d88cd02a200b417792fd0e3e330c19b832f04d1080634c8319079634141e8868f0d2a003c008883927be042c61081ad1302133c435852f17b103ce01985a907960c6433780f3299601ac0368837040209c62c493df1a1222640168027055a0c02100caf7002a0c64a65883700da01ac2d3868f0d2a19bc1b8812f003e02f41fb8089013623340a8812505de238a0a8c371245e2294180412f8b4e16a43378027021623541f988cd08be32ba079c0330d3200443478c2101830f44aaf403395ee00cc15c80cf06320dc400a80f30d221a2c1ea8d05008615ec200812f1a6a532c03594c517f60ffcaf282ef1196054409481f30136493406086410b6a19820a8c043004e054408983ed22f505460218371004e042c089864509b2138a097caf700221f92079c033019e0c6400a8af7025e010c1e78bed0a562e2468286190b12100469a8bfb2bca0ffc177886b116e03ca097caf700660ae4067831906e20c0c00a806307aa12c434b84c1097e158c1008d35299601ac036812f022a04a461081f30136007c0828c490182042c1b583e525ce1e8c0a88271151a13d419c8afd15be0a64525412f8066033c1ea84bf0402532c18c866f05d216249ef9193025e0c02174c033019e0f5425f820100da01ac57b82b906320dc400a82e9003e02f41fa80890136118c1368405068a31ea174d4cb1a6a005418c869715ee0ae4013810b025e1a5c33783010226) (ReplayFast.packedGroup 6 0x1ee1b6812503ea09c49354051a7be107c8388e5520fe41cc01b8561074a1f043aa80511fde50648c984370386486201dc023007201ecae38023002a0044610874b0e4a0e24042841d00760752042c1d5063a1bcc677407b8072008c00a90711caa41fc01b8561074a1f243b2807b01a24b5c1c3832f02b901ee011907120fe158472a8037074a1f14416801515ee003c0088c211d6601ec840861523de40f42e4836b195500e60118085013a033c01c93df0b12464c60d40eb8be609b41398357286d00e604e8085004600e4075841d030a04ec036841d2996075c00a81bd03f2317c7e541f980ae2bdc50f826d04e619bc4b5959d06461b8c1b141bd918a06f2075caf7002a10146c080ea80732bdc04e82b9010a532c69a8023002a01ac0368039083a09b413985c9011251d4487948b004e1404384839f164900e620281f9007104eea458272807303441098039160e08f48928e6d22723bac09d83a484273e4c71e8f8910be25c204ec085013a001c01183c9038b4f7c2c4919303090276003809d098207120fccc210252007c08388d3068620f45ac88f4838b2bdc075c313061e2894516843b1455027604280d1000e008c00a90710a8a13ec1d287c90eca057404e83c912c90276044820920e2034404e840520fa01ac075847320f105760e28e54813b3acc838907f1caa101483e817d0f190216003801100460f2404e8af7010a4f7c61084bf002a05744b283ed08c607565dc8a4d05aa3b120aec011184210140ae4159a836056498d415d9116061498d958102b3152c0ea8bfe813b001c1e4801100462bdc04e8025184204841898eeb1c563b8476f861f0ac2259a014cc1b00ae4aac037802916ee08f458391251cda44e477583a501ba04ee0be8b08813b001c1e480110046005457b8c2107ca259403dc40520e23acc246907c800f027403d80cf000e008c00a813b02a24f7c009800f002200b41f78c75012217c409284050e962334450869f0c8a04fe3bc8d671c9e08e43a3413b800e008cae3809d00f6001c1b68023002a2bdc009800f00221d2c2d385a9242e23540df81f5024a04ec0ac87790ea204fc156822d04723cdc15f8e7a82b3015c0168cc306f504fe009874b242e06fc09d841d11aa0db409f849b08ce17043078cc3088d04fe34f8669252e09b209dc5bd16d6228460b869e813b294c03dc007246e008c00a807b083e05440098011013a0f2c9ef802d07ee1d2c2d385a9242e070c0fa8437024a170444c89450c8a0fb40ae8779017f359c5aa409d80f6001c00a83d508562384007809d168a2eac048409d800e005403d83d50856238400983b708520db4011874b082a1a8203dc0070046571c003923706da008c00a8013001e004403d83cb013a107463e812f08ce1d2c2d3867b085e044446686471a4e2d44943830706261de450d84b31439027600985bd080a15c4ad7874b119a228490b869f0d7219140df883c80f70044011801507aa061405f92ab03f1001e09d81d7299634d403d8c4903e64bfc00a813f013a033c9ef83ed083a09b41398007286d027609f813b00f6030ca65870703ae34d462481f325fe03440118015013a0fbc1f6841d02b20f2c2d393df02ba00b4109877882b3107c1ea8159076e057441b884482bb22ac2864159a0e23954840907f006e18544b1413f827601b403581d7299634d403d8c4903e6008c00a8af7027e033c15c858907aa161c39187170c120fc434f8c17004e191ca81413f802a16f409d807b0186532c383806d00d6075c69a8c4903e64bfc0118af7013a04fc20283ed072e056409482e882b3030c3838a0527e104fe2bb86f30cba038c46688990db10276350894517f901ee03d813b002a027409f8459027e107406783d5299601b40358af705720054466826d04e60224a3a890f2916009c1b585010e120abca83413f819e0f542d385a9298a01b40358af70572075c01180150b7a101445088cd027e1a1c60b83450472393a09fcaf72996033cadd82b9002a10145fd89450722132c01692dd02ba215204ec015027e116457b813b00f6033c1ea813f298a532cadd806d00d60ae401188cd17f6223c016809d25b904fe03d80cf07aa2bdc15c813b299634d401180150b7a5314add85a7119a101409f8c170c8e190c5fd883d12d6223c044828a827f532c06795bb298a0f54036806b15ee0ae41c88bfb1f1e44dc44782e125ba0574773407b8276532c69a81d701a2008c00a806b00da531409f8159083a089c1e585a90b4e56ec03d86870cf604441fe8779040e00b496e8559013b0274299407b802a04fc03d84598b9209b203dc13b00da04fcaaf812b00f604a21fec8470ab20c2c13680890a65089e1ea86a10b262b046138467099e007c64d4159a0e2420411384fb02b1089e8388e55006e41ec04a8093287205dc038903d041251d4487841d004e140465d82770252044ca91879e827f04eca62806d00d6532c69a81d70046005457b85cd0b7a04fc20282270b360f2c2b885a72b7621b4343867b05d20d1410381790ef10d1653083e685d311642d385710b3616f42e68179119a305c32388af0615089e1ea86a10b262b0411392c30309089e6778b5e827f41ec09f9070838b50e481e413f880a0d1209dc023002a2bdc00882e9083e02140e283cb27be00b41fb87790276)) (q (ReplayFast.packedGroup 6 0x56ec57b861902b210342078bdb0212433a0acc007007e01bc02c83d4801f0c64003803f00de01641ea80552b76014c008800f02a20dc43378301015a100c207840d10ea2f6c0ff81db02b209ac196946502ea2fb426e4159864e461c3d28362817b02f45f94151800e00fc02b8c18823727a403041098616300c5f940f78e46172a079c9f9160a10f457840eb9d7a422c16d8f6681a30bcc73f40cf82122aca05ecbe92afd027601f818f032a001204dc9210e5e123c49140918e922d02042c3190e9219bc34d407b989a08f4118934880eb1fdc5d4834d175901ce0288c430c2e52ca036c26d064209ca026c35d04e5010e1708f6a80730b6c014403586da0e0c1a788c080530b2482d4023aa4a046a00ac313061e0c1c50c4007802a00a44648039005200540268023079e2bdc0038023006a00e4a65801507fe19641e283d1205211145fd8c04807300d4011804307a2001c0378057205100d601480151192001c0118029006a005401c804da5ae024201cc007004600a401a801507a2430c7b38c4f2afe090483b83a7063209b413982ef0b92567401c832b11fe0a5a01cc207043223a41cf403587a2010c03780572afd00a601184010029008e011802911c202f496b803900d9008e57b8015005200d401c800f009a01cc0678c7d0046001c31b92dd00f601d477182391d1901ee1f9874b0215013601a8007009a025a03ac36b00a3236c1508caa807300d4014800700a20c0c01c92d7039e00b431b403980a20c0c00a80350052001c57b8013001e0044202803900f60f4c63a82391f8a3a340a38863131a0a845044039806a00e4028c051002a101403a802925ae00b41e980d1006a001c00a808501363f1c23f8fc4813700f45f587c9044a1d947269027012a50e40c08feb065e404a03ac029006a001c96b83592051014600a85bd006a00a40038013002201cc7c582eb18ea049402888cc80e7013403a802900e600d400380859f56089480d4075805201cc1e98011006a001c61080751d1a121c7e24075844a3a84170868f205501ce18b92dc809b001c0148035019e0f540088c210022124c81440358052001c01a92d7009a41dc7b38637048200b4861404d809a00d401488e1017a4b5c036c0910029013601a802925ae001c02683d3062e5064abf404d800e005420290c1212e11fc85f4035800e00d40b89076806b001c01a802907a6004428f4035800e00d463e868f095d00d67b383d52afe11a48d74029809a0f4c01a8af7000e00a407b94cb019e56ec6738bfb04723f12026c035005200e600381ce806b00e41e98035007200a40678007002a2bdc0268e69223e44bc89595970f8218dc20e91c9005a254c13a93df1a3a414c4a88bfa809b0134a65801506320dc401c86830d2a0444014803515ee0ae404d80cf27be0fc4079404d80722bdc0148201002900d601c83d3007215c400a85bd15ee00a415c8007009a39a488f8f8b006a2fac3e486370eca015c96e858d0ab2014402092ab0a6603449254051967a191c433404d8072005457b802905720804673868f0632033c003809b080a4f7c1f6930902522fdc0758377156900e601480cf000e00541f08af705d60c641b880390d2e1a4401d80d100a23eac7e48bf91c861c447dc87b5006e15fc1d287c10f921f0c3aa87650eb2024c04a94390b420024038807500e605dc7aa957f0c3a184c40282ed009a53cc2d6878926221a9c24e934a80a3001cabf823d23160bbc16590fc807712fc63e82908073294c014c03b07a6001c042803b1ece00e418180292996313c00a8ce7217e01442b9867b0d0e0f2c256811100d601b42d383fc810b00ec0038f67007200a4a65801515ee17342de83cb07a6166c1818ce7217e56ec0bc88cd00a2191c4b5830a80a30b5c863403b8072001c7b38241218500e6003907700721a643478c008073001c7b38029299641dc18c8d35189e00e462481f32afe0bbc83182c902523af201cc00720ee0c640148015007601447b3866f01a2396c84b803717d61f24abf876505de024ca1c906300e2410c01c85c92b3a243c3458aa5181100ee0038f67002a00ec028c691218e3d9cabf82ef0ba900ee2de90c3299620dc1158ff505de418c01c857707aa2dec96140398596431a014c029000e05c2014c00720ee0c643378007212e313c00a802921861a641e586950d1e16a42d38f67217e429408890c717d61f043aa846905963fd48318531297242f2014c0071ece08ac2348ff480474f7c0484007805200e400383c507a2008c0e24039805234d40eb800707a2008c00a8401030a015c1e7818519221a84931826d06f651d439f83ff11ba1382014c00700460f44021806f00ae0612003c00707a600e401d802911c202f496b80150122238405e802301321c4c1c3815125ae532c69a80150b7a101441e834f0be2484c17c8084805300a401d8039001e004c0678023071e005457b805127be0fbc04885f10e9623ec0ac8c1a80a30c4c12382390eae03747234029807201440a880230076033c9ef800f002a0244202802880a3008c01c95c700a10216a0c8c1a80a32bdc01180390076001c25880150052101489f84aa8077008c01c803b000e05441e4805127be003c00a83ed012200440078013080a01ec3a587250712118c18e8a4d16b20b5415e86471d61) (q (ReplayFast.packedGroup 6 0x560408a8020867f0cfc1cf88ea821f10d46d283d907be12fc96140218d22043c0104039858a00e47ad44a58d220f7a065c4330862032cab5449da4fe4fbc2a5887c88d30f7c2f8846909270f640308da488d30f6425f84639716118a233c0691425118e442854b06f9118618c8b8b0601117e1f6925c87ab0ddc07783d5135e2bac540445b9c1a3d9c86182431b8d116631191ca888f3db486a82431b9911164f0812b10f60414180443986320c044c484299752298c2524415887611044e943fda2a637b41218f9c80b7018410d957b00b610e21fbc43f158d0fd63ab8a35087e291a102c44104090fce2b583f287930fd41b040c7818e22fa01fc43b135100ee01f803b074f554c236848507ed00fe1d38df1007e3f3c23c8fdc807f0b7470d8229206500ee01f803b05ba0f221fbd02f04523f520c9c1990326076a1fac53b0c1d0fce03b84a087e310fc565421f974a087a19fc33f07e10e7e16182dd1bba090c885433f873e0fca197c32f067d0fceaee8fb687e33f8caec8fb087334784672432f87320fc4245832e87e30e645e891748737228446685a712250cfe6a5839b22ee11b48c8410f8962038c18188fd0d7a043c52184c509d213d41bf84411605043e48d810e804312c4071830311fa1a9c35e83f100420cfc087402194922c144fb806900410cfe277833f1482196c36843f187aa043a1f2c16909bd0cfe19f84ef15790f5648e8adc87972a0c2778a7a87933edc702822920450e9e6ff901f04523eba1afc12901350b8e0f79358821f0d7c1714087821e021a1cfc48b08e63f521cbcda9058e365a1c3d51d19da484a1afcb391fc60b0c883435186a20d661ac82c71a790d6688182c31fb90d468b090ef05963e821a2ca75135e10fc53943438e3a1c8c3938674865f11d48b5432d930200ca16fc441096612e44cb40bd911202f47e682df1d190cae35e84e48647277427c89a6864335746698558863b0364ae4430b91f2037406f8d70860f395c84580db1b850be627b8a428107020c1a84147883a051c20b42f3a3ca39aa176d45d22821b2c89d42eb83de23b2174cd8d0922386a166c0a313b10ae6a8a952f134d0abe3668e1e852307444c2428b83c2266a138c1ef03ca2632123c777002908c62c5855900ba23ba115cde705c2360a113c64908c108668718f890596449a109c239048a367a100c0ab0095051e1f6850c81ab49940a380d4832b08240bc41259fba3f5c23a8fce8213469408481252129035683d80d51d81056653e815914fa09140ca41f99ece371c11f907683b30d7c485860b1b25075e6b7953320ed05262c68bc2828f05240a38d7e83ab04f493a41cf80c20f720e2c8cd037b170c2e3849a830b01bc0c2411b82360f720d9c06107ad069664f92c283430b7488941959b9608fc7b5418fa632006459b4185a35e4a04add41798d0e19ec28c8641119d05d627989ee82e3190c36d88ce82bb477c8d784a7095216549404159964636820a8c2c11eb504fe4788f86824b0b5c7af4109a34a41ba079c899086103be1bb84f512d103b644f8f5105920b8482840cd928e240a060d3df161d02fe56f84eb15ad02f616e9526814727dc19f89cc800f001c515409d88de1224747407b81e601ce03989f7087e2bba039c43b0882279a037c4bf1a0901ae7e78e9108fa3f7202bc4bf2b75015634d86491199014e21d8e50807f00fc7db403b8076452201fcfaf08de3eb201dc48508de4512019c81f0f310046243846d1de9003e0af84c8800f264c21e8a24800b001c0548c7d001e0014003808d07a20682002c007000a02a40094005800e001400880ef01da0e5401d4011800a001c01f809d00dd001600380a9000a001c0078af707960f4c1e8803f00de015c02980330d0e1a3c008838916fa098496888cf0c8a0b342198407027d00460088007007e01bc02b8055001e1a3c47b94ff00a615cc57b88390f7e0094143807b0cba0c4c13090e1015a01d2019c007007e01bc029805700aa004400780050ae62bdc1e583d307a2169c343868f0cf656ec47b94ff28a225cc019855100d610cc2038779017e2d42035c3e707ea0a1c130838880672ec43308b7d07e90016003803f000a03bc037807300d6001c01f800501de01bc008800f07960f4c0e095bb07a206b44c092790cd24d74019874b0d3e0e0c0514033801e001c57b83d3007e186418c8944800b001c0548007006600fc00281d9001e0f2c1e98007007e01bc02a95bb000a00441e881ad1302118c26d84d30826099c051c81f18b901ee003803f04aa4b42039c195241d01ae00783d3018101663ab8441180d00ee03580a28067072c07680cc801f001c0548151000e00fc008806f00b2014c00783cf097e2bdc019874b19fa049401d81850e961d44348807b055a11942198407013500ee3a58cfd002204940d98691030900ce003803f00222f5c0198151030900ce00784bf079e0544003803f00de1a1402a8319060211943488af71d7e069401d400f800e00fc037800f0e9633f49078007007e01bc007874b19fa2bdc91b81510ea2016402a95bb00220564207803329fe02f403995e4817b579405e88588067001c01f806f0e9633f491b875106da016402a95bb002214ac443803310d601ce0398bf2813b0274907400f82a2001c01f806f00aa003c47b8c9100b2) (ReplayFast.packedGroup 6 0x33c1584205aa3654a44e8833d1365055e23a848122b1027604e8fd508e23a5a081cd7f01bb0b846ca4055844601542e68103040a098c2f980210802102c10f80dd0196043c1e7815681bb01ec087865b079e1a6439640558b9a040c10282630be6008420083390816087c02592df00f601541aa80dd2426196c16684f5178903762f980210b9a040c102826308020ce4205821f00aa05dc02592df00f609d413383e50cb60374146839f09de0c1a06ed0571cf2460406e877501290c1e14e8ad4859b34cc7974055840a098c2e6833900964b7c03d80210816040c3f18054843f12bc19c804b17ee0b341aa8c732426087c24784751e210b3619c8363260a4b7c5fb80ef07aa0ddc54085f714e50816102822386a256da102c02102060d44ad385f30802088c166810f079e1a644ad844708520ae458893050409088e010840f04d2040c1a895a70be61004111832d079e1a641e0830707fa0c2c46d93051df6229c0a9432d8be60084207826902060d44ad3822310720cb41c3803286a3102c010433385024c62196c735171d043e5c8853721a6123c866405580aa043a02dd1af0e02016a166cebd218e123c86040cb886a018406542159d320b8479a417f82fe0852118cbad19bd087e78d918308ee46220b4cf25232a11f48c64103804215e42f98401081e01242058013000a087c1e683c302525594341810303220c6445b812b0e9a137c2228019020a4c6421a8169046201ec729835f0cb6036c14690d882d32fec64b828d1551040e002811500260c0c87691a1086656ec0b483e5025604140818333059a2fec1a842cd84620b34183828d211d0b361af82cd192e01a40a183f4859b0b343ab421f800a008402485790bc617cc200840f0816004c09488a124d20cb40c88355063222dc09584df088a0064082811b0d2e087c21a837d0462111c729828d01b60d7a1bece0d00f601fc32d828d0ee23f8a196c0210af2102c20784010be604a49348005022a004c181837d078212fc1968169a7de05a424e432da1da10cc1f2832d12ba08c403d84470d961cb2196c26910720c2c01282551c1a0dfc166806901ba35da166c07b051a0cb4166437f849208f46b48da301ba0e7c234437d804215e420085e30092004c4508005063222dc08d844486bf374c6e684751b910cb6a438ae48097012ca2a85bb2a190c2e1858afb051b0dfc2344231a18e430423a90bc80533ad40148f5e844710a412a82228043001401041538cb601ea070c1050ca503060638436804f009c063893e8117559409440758462276a021c0431d8101760e191d480975464a88403b878e0302010c0210d32012cab2803a8097535c010868f002617cc01d80210b4e01d40259237115220e409488e313120d8a025c26304ce00842d3803b0ae20dcc31d88a907ae568c5ed812906fa06fc0e184050096022c02e4075804200ec2f980e124a6169c341801300ea22a4ad181c106bd01d6010803b0be6038492985a70d06004c2b884550ab2568c0e081c3050e09540a9807505190386929801307ae568c91481bf06661322054cf73200208a46e9403b807602a401d80ad0076099c07180210ae20e6c1b686990d1e1a5434185a701c222a405080ab00ba0cb21cdc03b04ce038c13285f3004215c434c868f0d2a1a0c2d38319183a156405080ab00ba12ac1eb887b17160d7e41c81538872054a02ec05d0d7d00eea6b803a860f0c2c183403b80421a6401d4295845e08946cf403b87ae00842f9803b06da18ec34786950d060c5c67e81290096004c4668571235e0a5435f845d06be098c1a78463056251a41cd86490a1a0cba1afc36d04d20e3412b81c106bd0a568d78a8f0252012c00985cd17e60cb419c826308c6557c14982951766263c2dd89be865b04a41964371a86e229a118c41513b100ee01086990075043e4d382a114d9015614e829f136100eea6b8021007601542b883190d2a3074118868f021e21b202ac03b00420c6434782ef00aa238ca45886c821f522caaf405580421a5418c8c1d05de00ec1b880251072004c347812100aa21ac9b28b0b090a08ec74b40558d061a543478129033e06440cb832f26fe015201dc10f0042132c34783190d2a307401d43338d760cca01dc57106321784436955f0252140c9f7803a8997043c01083190d2a30742b882318bc206665fd8a8e821f008434a8319183a15c417785db0d061a3c134823110da557c09483d70332043c030423180260dc441c828106a208c45cd44c988520a321afd469046105fe0bf81811c5d0a4e14982a12b0e0d7a262ce1b08f23842255c3d70d7e0df2254d08b218e0b747b34463850e118c06286be894f36941778492894b1dc47f38c6b1b510a16a1f86eb050a2bd2010c02107b20c5c8d78da489273a2447143959e2a0e5446d446993ee13bc4f7439f86fe13d427482a116050e568608e7501b2382a1afc2a105262a7a19fcd7f059236fa042c249047a3672010c4a500421304042422384460ae20d4c50903510a360948c5c82a7421484a84852119043e1088b3f04aa095c140827f06c2064c0ed839509ad0086a6b8493004211a41408da48043124c1ef83d90be611a413282630b9a0dcc12a810f0be2101434888fd00424ee4146947521da13641af402186321a5c34882090b2e48a40a98649067e))))) (q (q (q (ReplayFast.packedGroup 6 0xe195800286873d6c3ef8fec8427084c90e433382be4ba2099c133061221c2197c29f062a0e02196c0051b95017618b8a32800712ec1da800300ba10da195c3b50e2e1c8c25d94328533001407a429586264faa0e6c1cd000a044a0e6c005151e1a3c8698f6b039a0b74287908d1ae60bbc08294e9001a47ac3b741cba0d236fc1218f5a81df072c07742919c7235ac1218e60851b0d6c139428ba4464f52142c53f0a861bba131c5650aba4372109c2951b6508065ae8aa683fb103408741f999661a820eec57b0d1625e447341b388de37f20d5c5a729fa146a0d4c6b70df505ee03c95ea82f325248be4137872e0b0c16e8ddc8237383c6cf82cb1bb1044eaaa8a8512a901ce3d6807281bb1eb406e81e713b103be0e88113018d03860ef828a805b00b40d940dd8f5a01cc51540cb93ae276427589dc810b02147014011a12e004485f401b9a0a006a060c2c31d6101fe6bf80dd1ba501d603a936108820fda039c1ef1231015600283de807731145004011890e3af2003c5f3000a001c03f85710076004413180130b4e01cc1c795a32aca06fc2f188a911420154483407380260044131803b00fe001c2d381d90ae216ac04d85e311520564445859b0672173403980c10bea25143238645182210bc5f98277053e0c3c09b40c182b2076444585a70b56004c0a480c107ae06141d48bf304ee05e40709479053e04ba060cc1117160bd4a5c8b5e80e7004c0088263007601fc00385a70ae222842d5835b069e1d2c9f9869f03ba0704677864702f20d44693957b17e64b7c0398143007e1ccc352817a813707e4025c2131641001e03f803b0022098c00984b1079a0f4c06085a70d1a1a0434984bf0982099c13183390b9a076404d804b03f20ad400a80cb25be0c3c189800681974c6409e800d28f204ba025c02500960c4c09092df03ae2c8403d80750b761cdc14c89ea8137178c131835b0252026c96f8b3d007e01ec32d81231b223bbc11f8e968137485c0df812903b215c40099275027a52e4195809a81830f4c2b885dd0b4a18bc31681d90292258417b92e103a2256203fc00500fd025e04b90c31ece090483b407f80760c7a02ad25f06c500ee00885eb01821a3c02a835b004203041e683c30bd6004403f840100aa0db41a78383070a48dc2058129062e032c0948055246e0d3c03f800504ce253c01d93c706ed00ee639803b01de2cac14640cb80b60a140778c72818317ac010801100fe1004002826704c6004c060835b00aa0c64348867f11ba477c1d483dd16b20a443238460818317ac010801100fe100400280c111ba1a4408d8da48183004401085eb00fe04a42058401000a01540fe83171b4a016c0778e0d095d01fe1ae86f300a900ee471807f18e500862f58020802317cc06080cb007615dc0098005176e33bc5ff8b710356161432380110802102c20783a9118609a412b8b29002a075c0d48129025649a400c828d0442253a0d4d5a70659004601d8bff0182191c5b8800506e6032c2bb8013002204a40568269033206a43bb828102f20f7a0d4cb71000a080400681a8840300140958019035308840ec4199800a0c2a008c03b176e004c2bb81ab16e22ffc00280c104020cbc0088265014212aa008c32f000a17ac01d820117fe190c0608647107e032c2c28bb7002615dc0d58cef04d2095c594837d002a00445d583df07ae2c7c0d4800503322d42008c42900210cbe065800500760c2e346831e8183032c2f5803b17fe1614323830b107200548378f5d05864162008c0c100224432179c46d1d1d032e01d85eb0042103c347868b17fe100413480cb040b00146d240cb8422032c8fd87ec82f72aec25a8a22818344541798204807717cc2f5803a817b08f41248d7a807700ec009802100aa15e4207840116ea494c3a58129081600141c68269037e070c2df80bd0b4e0f0c43e843301de030205ec01312860f0421980ef01790386337813d1652007c22c403b807604fa060c17b01820e5201dc333002600ec35083910ae2169c2f188a9114203841a2832e80770ccc00983f30b0a04a44f082cd079a02b41348109107243ac01d8255242604141cc4333827e004c1f985e3059a17c420584050822004c46685a711421614199800507ae042441c90eb086a52e458f81d8866712fc34983d304d204a44f08503289e4fbc1a1871f0ca60414095800d066607621f9c5e50bba16ac450869c86ef0ddc060432b880a0cac28640e1809222dc070812a87cb299c1a08ab087ab04fc08f90ea87974f6c09f40cd896203321a9c35315450ee62a785a2873f0014a6b439b8416127a1c3c7390cc50dfe103894c82c7081c0b1437d8a861afa1afc74b0e410bde10582f686a312fc5bd40ef807e1f8c03d40c181de0f2a013c0c1004d0d16a5c90ea86871844875433da222108488740c18772030201fca75068a110453a803f068905fe6d18da9091636720bdc17f02f50cb60eb88db05723b7215ad0711caa40f46e0908307e641da10ac215200109c60f58270821b0ad4159810d24e10b1e1638f5a8617152c339813c85a7188c111c891239504fe09f822305a61fec74242d385a60b4474b413f827e216c47943078e2a0d0a0d0c1a11a0e0b4c16b8f9c859b001418f41a19a0e06847c5422385aa0b3c16b8efa843f0ad40b582b2819f) (ReplayFast.packedGroup 6 0x582088c70501fa038c36a85670fa61b4c23a837d0002002410591a30c8e1374337877f0d0e044434388cf02e212ac455416183a61aca071c0e302c21aca071c37d0012136c0718475000219145e983bd09a2078c3bf416186fa002426d816108ea2dfc3a180fd08da189c23a869105761d02004c3c50daa1d8c07e847508e61acc3228b590ec603f423986b308fe189c1be800108ea191461886670e0a05840c0871101fa1c1428b85150ade2fac5a187c100122b821e2c0fd07464c3a1bec0fd078a03f422b84050daa11dc3bf848d0cce11d41be86b301fa19141d184a3288e105a246c70501fa00dc26c447788ea11dc07e440588ea03f4202877f08ef1a3422bc4870c4d101607e83bd078b12343b143bd81fa158438284050fa61b4a1bec47b01f9078e2c3847c82fb4774a1540fd81fa1c143cb800103c60df43b1817d08ea15ec28b85130a2a14441d495b714e6235c53d8a7907da0ef4595437d8002145c288837d078a048c53943c587fe11d42bd83c526060ed406184310abe004c3228898878b000428a851114f2047451e437d8a26145427f837d000629dc08e8a3a86fb145c289812314e1078e0bb800103c6189c1e28763079e1e1422b88090eaa134c1be445788ea144c28884fd0d8a11dc22b43c588ea0ffc281850b0782237428485170a2614542888ae70abe2bca0f1c00108ea078c3b184710d66142c46e41e38906000207ec70501fa04b63cb83c507861e143bf82430e2103f633384750f2e137c3bf83ad0fa21f3c3ae880b0fae2bfc36983ff0ec603f40bb84d70c4e1a441e7874104961e1207ec0490a2614540f18451025a1acc3a180fd2be1137e1e683d10c4e1e1426987d10f9e202c3eb8aff0da60ffc3b184d702ee078c23586b289af11d4289851109fa11ac362845791ba1aca07fc63f01fe115a26ac7d71a7111d623a86ad0e0a135426b86b309be1e5c24891c70001137e23a8705081a135226bc479081a1e5a26ac76309aa1b5435686c70aca11d4382848b09021e5c31383cd0efe100c3698b4f0c2e1e7223ac6ad09aa1b5426b87630e2211d4170800088eb11d4359848b0f2e137c240862689bf0f34612877f04861e1226bc6ad09aa1b5423a86b30e22137c26b86d289bf145c26f44d78596135a23ac4790f2e1384369847507fe1d8a270c4790f2e145c5e087d50f9a11bc31383cd0efe0f041d6866689bf15945a944d989b2490a26ec711047a1e7226ac4d50531136ea45800089b347dc1d644d7978e1d0a26ac6ad0822103c3cb848b0ec5102620486d289a7145c28a95f887e725ac00a404f80f2013a179d43b04d9080610082f307e60af43fc8ed6888b11144d3435193160812078c59b040901060d88041008a03c20b4c16906a255dc1d843c985c2437a1bcc93106f20ec4164837286f30b2c1bc42ab92720f242c891fb11220aac48b416986a205a41d884751e390ca61778328882b04a416841b1882a06c21b6c41506d9077620a81dc835710540d540cf882a033a1e4c4150791064e20a8192844f10541134195882a06520dec4150379044620a811086f710541bd437f882a0dfa267c41511fd132e20a88e8899310543b74163882a058a262c4150aa501f620a807c8977105432544af882a1902255c4150c69127e20a85fa893b105428d449b882a146223ec41509350f9e20a83e6876710541d94361882a0d820edc41503b511a620a82810e31071620a82090389079627c81e51aaa488c0c44455891a115212fc2d7076108ce73f8ec5048635fa041c4150106097a086c10d24f508b611682331afd08b6122822d1af9118ea5594c500750a9e12a826a8407080c153446180f216c4ab0445da93a363a22cc485090e0ec2168c2d1000a3612168c2d11d09115624583b085330a6400342d184763ad20fac2cf05760b4474041df83ea0c6201dc1df2a4a00ea195c39f107103d607a832a888f001c136444586822722010c02104e510e63228c3083ab16340ea442d885a1062063c0c70865108673180db21890e1e183887881b3036406f8e7686fb0f043334351884214142478477231d0cce4818905019a12348ca423384663a62197c55106f9088e104835083d307a419741eb89e20cca06ec4f503d501ce06e852100e503860f280e0843708842a582070a7e088c10d4023869a008a1adc1ef070d063e0c79274806b0d6c01a436f86de25fa1bec55706f90d7e104835e85a72e04169425186260942217d553098900e619c8038830b12fc0c241958ae60652134c6a909d6131a07ac27301ea09a20f5c1eb097223b2132c08d2661078e02491ba83bf077c0f081e3132503d6002826501e909e63cd8278868b07bc9a18344884314140b443b1800a364474b823b1d91071e15e8372809f1f2c3aa804f0842071c1d842fd83a20bf4499417589f205d2214c5670f29105600287b885db0bb488e91170d8e446a200c39f000d006e00d846487fb0a0c13643f787ee123424390cc87ef3b0423f8ec285e70bcc63043f385e60b5415e8ecf08da3b521cccde7059637521cbc74b062e1ffa1cacabf13e90e1609a81df09e20ccc08e862a87030b342c681d886e70dcc0028ddc86e741b411d8f8481a3256c43780d086db1dbcae94351912253ea1a2c0e703720372195c00704e50bce195848705e50cae7d684711d0d)) (q (ReplayFast.packedGroup 6 0x4ec0ea8010843b04ec1d04219a7b204a20edc00508b504ee7b381d5217e04ec84b8c0108fe11b486090bd043a075409d8c01217e425c23690bd08fe2e1c860413b83aa42fc0ed90bd08d604ea0edc1db184a371a0edc1db2186090c7b341db9ece075485f81db217a11b42379097218e0f446e3823f12ed04ee860840d081604ea0edcf6703b641dc16b82bd059e431c831908b0c8a01f446741db83b61a3c86390c103aa120485f41db84323d9c3479077170e076c10e909683b73d9c11181da843b074c85890c50b622f4c2618beb0f821f2c1f48079238e396a10cd48b0951075611583cd212e0754860848b043907560ea84110532075610c822b0d1a431c116865120c61a640ea422da18a08b411583cd212e08640028dc725262d3426190b1238e14942308e5a845708ac116cebd1ece0b5483b86910fb108ae04b8f670d22431c1158049212e122c860948b05ba422a115cc230431088624c8464843b1a34863421984323d9c3ec8219218e42f410e82190a3a0a5a10ec479212d086634880050135076e15e906283ab0b0483b41c7825230ec060418f9ee20b2c835414186b638ea04cc0990f9d04e609c80051bc504e6522907a80b301641fa40fd91b630ec1518caa8083063c2c6805f04420bd42ed81d1038204e40d880411f2a012410c90eb2916122c07e4139831e163402f822105ea04e40a085db01820de4a288f8d0d1a11c47c7418f8b1a017c11082f50bb600140c7804101822d44164823b1ba901062c6805f044204e498c81d1179a01042348446831f1634002805f04420bd42ed812704760e620bac191032e076a0b2c2e11b79056616d82dd0761054e16b81c682874f7c1b840f9815a09b2076c00502b1030e1a58164818303040028d8280ef01dc2b784a081833acc11d8e82813316c43f487d7105a110c1f184eb0ba5021e32d83b080c32cbc7e2405b8cfe00e432e865f1121014606080d0809b0b741634035809a001401a83171a4100d601a804d040a016c028806106ba1d2c29d834f08bd018601a804d040a46bc02886090e960e340e1843680a30134102803517560872026c04d0e96021c90b81c300a200d4002843700c20762026c08700a200d49dc858d25be1d2c90b81c303820e245d591ad1a4e0d7c31c893724b60a9c130804c810f00d418b8af717560c5c93a8051093a1a6404c8013006a00143a58cfd295616a42d387eb11461af41f5829302ea1d7c4a74051813200d4300874b19fa1834028831724ea04a4002808680a3026401a8601000e004c30288cd241252ac306874b19fa1c8c00292170386014409480c300c20754aa1864706ee14341d88e9305ae3ba2061c22d1b0608bc74e4099806a001406180f8806b0e7c3a5826701320c5c01a85ab07724b3410e8204806b00143a5803519fa04a415b40358e9633f40948034806f00dc018803d1ad100d601a80050e9633f4043c05105ed00d62d4801301320c5cae99275001a006401a88cd04b20b4a01ac0990e960c5cae98019055a33f4907868f006602643a583172ba60064156927526aa09d467e920f002e169c499930b0d1e1a0c2d48013000a0e0c01a836d09861af424e865323f6021c02883b11a6e03b411d80fb1d15026613380050e9602641c79217071234840ec8381002607040e185a90b560d3c0a98159045619ec0c781430095063e0c783e6828716ac33d85a9002611a413691cb014202ac448832f0c8a2fcc0a182a1124a0fd2115c74b0132004c1cb869f128a49d40a482591141054e002874b01320e3c69085ab16fa4a84346812900a2026c0a983b084170ccc105822a866736646708d7a85ef045c6bd82251af90ade02880bd817a1172133c005000e4854133875a854f16342b882f684bf041466742238092191c228850b177907ce1d88373057e0de2020c12903e601020d3c3f71d6e120c84d40d981b210820bac1a702ea27cc27689f684170b5412f41f78cbe1974448892c83c7547445e4117847608bc73d410b854e20e207bc647064a045c00f822280fb0e7c379807d0dea191c1058357056e0acc697801f0216106203ec35727b2191c15b835d04c20acc09c8019230e082c0f1857b080635b407b8039113202bc0ff807c83c7191c15b86f5082634bc00f820b0566042e37486dd0c72226c0854181a37238ea0b8c0b5068902be13a80af11210306a128028800300043c740398dd21b741b04029805200e40608e7e82c30e6c594412d91c60bbc09741118992088207ed13d1f220b2c87440cd819a240c19984551e49038e00281d880130bbc4c5400181c6199c09680fd0c4e1c44004800108f61acc251846505921d0a004c0fd0c4e002423a843917921acc239876281fb03f4243879701fa002420684830ec503f607e800081ff07dc8dd40fd963a0022071c16101fa038c00487970c4e1b5407f86d3080e04420b0c0fd01c6002420887970c4e044623f876281ff145c28a85671a7211243e583af0f824ff207ec0e30f2e03f41e9877f075a1d543e08beb0e2103f607187970f0a00c426987cf0eaa1f5c3e080090a2e144c1d285390ace0f8c20486d481c7002407e83d10efe038c1d640fd80121e1426980e3881e100c3e786d509aa1b4a004c0fd01c61b542b3800906fa0004382803708ea490c3e987c10da61fbc088874301fe) (q (ReplayFast.packedGroup 6 0x43ac1e58669049a00341cd42898cde0bf20a4c391128a05241444287850e0ddc14f83c4850f0a741508ad084372784a7a812882c30a1c8e5821b0e4605821cac19b02510d2e1ca847919a9026e1cf809a86870e7c1a1401380260d2a199c39f06650b661cf82d8863b004c18e429980260a62111c013044503be00980ee846b004c11a40fd873e03f202dc01300b5042e1cf810a83ef004c0fb4171873e05c2222c39f08890576009815c80770e7c01d438780260e1a0b7c01302dd08c61cf8230872b0e7c1ca4073873e01ca065c39f019503861cf80e080eb0e7c03a40278026009a23dc39f124901661cf805885bf0e7c16f430780260c1a138c39f04e10c86009832086470e7c19142b9873e0ae2051c39f014501ee1cf807a80470e7c0114479873e2afa01fc39f007d11de00984ca88eb0e7c46d4473802623320c6c39f0319029e1cf80a6804b0e7c0124471873e2eb2237c0131145119600986b088c3004c450445f873e515222ec013295d116e009889888b3004c43f4457802621ea0ffc39f03fd11561cf899c88a30e7c4db444b873e21da224c39f10e5111e1cf89ce88870e7c4e24439873e273221bc39f139110c61cf8990885f0e7c4d0442b873e26d2210c39f138510661cf89b888230e7c4df440f873e272a205c39f13c510261cf89ba880b0e7c4f243f5873e26521f4c39f13a50f9e1cf899e87c70e7c4f543c5873e27b21dec39f13b50ee61cf89bc87670e7c4c743b1873e266a1d7c39f138d0eb61cf89a687430e7c4d24399873e26321cbc39f13450e361cf89ae87130e7c4fc4385873e27021c0c39f13250dde1cf89d486d70e7c4ec435f873e26a2194c39f13b90af61cf899885570e7c4eb4013873e004a134c3e104d108e68e28f64833b41c47b0823f1b89055e194800881eb366c15581571bd208e46ef868f1bf203d42458df281eb03d415581571bd208e46ef868f1bf20b841688045033a11e48dd8dee82af0d7c2e68273055610346f981571bf21a3c6ef82bd05aa0b420abc2e105a20f3445b815685570aac11e8dc2847308e46e1435f880237da15ecd9b00920af4a3c8dd6815302a403f82e1022d0cde18a929e85ff0c3c17f400f889a003a174d0db21ba1b1c86a42c58626030215bc3ff1ed909161749377081a0b147d0824505563e7430a8fa3056e148c22587e71056100c7cd85b1284e3d7a15bc0051b363e7406f8f5e848b0f0c1228fa3081a3e740028d9b1c7e0ffc7cd88e5056e3d7a122c2c51f4200146cd84811f521a3c7c382451ebd0b160028d9b058a38fc7ce840f081a100c7d38fa307820f3415586150aba3e6c7cc88e5013302645c642c5858a0ba62008fa6858b02349bb42ab800a3e946fa823b212109261d180608413100420e41f58af60752075c0eb03ea030416d82c51ee9081e3c3836a83171a3c0ec409d8d1e081204dd19714be026c03a84412a5501ae04e806a830f00140c3818b0476557a0c5c18b1c0a361c2448dfe83171164174418786ee0cdc7d7415b830e062c0ad91f883bf51bc5154015802a1c8c09e8591048d06a61ab81a8835708240d586bb26c5076e12493f682bb19dc155409788560d540a1406186f2026c0ed83d103be084c04b81db0d2a0f3445b815d0bb61634103868f0aea0f4420080490022018406785fd06be065c094435f806a568c5fd41df86be026a067c10505de114442b81df019d025e008809707a2012a04dc3790022001422d809b0d1e0e1411d83811b110e16008845b01360f340308e8d0d1e12247e6438185c2383a1bec24d07350de60088fab000a08ec6fd42ed862a0bb21bbc4591d0e12247db437187de53d21b6c24d1845021e0908086865f095436041ada9e21634661832f093500ce2c2836d06e20ddc34c8317006648040d643778e964b2a1b8c68f0b090db61b6835f0b0a1a3c34c8317006648040b4436d880256221afcb1d01e90c261848a01060a27f2184c3110612295a1adc12129c90d2e32e80af09350d1612683b2868720e40084333816e10f41a241498c720522197c5430a82081c466431d8d76498a17ac44100210a3603480051afd001e1cf8007051907ee0f781fa85d71c0c386862885b303841388956842310fc92440f1842203c2169c1291afd069e1fb81a721390b2627582ea842f0b246ac4017aace373a006c00d002e085c44e421d843a2b8a14cc3a9055a4a8a0f9c37903e60b5c14c42cf8d520a8a164d42f26190b1e58a844d15d909267108249047a369a160d3d916e106ce21781b2819f17a4067419b84d6066c13642bf8786342201ec031007a3652026c04d234d09be1a6826e856f00ac18e42ad8ce20cba0f4c73b03d10a9e253831e804705dc01142a3896a0e12123c303048d077610481dc822f045c912429985820b647404297849a51e2149c049076506ce6ff81b31c09054e2e185c7093905461a182cb0151049e093815302a23dca133c1d1125509362008045009208be13980c7a9161072045d4eb0026031a01bc4c1011500be01b802f1b3a00ac720422d82524f645db401d826a0072115c2c91afd088e21880c7020a2f8a079cb1d04e503be07984330c8a191c077421d887e2be209dc749153612bc5de40eb85a2438416a82bf1eed004609d80eb1ece087486380110af604ec75e824d03ab191c03e86608023) (ReplayFast.packedGroup 6 0x1432e865f0e7e01f436e8039095602bc09e898b03b1016e02d803f013610046638b4504320034028835d00b5026e002809a80b7001402d809b8d220c7a02dc21915ee001401f865f27b210046b6805b0dba1adc22c800d04e6069c1fb840307ba0edc23281a50136406202dc05b000a01b60e7820480b700fc200873f0dfa197c0fb805b00d900fe57b803e81770034008403f801a00fc37a93d902520b44655801102520b4423a84410a0e0d6a01fc50701ce4f64094803f001a0484146403f81ce052432e865f028e2bdc057845b0bea139c9ec8655021a02ec1d6803f071a2ad4188836481770b64090834706d60ef403a844508320fa439c852725d602ec409880f075e109c3fa87dd07561254212844d07c22c545cc80a181420aaa086c0e70292197432f814715ee02bc22d85f527b204cc202840b08120d7c39c8341255e103c407810d0f360034127831304f606ec96a413381ce4f6409081490252197432f814715ee116c37a84e7028205741a0813282bb10e41d084470e7210ec9758443062e0b120a0c65d0cbe051c57b845b0dea0504086413385b200fc1c6852710261dcc09987e1072d05068fd80330409043636d86f50cba0434198927105520c5c0df881c81cf052432e865f028e2bdc057845b0bea139c9ec86550d8a039c23a839907660fd422a834101760034283805907620384293873925de203c3f9879b0fba4d9c214842481cf141c0a4865d0cbe051c57b80af08b6139c9ec805901ce281c50489fb03de149c39c935881cf052432e865f028e2bdc057845b01ce28d45088141146d039e0f0834102460d1c32e865f028e2bdc22d805902924f6409480af0bea1bc437a84e70caa1b1405b80e7145a285452380330a4e204c4078815001a1fd43cd87dd0ed6125c9b3827d084a03a421482371e61039e05b81e102460d1c32e865f028e2bdc22d805902924f6409480af0bea1bd4273816301ce284c39c800d186607eca31808d02b9039e27386f50cba197c0a380af068e078457b845b00b20d040b180b70db60a6c9e98a2301ce2da40748a1d0ece0c5c3cd838b24a206fc9c240e789ce051c2fa81490cba197c57b845b00b24f4c057834703c20d040b18a23053602dc09186550d8a058407387690ece1db43fa879b0fba20ec24b925104fa109421482370c49058637a803327b204a432e865f015e02342808a4103c605747938f21097e113c51e415d846e092c0608691062e55ec2ff41498a0e05841a393d9029200ec32e865f028e2bdc057845b09ce01d40ae8163145905760a484b127b204a432e865f028e2bdc05786f10dea12e4973815c82c728ac1c08a0f0e724daa0b0c14909624f64094865d0cbe051c57b80af0de21bd455a815d82ba0714135415d8e4607e4102831905de00a20a4c1470dea00cc2588b450cba197c057957b0409051e37a86db099e57b432f86db0e7e0d8433684c5099e18e437a93d902920cec1a3814714ba2954182815c82931b6c26784c527b21cfc31c865f0dea051c1b0866b0cba087c336814907c9057609c84b30a0e297a0a4c129038e30ec15d83091dae0d0425a8a20828f18e41b0836f04ba1182095c4670821044e57b834282230014712410b8a4205c207ec401028d03e6599895c81c7094c82740cd888206040dc40a1889e0dda048c441109638ea042c24d025500d61228f96802719b422e400d95ee003401a832a801b2bdc0098085006a038c00680a101f2100406682590afa118404840f9801a028457b803501c61a0c04840cd83360bcc06640e3801a1a3c042801300a902860428013001a0284055c68f00a9028609480850026061a042c08516ea2bdc00686850d22024618c802527b208c42008087049a0a5c056819b0256099c24f8272810b0034002809100261a640428129092202f2009c00d0142001405580130d321a4409482a6802702ac009800d01420c5c57b8025000a19bc2008121025202f417b868f17b6021c20681ad046102ae0098749001a028418b8af7000a4f64118865b2a1e024634c86910949004e00680a1062e2bdc01280050cde0d2c04883c3040a0bc42cb80e30d2215ec009811311ba12dc5af828681230034050831715ee0d2c01280050156038c3488d050122044a071c2a7094a04a49ec865b046102ae00680a1062e2bdc1a58025000a0e8c1e6868f1a0a4f7c030828700ea04d425a812101561cf44f882ef06b10286050800c81570a1c25a83ea814300d418c4091896e0a1a040c4c1012101b664886a3126a0964230400d801a0b3202fc2b10566006463c400d81c600d4200805f08d209b403680ad15ee15cc2c6867b002611a4346800d06c60c7423e80af03aa497c0e480fd07e60302036c05f08d24b7c57b85730b1a19ec00986870d1a0034200824d03360d8c907831d02de574c1bd860702b9017e200805f04da01b4126819b0142483c2c681612ba60df4144406d8802017c1368081014201b2040caf70802017c96f81f30e7e06a40a492130d02241c1e68b3d00ea0c3c59d406d8b1a1004006805f01f207cc1368363064e01b40e191cb0e46241c0ff406d83e60444055888c80bf0964239800d04c209fc140825904ae2bdc2c684010a8611dc118806d004a021c1268175032e017c0b1400d95ee1004019810b010209ac23483d5027e)))) (q (q (ReplayFast.packedGroup 6 0xec427a92f725320164ae082de835305c40bc81ab07020ec427a92f725f64a6402c87bb05be06a43d88103057906ae1a483808353140c31841a7aa8e2002059c0650165003e1f0800e82db0fb46a882fb0a0231fc0b6863128a1069601c82fa833b0ce401f411f87f607449814103897e0fec1fc83b503a211341348432819f13fcadb40a986ba00fa03cc61f015100561238281002900be1e9802e80ef00f4166404d81c60fc4194401d82420c4425a801c808b01dc2008041002218547b7403d88020104008804500f2033c6ca8f611ede00f492186150f8a08dc4168f352452040c32a804d0926522c42e8f6c82071a447b940cf819e01dc03c8205048648a419f40cf80ee1a4419a407987b20116348840100f2033c6ca8dd3008a040a067c40100f200441e0819d00ee38e47b78f7301b6033c32d8219023d067603c819d1c7239941708e28833b010400880db031e39fc7b78f731ec6033c4af8f65091e0ada0c7c243066903b657b80ec83172bdc0d5407595ee01d202ccaf700b102fe57b80be80f72bdc03d418795ee287a0c2caf71955009657b802483032bdc3d1417f95ee2fca0bccaf708bd05d657b92ac82e32bdc22a416f95ee28520b1caf71591058657b8a9882932bdc1de413d95ee29b2096caf715b5049e57b8ad6823f2bdc1c4411b95ee0e12088caf7153d043e57b8a5082132bdc516410795ee2b42071caf715bd037e57b8aa081332bdc54e408b825210040568273032e02b4200826d0802022c0cf827281172bdc9ec8b71080208242bd804903ba19840d8842d0506534203cc0df01c601e47b78077066901e606f840d00f2374c6ca8dcd00ee123c6bf407981be0044200804100f2103420182630782129404c808b1ec642a403b848f1d7102667b290b500ee123c75d408b8c2a16c45c688b30ba501e606f840d08060044200804104c60ba430a808b078201e432d92772176026486c40e3879e037e2068b1d021d0366170805e819f1004054c6150081025e2448e7e8117374c3638dcc80f342bc36390a880bf012c00284a4809704bc34c955f00960f447b9840102e2004402f8e65081a0f34087405f9ee603444718dd3015204b402f831b064a038a025c8e3025e01e40fe8401009501e61e784a480970814a91803585de017a018c08b020e088a017c02f08020f34117402f880200bc1e68bc9082500be0448261005e0f34200868d080e012c01880351fd23ed42458fe0806b08ec08882dd01e900c634684070dfe0f340188035047603d416e82ae806b2bdc30d83cd0d1a175c1c4882f01be1f1c07a8beb05ba01e2018caf70c361bfc0bc8097105e1f1c0188d9d006a037c1c440978bae025c42e88811f51025e7d186c91fc5012e01783cd0d1a0de40258fcd09163f1a025c24d0d1a012c11d82130bb6046c2c680ce811310041ca407984763812018c81902fd00be0178401008200441e383cd0d1a01e413080771b2a3dcc7b08f631e9e00c492185b30f824bc43e586c71eda101c11c4079805e10041e6868d00ee01046ca8f731ec2052401891d90b623d94203848b1ed900be200804100220f34022802f1b2a3d8471c80db24861f243b29489012901de0028401163a0112027c04d073a0b0c1b94045808a195416e804f1ca6395c28e948b1cb2122c72f404f809e011416582dd063e081407c81cb04be09b2027c3cd008a0b7402780c701e9013e00883cd008a0b7416b8655008215a4027819d03b2049c08482b509420c94038811f0e52193c25d404f879a1074a459443009a35cc1b44045808215a4022804f1ba601dc851801110321f243b2948918cd01de6e983cd04864372027c69106150116732868d0521010600980051ba1004e009806303b5004e03c83c7215a004c85080310d1a437c2b583a50f8200440b18f71047e08a47ff80450082398c03b82dd009e413484990b9011204a40ba8097040d01160b1804528f2063a03cc01302c601e458e841c80f3434400990a102c601e40b0841680f32f240b14013878642b40088013081a0ffc73180d9217200ac02780790ec2024a009c163079a434402490d7002655948dd816e80272bdc0088163079a43440c0813d0026120486f413d8aea041c1e183cd0092022c1f683ef057e04f49f74181a1a205be23590c882c7058c0c090db1ee205bc7634181800a38820b8cec702c605be34783c882c73dc476382d521010586242846d21be074c8644035806a3edc3648fb482bb01a41674137826e03d2059c0b301d105267b88f5f0d923dca0a3d479024d035e01c80d682830e04186866f075d03b60768691000a004c1ef83dd28ee04a44f09443045a040414c82c1077d03b616680138802004c322944517a6041c2b985a7038a0c848ce826c80271a3434780ed00260502076c68d0d1e03b20a0c00507ae2a940ec401380260f0c1e88059097212d42d3818b030a051a009c0490af612c493180130281051e5f9945b08f5004ea228bd323760c8428183bb276e004a0a0c4b113c2016411684b9096a0e1c10e83e2827b0c1c22e4133800a04360068dc081cf00e435040d7880200fc37c846f0aa902be1d58b8281370eb4535843d0882299406b8a6c80fb00e439f93a680b700e4488403fa7b2003401c812901a100e639f803f00b6100401c846f0df900e602d868f0cf6) (ReplayFast.packedGroup 6 0x49c514873900d20c4c9a34001800200940068003017601d4011844101c6049c05f81090592204c40787f50ffa040c0ba94de8047107c0c0814906520aac06586a9004610642fc80730a52203c3cd87fd02060ddc050855b098e4b6442181b704f5008e15586a9086a4f7cae083e107560ddc05081b5098e06bc0d34013886a044a000c025001a0004009802b00460eb428180ad09ea397a011c001004600940c0800d00d200ec50781090882042a01dc02300d200940008181001a000c19980608057008c1948069145d004e0008025001a004c071832900de033405b93071595004e009802b004601a4012811308820422015c00d004a000400993d109f2000c9838177030201d402681fb036e011a009c02509f2000c0c68001170a2044910818902ee10dc01d8025170a204c3fa8003022601d41f682c68003008c012800d00061004046802b0002004c0298177008a05240898075087601e407e83ed2b9242dc1e690b280df06040718329152638ec22082e280a7000c2008001011a01141d6850302260a3c03a40458046000406d81128077000ca798025001a05241d68323260e01d41f485f700a600eca364001a60e000c00094f304ea008c26180250302003403a852d101e1f74022806901a628045178109144a4c4427c8053168e0f8407d817b15d21ebc3ea8a210f9a0cbc58a822128390116001807500460094006814906520eb4191800f07d217dca36824b0a69000601184c3004a0604006800302ee0114039844b089205241948cf5086e0d9c3559307012a01d41f487610a5a17dc02987550f96203ca3080010ba2173c0bd87dd0b3a14f43328422808b05dc01584c3030201a4084804500c34c1c512404583de17dc87d805302fa05ea011c025030200340308c33004601149838162808b00340128061004606046198e3b0122204c0dd8773260e0a545124023804a0184011800d008a04f40378a4e808b00340128061008a038c549806f816a0242030c023004a003419483ad008b140c00284f51b99008e012802306522e1440a88330292000c0c68181001a0114983807507d217dc0298173007705242ce83290ba209d45c288130f42112c0bb803b086e0cbc15c82a50cb6048c173824105c900ee3d781a300760792022c8151066203c3cd8149001a000c20c804500ea0fa490880f104f901164098773000606341f6811f06ee01f4007402380060634012802300ea11041f680e3023e525c08388130ee601f40844023804a06040068c330006063429688150ed603a405a802315964c1c54940238006063400680250226060461984f90a5a20543b580e9036e20cc0bb930702c60134301802305d61b9c2488044804713e429688150ed603a46199307127a058c01180e5011e02c405988112442167c02283a50f8204643a9404d867233b4557404589f2196c09187f28077195c901402580060dac5158069000a00940bb81df001a0b4a012c025000604b41b58a2b03ce01a40068b3502660c6401d8075158e2e0c1d5806f04ed00ee0018a2b06d601a459a813306320094258958504ed0096001800d14560dac0348a6b166a04cc00293d915ba04b46e586910d32011404340238726018200bc77304a20422001c0031ada038c06781270d520524084806924d204f41518107097a1134a9b88070f0609ba001c03b16de000c0268733002e0ddc155800f0d5212d409a926908c60eb408e81eb004620043b9814f060605044834017809a00ec5b78733002e28a4354926908c600945004017802e003403484b509820cb200bc04d0076000c5b7800d0e66289c56687490982100493495b72b4601a453381c30046001404f811325b6005c1ff83c30865027e3068435044e0ffc0d940238caa008a01dc4c1001a02bc026803b1586559453283e9013e28940ae8ac480770044ab2804d0e6610fc1d6809f05561aa40af803b0b0502be04f800d2aca013439995a30cda00ec0e084ad075602bc35480bb018610fc0128a6481871aa401d8733004a0eb2057c2ab158a28a421f8069170501366b684711ada0ca451781e700d21d2426092692b46525453781c115b2013456984b5026a0a8c03e844f0e16573a026cd6d0652000c02b8acb009a02ba03ec135023a12d40a6402582be160a007c00f1ada0f9c0bc838102e206a401d807d057a1aa41cc815f0e76160a007c179004a0ec40bc838101c206a41cc800f01864bdc0ce83e6801f0ec40bc838101c201f415e81a9073205c402c81ab07ce00fc19c92fb25321eec25882df0f62047c00783f8835710043628217101a1434132417982f252ac1d8417980fa0af405483e70d5205c439981a90732057c138858281c301f415e81a9073213b427983b11ada0f9a03ec1a9073205c40d5807d07ce1ccc0d6834d019e0ec4070805907da06c43528431023e0d3c16f838102f24ae20d8c475082906b60d6807d07ce06ac0d881a907320e040bc80c2836301f41f381a9073211d4094834d0ef60b441a7843082db140420093b502d906ae0d583e700fb1ad4200807c835706ac0d6c0cf076106ae29081ab260e01620d5c1a9073206ac06181ad070106ae0d681ab070106b60d4839926aa1dec21841ab86ea00920d4cb75004a06a49348b7527b20f9c1c08349035506a69ec83e716ea49a40d441ab82e2)) (q (ReplayFast.packedGroup 6 0xc45b8401010a04a465d80112aca003e012800f0039001600282cc801f01e40bf4005800a003418c803d001d00be65c8132801f0a9c007802e806309d4142400180020492017c0010a9900b60008bce805700047e5402780024a22012c0011edd002613f8008804700047b0401d80023daa00bc0011cfd001e7b980018802007400b80050002008c0458007047604da003c0230116000400b804e800300340118b1d0046022c00b80050306090c01380250bb609b40a98001000e0e0c1a7808304fe0d12012c017000a0542000c26d049e008c04580171ca6083400281830486009c009896f041e0e943e2882d0f921d94114824d06720c0c000802b06aa095405380090f66009413c402b8002022c00b8e53000a060c013801312de010408a8303005605dc0c88197033e2d0c18c841b00e21a0c22b8301286e09fc1bf402b8672029c1b187bb0d8a35b43c085d70bb253cc2d780a518ce1074273815a804700b4347802b047608f4011402b805a1a3c00b80050056072c121822a805b005c00288e30476376a015c01711c61a3c42c4027802e2182011c017000a055200bc0170056009c00b80130a3a008a015c01703ea005c28e800d002e004c002818f00fd009e2bd801a804b02d405c8092802f001400b801d004a022c34780f905b602f41194025803a005c012800502b2034411d80f4804b04145e68020804700140ac80f8803700fca394017852e005c00e801b015500760028015063d006e00b86910332005e00b801b05de00d41a783188037006c08b823b01b1006e002807f044a059417b4017800a082c11d812e801f00e446e400ba6aa002600b800b001e0d3c0048023003a006c0568167052e219200ec00b00c60d3401980f88013002c20087451c6e2df41a986b700120272007c00b001e02a4011400f801600740078b750035003e007811b00d205ba011c42100d2285a00dc42f00d227ea007c00b295604ac27c800f00d214d425b845109620ee4a90805d0855003e00d800e803b0c0c189838f18ea2df40b7800f1426285c4fd84410ef616141a78a0c803731b4506401780360014006801680372dd4005401792960b4a005c01b002e0004006800b082207b4509812b062a07a43db87bb0ee61db400e81210296084454b813107f62a52005c001001a008c18792070f76205c012842f00160be2012d3d908420374007402380360004220830f03e2200c25884b909ce13d406b8a168037000400b81110e7a046c0f6800d003612c425f816f02c201a418a8a388037005c088811b0802000400681130036043c056800502de12e4653401b8036037c39f81a505fe026200dcd590f76205c06e816e802f00343a484c1000a475400b806d00261a3c016955f25b6093407f8851074e073200bc4c10e920054040926306a100560068015025e00e434685a9002651cc330864504010056126800d028e169c2008089037a065409480ad010a09cc24f83fd0435004e1e8801700260f3420083c30aea005400d8bdb081a09b200dc00d01aa0ea4008840100b204bc136840301dd00560448013802e004c00683a9028e04ba009c01b002e0f341e1857507a2169c0068195002203dc009812916a2035400a9237069e050c02c4013801a00441308b752aca0d5400a814301da004a00dc0170802006c13581c50c8e03cc075401b802e00fc1e683c30722009400d93df2a7620fc3c58ced004606fc0e495a300ae4fb467682930a1a05a200dc5750b4e005c1e68391004a05ac4a283d1001a00cc200826b04b6097411a84730752009c3a482ad0035009620083c3004a050c135402587a2005c01983cd08020f0c012958917b50096000803f0802068402c8315004a04e408684b900d2102c051833c8047005c011813e804b01ec02c83ff05d9008e1e883cd002e00cc00681c32b460f0c0e88057003603240628049073643aa00dc0010226016418a833708f604e200bc2490d1e0f34006801721a6143c28e8042802f0034341868f079a0f0c1e8801727be006c024836d0e9a51e40948037015a060c729805901b611ea00dc3c3079a1004006868f07a2008c00d81fd00fe548c01a8215045201aa011c00d0d1e238a00bc0170046003434a868f07a2012c03f80d111c6055c10a8229012d008e200812913c2062c0cd4017801a1a3c1e68401078615d400b8049006204a415f840306e1005e0fe826d0286548c471401382720434060814503ae003a001c00d000a00bc03b4001801a0094000801305ea000a009c0250002002e25c800e800712e40844001804a000c000803f06724f64a79800b00ea026c0b680130882049c9ea80170ef9004e01f833902920aac39c828b255d002e0018001007e4f64a798025001605241d6947f06ae204421b92211069002e0018001007e4f64a79802500460034005801309da149c40892210055004e261803f067204f44638e3b012203341ab880f00ce019452d8a690f521ff4a5a932108a6080a005c025000200fc9ec8023001606dc261800329e60d5c01d813d14b61ce400986af14d20f84266403b800200949ec8023000653cc276852710224884001803f27b253cc015c33927a9002e05b803f0672058c53287390246002a011c001004a0034200802300b6049c51480690121008e0008025080206ec01c873f05f6) (q (ReplayFast.packedGroup 3 0x4a4166800116ea00340028003040a0344014801b05de00c2001c001069e000a002c00d0002002c001c017295602a418b835b030a11d4028812302420ce450592c713fd00060028003001e1a840738b71040a00041ed824d28f20214080896b28d604a461181150802066c0048027032600b2007c005000204a40568401018e0082002c2cd001a0004002869100a9001601180170922017a000c401000a000c12688b70002039c3508c910af651dc330801f003232ec09d8533001e00bc0158186801f000c00780108003001445b80030802022c0128085025232ec0569565116e000c139802b291605fc0004025800a) (ReplayFast.packedGroup 0 0x1002a000434780130d32003400e8023090a001a000c00116ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33615 : (runProg 6 (evenMask 217) (s33615,get4 s33615 0) p33615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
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
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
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
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h20 h26 h42 h76 h82 h86 h88 h90 h100 h102 h104 h106 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33615 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R Z7319 u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4910 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1956 102),(R Z6211 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2840 127),Z6844,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4028,(R Z7510 u88 88),(R u65 Z226 65)⟩,⟨Z1168,Z5187,Z1168,Z1168⟩,⟨(R u42 Z2148 42),Z6448,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u124 Z3105 124),(R Z7040 u82 82),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4366,Z7624,(R u65 Z434 65)⟩,⟨Z1393,Z5865,Z1393,Z1393⟩,⟨(R u102 Z2382 102),Z6616,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3229,Z7132,Z3229,Z3229⟩⟩,⟨⟨Z691,Z4710,Z7814,Z691⟩,⟨Z1631,Z6095,Z1631,Z1631⟩,⟨(R u49 Z2598 49),Z6735,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R Z7223 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,Z7359,(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z4991 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1978,(R Z6240 u88 88),Z1978,Z1978⟩,⟨Z2880,Z6881,Z2880,Z2880⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4078 u76 76),(R Z7529 u88 88),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u20 Z1201 20),Z5507,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2212,(R Z6507 u104 104),Z2212,Z2212⟩,⟨(R u124 Z3121 124),(R Z7061 u104 104),(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z4468,Z7646,(R u42 (R u26 Z475 26) 42)⟩,⟨Z1470,Z5984,Z1470,Z1470⟩,⟨Z2454,(R Z6648 u104 104),Z2454,Z2454⟩,⟨(R u127 Z3255 127),Z7160,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z717,Z4753,Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6128,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6759 u82 82),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3566,(R Z7243 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R Z7403 u88 88),(R u65 Z63 65)⟩,⟨(R u20 Z985 20),(R Z5047 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2050,(R Z6360 u88 88),Z2050,Z2050⟩,⟨(R u113 Z2940 113),(R Z6907 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4140,(R (R Z7548 u88 88) u104 104),(R u79 Z334 79)⟩,⟨(R u26 Z1292 26),Z5706,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6552,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u127 Z3166 127),(R Z7090 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4524,Z7687,(R u79 Z557 79)⟩,⟨(R u26 Z1506 26),Z6019,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2526 113),Z6679,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R (R Z7181 u82 82) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4810,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1846 100),Z6154,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2738 113),(R Z6794 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,(R Z7267 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3976 u76 76),(R Z7493 u88 88),(R u65 Z130 65)⟩,⟨(R u86 Z1110 86),Z5135,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2130 u106 106),(R Z6399 u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6956 u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z373,Z4188,Z7567,Z373⟩,⟨(R u26 Z1308 26),Z5823,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2344,Z6584,Z2344,Z2344⟩,⟨Z3212,Z7109,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z634 15),Z4638,Z7726,(R u15 Z634 15)⟩,⟨(R u86 Z1546 86),Z6056,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2544 49),Z6708,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,(R (R Z7205 u82 82) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z760 15),Z4878,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R Z6184 u82 82),Z1871,Z1871⟩,⟨(R u86 Z2788 86),(R Z6822 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3686,(R Z7288 u82 82),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3742,Z7333,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4918 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1960 102),(R Z6216 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2849 127),(R Z6864 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4036,(R Z7514 u88 88),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),Z5451,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2152 42),Z6463,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u124 Z3109 124),(R Z7044 u82 82),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4426,Z7630,(R u65 Z446 65)⟩,⟨(R u26 Z1397 26),Z5943,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u102 Z2389 102),Z6624,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3235 63),Z7139,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z695,Z4726,(R Z7829 u104 104),Z695⟩,⟨(R Z1654 u88 88),(R Z6103 u82 82),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2622 113),(R Z6741 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3463,(R Z7228 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3810,(R Z7380 u104 104),Z35⟩,⟨(R u20 Z973 20),(R Z5007 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2015,Z6272,Z2015,Z2015⟩,⟨Z2884,(R Z6887 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4098 u76 76),(R Z7535 u88 88),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1273,Z5640,Z1273,Z1273⟩,⟨Z2237,Z6524,Z2237,Z2237⟩,⟨(R u63 Z3127 63),Z7067,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4484,(R Z7667 u104 104),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1480,Z5996,Z1480,Z1480⟩,⟨Z2477,Z6656,Z2477,Z2477⟩,⟨(R u127 Z3260 127),Z7165,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z722,Z4760,Z722,Z722⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6135,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u124 (R u100 Z2687 100) 124),(R Z6763 u82 82),(R u124 (R u100 Z2687 100) 124),(R u124 (R u100 Z2687 100) 124)⟩,⟨Z3589,(R Z7247 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z7407 u88 88),(R u65 Z70 65)⟩,⟨(R u20 Z989 20),(R Z5053 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2055 u36 36),(R Z6368 u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2952 113),(R Z6916 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4148,(R Z7555 u88 88),(R u79 Z343 79)⟩,⟨(R u26 Z1296 26),Z5729,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2317,Z6560,Z2317,Z2317⟩,⟨Z3195,(R Z7094 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z585,Z4538,Z7696,Z585⟩,⟨(R u26 Z1513 26),Z6027,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2530 113),Z6686,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7185 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4838,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1853 100),Z6160,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2745 113),(R Z6800 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,(R (R Z7275 u82 82) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3992,(R Z7498 u88 88),(R u20 Z158 20)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5143,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2135,Z6408,Z2135,Z2135⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6975 u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z378,Z4324,Z7574,Z378⟩,⟨Z1341,Z5829,Z1341,Z1341⟩,⟨(R u42 Z2349 42),Z6592,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3216,Z7114,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z648 79),Z4674,(R Z7748 u104 104),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6071,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6714 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3394,(R (R Z7209 u82 82) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z764 15),Z4889,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1896 u38 38),(R Z6192 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2794 86),Z6829,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3691,(R Z7292 u82 82),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7344,(R u65 Z21 65)⟩,⟨Z917,(R Z4958 u76 76),Z917,Z917⟩,⟨(R u102 Z1970 102),(R Z6222 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2859,Z6869,Z2859,Z2859⟩⟩,⟨⟨(R Z269 u38 38),Z4048,(R Z7519 u88 88),(R Z269 u38 38)⟩,⟨(R u20 Z1187 20),Z5461,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u42 Z2156 42),Z6474,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u124 Z3113 124),(R Z7048 u82 82),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4446,Z7635,(R u65 Z452 65)⟩,⟨(R u26 Z1406 26),Z5960,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6632 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7152 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z703,(R Z4739 u76 76),Z7839,Z703⟩,⟨Z1659,(R Z6115 u88 88),Z1659,Z1659⟩,⟨(R u113 Z2633 113),Z6747,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,(R Z7234 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,Z7389,(R u1 Z39 1)⟩,⟨(R u20 Z977 20),(R Z5030 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z2024 u104 104),Z6290,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2906 u104 104),Z6896,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4106 u76 76),(R (R Z7539 u88 88) u104 104),(R u15 Z302 15)⟩,⟨(R Z1282 u90 90),Z5657,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2242,Z6536,Z2242,Z2242⟩,⟨(R u127 Z3151 127),(R Z7082 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,Z4498,(R Z7672 u104 104),Z512⟩,⟨Z1495,(R Z6004 u104 104),Z1495,Z1495⟩,⟨(R Z2502 u104 104),Z6664,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3264,Z7170,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z728 15),Z4765,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),(R Z6143 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),Z6768,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,(R Z7253 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,Z7422,(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),Z5099,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2089 42),(R (R Z6375 u88 88) u104 104),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2958 113),Z6929,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z4168,(R Z7559 u88 88),Z353⟩,⟨(R u26 Z1300 26),Z5740,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2327,Z6567,Z2327,Z2327⟩,⟨Z3199,Z7098,Z3199,Z3199⟩⟩,⟨⟨Z589,Z4550,(R Z7714 u104 104),Z589⟩,⟨Z1529,(R Z6034 u82 82),Z1529,Z1529⟩,⟨(R u113 Z2534 113),Z6692,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R Z7189 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4848,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1860 100),Z6168,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2764,(R Z6804 u88 88),Z2764,Z2764⟩,⟨Z3647,(R Z7279 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,Z4004,(R Z7502 u88 88),Z194⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5167,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u42 Z2140 42),(R Z6423 u104 104),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3056 127),Z6991,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4346,Z7584,(R Z400 u88 88)⟩,⟨Z1375,Z5836,Z1375,Z1375⟩,⟨(R u42 Z2355 42),Z6600,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3220,Z7118,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z659 79),Z4684,Z7758,(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6079,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),Z6720,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3432,(R (R Z7213 u82 82) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z768 15),Z4895,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1901 102),(R Z6199 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6834,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3703,(R Z7309 u88 88),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z7350,(R u65 Z25 65)⟩,⟨Z961,(R Z4980 u76 76),Z961,Z961⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6228 u82 82),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2874,Z6875,Z2874,Z2874⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4064 u76 76),(R Z7525 u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨Z1191,Z5496,Z1191,Z1191⟩,⟨Z2189,Z6492,Z2189,Z2189⟩,⟨(R u124 Z3117 124),(R Z7054 u88 88),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u26 Z465 26),Z4456,Z7640,(R u26 Z465 26)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5968,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6640 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7156 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z710,(R Z4746 u76 76),Z7847,Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6122,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,(R Z6752 u82 82),Z2645,Z2645⟩,⟨Z3525,(R Z7239 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,Z7396,(R u1 Z43 1)⟩,⟨(R u20 Z981 20),(R Z5035 u76 76),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2029,Z6311,Z2029,Z2029⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6903 u82 82) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4118 u76 76),(R Z7544 u88 88),(R u15 Z314 15)⟩,⟨Z1287,Z5683,Z1287,Z1287⟩,⟨(R u42 Z2255 42),(R Z6544 u104 104),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3162 127),(R Z7086 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4510,Z7682,(R u79 Z550 79)⟩,⟨Z1500,Z6012,Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z6671,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R Z7176 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4802,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1798 100),Z6148,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2727 113),Z6776,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3617,(R (R Z7258 u82 82) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R Z7489 u88 88),(R u65 Z118 65)⟩,⟨(R u86 Z1053 86),Z5123,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2121,(R Z6388 u88 88),Z2121,Z2121⟩,⟨(R u42 Z2982 42),(R Z6949 u88 88),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z365,Z4176,(R Z7563 u88 88),Z365⟩,⟨(R u26 Z1304 26),Z5746,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2338,(R Z6576 u104 104),Z2338,Z2338⟩,⟨Z3208,Z7104,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z619 15),Z4630,Z7718,(R u15 Z619 15)⟩,⟨Z1536,(R Z6048 u88 88),Z1536,Z1536⟩,⟨(R u113 Z2540 113),Z6700,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R Z7201 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),Z4855,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6178 u82 82) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6811 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3668,(R Z7284 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4008,(R Z7506 u88 88),(R u1 Z201 1)⟩,⟨Z1150,Z5179,Z1150,Z1150⟩,⟨(R u42 Z2144 42),Z6434,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3063 127),Z7033,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4354,Z7596,(R (R Z404 u88 88) u104 104)⟩,⟨Z1388,Z5857,Z1388,Z1388⟩,⟨Z2364,Z6608,Z2364,Z2364⟩,⟨Z3224,Z7125,Z3224,Z3224⟩⟩,⟨⟨Z676,Z4696,Z7766,Z676⟩,⟨Z1627,Z6087,Z1627,Z1627⟩,⟨(R u113 Z2573 113),Z6730,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3451,(R Z7217 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z792 79),Z4902,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,(R (R Z6205 u82 82) u104 104),Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6838,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3718,(R Z7315 u88 88),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,Z7327,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4913 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1957 102),(R Z6212 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2841 127),Z6845,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4030,(R Z7511 u88 88),(R u65 Z232 65)⟩,⟨Z1171,Z5189,Z1171,Z1171⟩,⟨(R u42 Z2149 42),Z6452,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u124 Z3106 124),(R Z7041 u82 82),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4368,Z7626,(R u65 Z437 65)⟩,⟨Z1394,Z5867,Z1394,Z1394⟩,⟨(R u102 Z2383 102),Z6619,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3232 63),Z7133,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z692,Z4712,(R Z7822 u104 104),Z692⟩,⟨Z1644,Z6099,Z1644,Z1644⟩,⟨(R u49 Z2608 49),Z6736,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3458,(R Z7224 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,Z7361,(R u65 Z31 65)⟩,⟨Z969,(R Z4998 u76 76),Z969,Z969⟩,⟨Z1998,Z6242,Z1998,Z1998⟩,⟨Z2881,Z6882,Z2881,Z2881⟩⟩,⟨⟨(R u86 Z285 86),(R Z4080 u76 76),(R Z7530 u88 88),(R u86 Z285 86)⟩,⟨Z1202,Z5605,Z1202,Z1202⟩,⟨Z2217,Z6512,Z2217,Z2217⟩,⟨(R u124 Z3122 124),Z7062,(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z4470,Z7647,(R u42 (R u26 Z478 26) 42)⟩,⟨Z1471,Z5988,Z1471,Z1471⟩,⟨Z2465,(R Z6651 u104 104),Z2465,Z2465⟩,⟨(R u127 Z3257 127),Z7162,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z718,Z4755,Z718,Z718⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨(R u124 Z2678 124),(R Z6760 u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3572,(R Z7244 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R (R Z7404 u88 88) u104 104),(R u65 Z65 65)⟩,⟨(R u20 Z986 20),(R Z5048 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6363 u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4142,(R (R Z7549 u88 88) u104 104),(R u79 Z335 79)⟩,⟨(R u26 Z1293 26),Z5726,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2295,Z6555,Z2295,Z2295⟩,⟨Z3175,(R Z7091 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z579,Z4530,(R Z7690 u104 104),Z579⟩,⟨(R u26 Z1507 26),Z6020,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2527 113),Z6680,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),(R Z7182 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4812,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1847 100),Z6155,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2739 113),(R Z6795 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3633,(R Z7269 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3978,(R (R Z7494 u88 88) u104 104),Z141⟩,⟨(R u86 Z1111 86),Z5137,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2131 u106 106),(R Z6400 u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,(R Z6957 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z374,Z4318,Z7568,Z374⟩,⟨(R u26 Z1309 26),Z5824,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2345,Z6587,Z2345,Z2345⟩,⟨Z3213,(R Z7111 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z645 79),Z4640,Z7727,(R u79 Z645 79)⟩,⟨(R Z1549 u90 90),Z6060,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2545 49),Z6711,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,(R (R Z7206 u82 82) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z761 15),Z4879,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1892 u38 38),(R Z6186 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6824,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3688,(R Z7289 u82 82),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,(R Z7336 u104 104),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4920 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1967 102),(R Z6218 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2850 127),(R Z6865 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z4038,(R (R Z7515 u88 88) u104 104),Z244⟩,⟨(R Z1179 u88 88),Z5453,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2153 42),(R Z6467 u104 104),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u124 Z3110 124),(R Z7045 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4428,Z7631,(R u65 Z447 65)⟩,⟨(R u20 Z1399 20),Z5955,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u102 Z2394 102),Z6627,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3237 63),Z7144,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z696,Z4728,(R Z7831 u104 104),Z696⟩,⟨Z1655,(R Z6104 u82 82),Z1655,Z1655⟩,⟨(R u113 Z2623 113),Z6742,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3464,(R (R Z7231 u82 82) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R Z7382 u104 104),(R u1 Z36 1)⟩,⟨(R u20 Z974 20),(R Z5008 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2016,Z6276,Z2016,Z2016⟩,⟨Z2885,Z6889,Z2885,Z2885⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4100 u76 76),(R Z7536 u88 88),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1274,Z5643,Z1274,Z1274⟩,⟨Z2238,Z6527,Z2238,Z2238⟩,⟨(R u63 Z3128 63),Z7069,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4490,(R Z7668 u104 104),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1482,Z5999,Z1482,Z1482⟩,⟨Z2478,Z6659,Z2478,Z2478⟩,⟨(R u127 Z3261 127),Z7166,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z723,Z4762,Z723,Z723⟩,⟨Z1765,Z6136,Z1765,Z1765⟩,⟨(R u124 (R u100 Z2690 100) 124),(R Z6765 u88 88),(R u124 (R u100 Z2690 100) 124),(R u124 (R u100 Z2690 100) 124)⟩,⟨Z3593,(R (R Z7250 u82 82) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3875,(R Z7408 u88 88),(R Z87 u82 82)⟩,⟨(R u20 Z990 20),(R Z5055 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6371 u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2953 113),(R Z6918 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4158,(R Z7556 u88 88),(R u79 Z344 79)⟩,⟨(R u26 Z1297 26),Z5731,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2318,Z6563,Z2318,Z2318⟩,⟨Z3196,Z7095,Z3196,Z3196⟩⟩,⟨⟨Z586,Z4540,(R Z7705 u104 104),Z586⟩,⟨Z1516,Z6028,Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z6687,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7186 u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4841,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1854 100),Z6163,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2750,(R Z6801 u88 88),Z2750,Z2750⟩,⟨Z3642,(R (R Z7276 u82 82) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3998,(R Z7499 u88 88),(R u100 Z174 100)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5144,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u42 Z2137 42),Z6410,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6977,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z379,Z4326,Z7577,Z379⟩,⟨Z1364,Z5831,Z1364,Z1364⟩,⟨Z2351,Z6595,Z2351,Z2351⟩,⟨Z3217,Z7115,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z656 79),Z4678,Z7754,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6072,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6717 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R (R Z7210 u82 82) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z765 15),Z4890,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1897,(R Z6194 u82 82),Z1897,Z1897⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6831,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3694,(R Z7300 u104 104),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z7346 u104 104),(R u65 Z22 65)⟩,⟨(R u20 Z922 20),(R Z4962 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6223 u82 82),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2866,Z6870,Z2866,Z2866⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4050 u76 76),(R Z7520 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R u20 Z1188 20),Z5463,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u42 Z2158 42),Z6476,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u124 Z3114 124),(R Z7049 u82 82),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z455,Z4448,(R Z7636 u104 104),Z455⟩,⟨(R u26 (R u20 Z1408 20) 26),(R Z5962 u82 82),(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6635 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7153 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z704,(R Z4740 u76 76),Z7841,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6116 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6748 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3510,(R Z7235 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7391,(R u1 Z40 1)⟩,⟨(R u20 Z978 20),(R Z5031 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2025 u104 104),Z6292,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2907 u88 88),Z6898,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4108 u76 76),(R Z7541 u88 88),(R u15 Z305 15)⟩,⟨(R Z1283 u90 90),Z5659,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u42 Z2243 42),Z6539,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3152 127),(R Z7083 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4500,Z7673,(R u15 Z518 15)⟩,⟨Z1496,Z6007,Z1496,Z1496⟩,⟨Z2503,Z6667,Z2503,Z2503⟩,⟨(R u63 Z3266 63),Z7171,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4767,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1789 u36 36),(R Z6144 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2707 49),(R Z6772 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,(R Z7254 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R Z7427 u104 104),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),Z5101,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2090 42),(R (R Z6376 u88 88) u104 104),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z2961,(R Z6946 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z354,Z4170,(R Z7560 u88 88),Z354⟩,⟨(R u26 Z1301 26),Z5742,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2328,Z6568,Z2328,Z2328⟩,⟨Z3200,(R Z7100 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z590,Z4552,(R Z7715 u104 104),Z590⟩,⟨Z1530,(R Z6035 u82 82),Z1530,Z1530⟩,⟨(R u113 Z2535 113),Z6695,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R Z7191 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),Z4851,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1864 100),(R Z6170 u82 82),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2774 u38 38),(R Z6805 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3661,(R Z7280 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4005,(R Z7503 u88 88),(R u1 Z195 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5168,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u42 Z2141 42),Z6428,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3057 127),(R Z7017 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4348,Z7585,(R Z401 u104 104)⟩,⟨Z1376,Z5853,Z1376,Z1376⟩,⟨Z2358,(R Z6603 u104 104),Z2358,Z2358⟩,⟨Z3221,(R Z7121 u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z660 79),Z4690,Z7759,(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6080,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),Z6721,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3434,(R (R Z7214 u82 82) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z786 79),Z4897,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1905 102),(R Z6200 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6835,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3708,(R Z7310 u88 88),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R Z7355 u104 104),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z4985 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1975 102),(R Z6230 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2875,Z6877,Z2875,Z2875⟩⟩,⟨⟨Z275,(R Z4070 u76 76),(R Z7526 u88 88),Z275⟩,⟨Z1192,Z5499,Z1192,Z1192⟩,⟨Z2191,Z6495,Z2191,Z2191⟩,⟨(R u124 Z3118 124),Z7055,(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u26 Z471 26),Z4458,Z7641,(R u26 Z471 26)⟩,⟨Z1447,(R Z5974 u88 88),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6643 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7157 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z714,(R Z4747 u76 76),Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6123,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R Z6753 u82 82),Z2647,Z2647⟩,⟨Z3536,(R Z7240 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R Z7398 u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z982 20),(R Z5042 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2038,(R Z6352 u88 88),Z2038,Z2038⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6904 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4120 u76 76),(R Z7545 u88 88),(R u15 Z320 15)⟩,⟨(R u26 Z1289 26),Z5694,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u100 Z2273 100),Z6547,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3163 127),(R Z7087 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4512,Z7683,(R u79 Z551 79)⟩,⟨(R u26 Z1501 26),Z6015,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2514 49),Z6672,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z7177 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4805,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1799 100),Z6150,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2731 113),Z6777,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3618,(R Z7260 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3951,(R Z7490 u88 88),(R u65 Z126 65)⟩,⟨(R u86 Z1057 86),Z5127,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2122,(R Z6390 u88 88),Z2122,Z2122⟩,⟨(R u42 (R u26 Z2984 26) 42),(R (R Z6952 u88 88) u104 104),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨Z366,Z4178,(R Z7564 u88 88),Z366⟩,⟨(R u26 Z1305 26),Z5747,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2339,Z6579,Z2339,Z2339⟩,⟨Z3209,Z7106,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z620 15),Z4632,Z7722,(R u15 Z620 15)⟩,⟨(R u86 Z1540 86),Z6050,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2541,Z6703,Z2541,Z2541⟩,⟨Z3321,(R (R Z7202 u82 82) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),Z4856,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1868 100),(R (R Z6179 u82 82) u88 88),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6815,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3670,(R Z7285 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4018,(R Z7507 u88 88),(R u1 Z213 1)⟩,⟨Z1153,Z5183,Z1153,Z1153⟩,⟨(R u42 Z2145 42),Z6436,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u124 Z3099 124),(R Z7037 u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4356,Z7604,(R (R Z405 u88 88) u104 104)⟩,⟨Z1389,Z5859,Z1389,Z1389⟩,⟨(R u42 Z2367 42),Z6611,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3225,Z7127,Z3225,Z3225⟩⟩,⟨⟨Z688,Z4698,Z7767,Z688⟩,⟨Z1628,Z6088,Z1628,Z1628⟩,⟨(R u113 Z2575 113),(R Z6731 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R Z7218 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z793 79),(R Z4906 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1917,(R (R Z6207 u82 82) u104 104),Z1917,Z1917⟩,⟨(R u63 Z2826 63),(R Z6841 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3719,(R Z7316 u88 88),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z7331,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4916 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1958 102),(R Z6214 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2846 127),Z6847,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4032,(R Z7512 u88 88),(R u65 Z237 65)⟩,⟨Z1174,Z5191,Z1174,Z1174⟩,⟨(R u42 Z2150 42),Z6455,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u124 Z3107 124),(R Z7042 u82 82),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4422,Z7627,(R u65 Z440 65)⟩,⟨(R u26 Z1395 26),Z5870,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2384,Z6620,Z2384,Z2384⟩,⟨(R u63 Z3233 63),Z7134,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z693,Z4718,(R Z7824 u104 104),Z693⟩,⟨Z1645,Z6100,Z1645,Z1645⟩,⟨(R u49 Z2610 49),Z6737,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,(R Z7226 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,Z7374,(R u65 Z32 65)⟩,⟨(R u20 Z971 20),(R Z5004 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2001,Z6246,Z2001,Z2001⟩,⟨Z2882,Z6883,Z2882,Z2882⟩⟩,⟨⟨(R u86 Z287 86),(R Z4090 u76 76),(R (R Z7532 u88 88) u104 104),(R u86 Z287 86)⟩,⟨Z1235,Z5628,Z1235,Z1235⟩,⟨Z2230,Z6516,Z2230,Z2230⟩,⟨(R u124 Z3123 124),Z7063,(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4472,Z7649,(R (R Z506 u76 76) u90 90)⟩,⟨Z1478,Z5991,Z1478,Z1478⟩,⟨Z2475,(R Z6652 u104 104),Z2475,Z2475⟩,⟨(R u127 Z3258 127),Z7163,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z719,Z4756,Z719,Z719⟩,⟨(R (R Z1735 u36 36) u38 38),Z6131,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2679 100),(R Z6761 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3575,(R Z7245 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R Z7405 u88 88),(R u65 Z66 65)⟩,⟨(R u20 Z987 20),(R Z5050 u76 76),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6364 u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),(R Z6912 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4146,(R (R Z7550 u88 88) u104 104),(R u79 Z340 79)⟩,⟨(R u26 Z1294 26),Z5727,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2300,Z6556,Z2300,Z2300⟩,⟨Z3177,(R Z7092 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z580,Z4532,Z7691,Z580⟩,⟨Z1510,Z6023,Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6683,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),(R Z7183 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4826,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1848 100),Z6156,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2743 113),(R Z6796 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3635,(R (R Z7273 u82 82) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3980,(R Z7496 u88 88),(R u20 Z147 20)⟩,⟨(R u86 Z1112 86),Z5140,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2133 u106 106),Z6404,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3030 63),(R Z6958 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z376,Z4320,(R Z7571 u104 104),Z376⟩,⟨(R u26 Z1311 26),Z5825,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2347,Z6588,Z2347,Z2347⟩,⟨Z3214,Z7112,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z646 79),Z4646,Z7729,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6063,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6712,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R (R Z7207 u82 82) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z762 15),Z4880,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1893 u38 38),(R Z6188 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2792 86),Z6826,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3689,(R Z7290 u82 82),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7338,(R u65 Z19 65)⟩,⟨(R u26 (R u20 Z878 20) 26),(R Z4954 u76 76),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u102 Z1968 102),(R Z6219 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2852 127),(R Z6866 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z4040,(R Z7517 u88 88),Z247⟩,⟨(R Z1180 u88 88),Z5456,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2154 42),(R Z6468 u104 104),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u124 Z3111 124),(R (R Z7046 u82 82) u104 104),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4438,Z7633,(R u65 Z449 65)⟩,⟨(R u20 Z1402 20),Z5956,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2397 u106 106),Z6628,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3238 63),Z7146,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z697,(R Z4733 u76 76),Z7833,Z697⟩,⟨(R Z1656 u88 88),Z6106,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2624 113),Z6743,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,(R Z7232 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,Z7385,(R u1 Z37 1)⟩,⟨(R u20 Z975 20),(R Z5009 u76 76),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2019,Z6280,Z2019,Z2019⟩,⟨Z2886,Z6891,Z2886,Z2886⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4102 u76 76),(R Z7537 u88 88),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1277,Z5646,Z1277,Z1277⟩,⟨Z2240,Z6532,Z2240,Z2240⟩,⟨(R u63 Z3136 63),Z7077,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4494,(R Z7670 u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨Z1490,Z6000,Z1490,Z1490⟩,⟨Z2479,Z6660,Z2479,Z2479⟩,⟨(R u127 Z3262 127),Z7167,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4763,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1786 u36 36),Z6139,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,Z6766,Z2700,Z2700⟩,⟨Z3595,(R Z7251 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R Z7409 u88 88),Z88⟩,⟨(R u20 Z991 20),Z5090,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z2083,(R Z6372 u88 88),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R Z6925 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4160,(R Z7557 u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1298 26),Z5738,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2319,Z6564,Z2319,Z2319⟩,⟨Z3197,Z7096,Z3197,Z3197⟩⟩,⟨⟨Z587,Z4542,Z7707,Z587⟩,⟨(R u26 Z1519 26),Z6030,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2532 113),Z6688,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),(R Z7187 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4845,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1858 100),Z6166,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2753,(R Z6802 u88 88),Z2753,Z2753⟩,⟨Z3644,(R (R Z7277 u82 82) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4000,(R Z7500 u88 88),(R u100 Z180 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5145,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u42 Z2138 42),Z6411,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6979,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z380,Z4328,(R Z7581 u104 104),Z380⟩,⟨Z1366,Z5832,Z1366,Z1366⟩,⟨Z2352,Z6596,Z2352,Z2352⟩,⟨Z3218,Z7116,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z657 79),Z4680,Z7755,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6075 u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z6718,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,(R (R Z7211 u82 82) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),Z4891,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1899 102),(R Z6195 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2796 102),(R Z6832 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3696,(R Z7307 u88 88),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,Z7348,(R u65 Z23 65)⟩,⟨Z943,(R Z4963 u76 76),Z943,Z943⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6224 u82 82),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2871,Z6873,Z2871,Z2871⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4052 u76 76),(R Z7521 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨(R u20 Z1189 20),Z5484,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u42 Z2159 42),Z6480,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u124 Z3115 124),(R Z7050 u82 82),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z459,Z4450,Z7638,Z459⟩,⟨(R u20 Z1411 20),(R Z5963 u82 82),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6636 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7154 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,(R Z4743 u76 76),Z7845,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6118,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,(R Z7237 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,Z7392,(R u1 Z41 1)⟩,⟨(R u20 Z979 20),(R Z5032 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2027 u104 104),(R Z6295 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6900,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4110 u76 76),(R Z7542 u88 88),(R u15 Z308 15)⟩,⟨(R Z1285 u90 90),Z5660,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u42 Z2246 42),Z6540,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3153 127),(R Z7084 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4502,Z7677,(R u15 Z519 15)⟩,⟨Z1497,Z6008,Z1497,Z1497⟩,⟨(R Z2504 u104 104),Z6668,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3267 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4800,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1796 100),Z6146,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2718 49),Z6774,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3615,(R Z7255 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,Z7440,(R u65 Z116 65)⟩,⟨(R u86 Z1051 86),Z5115,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2099,(R Z6379 u88 88),Z2099,Z2099⟩,⟨Z2965,(R Z6947 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z356,Z4172,(R Z7561 u88 88),Z356⟩,⟨(R u26 Z1302 26),Z5743,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2329,Z6571,Z2329,Z2329⟩,⟨Z3201,Z7101,Z3201,Z3201⟩⟩,⟨⟨Z591,Z4626,(R Z7716 u104 104),Z591⟩,⟨(R u86 Z1534 86),(R Z6036 u82 82),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2537 113),Z6696,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R (R Z7195 u82 82) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),Z4853,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z6172 u82 82),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6806,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3663,(R Z7282 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4006,(R Z7504 u88 88),(R u1 Z199 1)⟩,⟨Z1129,Z5169,Z1129,Z1129⟩,⟨(R u42 Z2142 42),Z6430,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3061 127),(R Z7018 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4350,Z7587,(R (R Z402 u88 88) u104 104)⟩,⟨Z1381,Z5854,Z1381,Z1381⟩,⟨(R u42 Z2360 42),(R Z6604 u104 104),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3222,Z7122,Z3222,Z3222⟩⟩,⟨⟨Z669,Z4692,Z7762,Z669⟩,⟨Z1606,Z6083,Z1606,Z1606⟩,⟨(R u113 Z2570 113),Z6726,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3437,(R Z7215 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z787 79),Z4898,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1906 102),(R Z6203 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2806,Z6836,Z2806,Z2806⟩,⟨Z3710,(R (R Z7313 u88 88) u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,Z7356,(R u65 Z27 65)⟩,⟨(R Z965 u84 84),(R Z4987 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6231 u82 82),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2877,Z6878,Z2877,Z2877⟩⟩,⟨⟨(R u86 Z276 86),(R Z4072 u76 76),(R Z7527 u88 88),(R u86 Z276 86)⟩,⟨(R u20 Z1199 20),Z5500,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2209,Z6500,Z2209,Z2209⟩,⟨(R u124 Z3119 124),Z7056,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u42 Z472 42),Z4460,Z7642,(R u42 Z472 42)⟩,⟨Z1452,(R Z5976 u88 88),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6644 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z7158,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z715,(R Z4748 u76 76),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6124,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u20 Z2654 20),(R Z6754 u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3539,(R (R Z7241 u82 82) u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R Z7399 u88 88),(R u1 Z45 1)⟩,⟨(R u20 Z983 20),(R Z5043 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2039,(R Z6354 u88 88),Z2039,Z2039⟩,⟨Z2912,(R Z6905 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z4130,(R (R Z7546 u88 88) u104 104),(R u79 Z328 79)⟩,⟨(R u26 Z1290 26),Z5698,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u124 Z2274 124),Z6548,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3164 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4521,Z7684,(R u79 Z555 79)⟩,⟨Z1503,Z6016,Z1503,Z1503⟩,⟨(R u49 Z2524 49),Z6675,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),(R Z7178 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4807,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1800 100),Z6151,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2732 113),Z6778,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3619,(R Z7262 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3955,(R Z7491 u88 88),(R u65 Z127 65)⟩,⟨(R u86 Z1058 86),Z5132,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2125,(R Z6391 u88 88),Z2125,Z2125⟩,⟨(R u124 Z2992 124),(R Z6954 u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z369,Z4180,(R Z7565 u88 88),Z369⟩,⟨(R u26 Z1306 26),Z5749,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2342,Z6580,Z2342,Z2342⟩,⟨Z3210,Z7107,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z621 15),Z4634,Z7723,(R u15 Z621 15)⟩,⟨(R u86 Z1541 86),Z6052,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2542 49),Z6704,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R (R Z7203 u82 82) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z758,Z4858,Z758,Z758⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z6180 u82 82) u88 88),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u86 Z2783 86),Z6817,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3680,(R Z7286 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4020,(R Z7508 u88 88),(R u65 Z221 65)⟩,⟨Z1154,Z5184,Z1154,Z1154⟩,⟨(R u42 Z2146 42),Z6440,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u124 Z3100 124),(R Z7038 u82 82),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z406,Z4358,(R Z7615 u104 104),Z406⟩,⟨Z1390,Z5861,Z1390,Z1390⟩,⟨(R Z2372 u38 38),Z6612,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3227,(R Z7130 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z689,Z4706,Z7768,Z689⟩,⟨Z1629,Z6091,Z1629,Z1629⟩,⟨(R Z2593 u82 82),Z6732,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3454,(R (R Z7220 u82 82) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z794 79),(R Z4908 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1923,(R (R Z6208 u82 82) u104 104),Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z6842,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3733,(R Z7317 u88 88),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,Z7332,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4917 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1959 102),(R Z6215 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2847 127),(R Z6863 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4034,(R Z7513 u88 88),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),Z5440,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2151 42),Z6456,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u124 Z3108 124),(R Z7043 u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4424,Z7629,(R u65 Z441 65)⟩,⟨(R u26 (R u20 Z1396 20) 26),Z5883,(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨(R u102 Z2388 102),Z6623,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3234 63),Z7136,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z694,Z4720,(R Z7825 u104 104),Z694⟩,⟨(R Z1653 u88 88),(R Z6102 u82 82),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2621 113),Z6738,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3462,(R Z7227 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7379 u104 104),(R u65 Z34 65)⟩,⟨(R u20 Z972 20),(R Z5006 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2002,Z6256,Z2002,Z2002⟩,⟨Z2883,(R Z6884 u82 82),Z2883,Z2883⟩⟩,⟨⟨(R u102 Z288 102),(R Z4092 u76 76),(R Z7534 u88 88),(R u102 Z288 102)⟩,⟨(R u26 Z1236 26),Z5639,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2236,Z6520,Z2236,Z2236⟩,⟨Z3124,Z7065,Z3124,Z3124⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4482,Z7651,(R (R Z507 u76 76) u106 106)⟩,⟨Z1479,Z5995,Z1479,Z1479⟩,⟨Z2476,Z6655,Z2476,Z2476⟩,⟨(R u127 Z3259 127),Z7164,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z721,Z4757,Z721,Z721⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6132,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u124 (R u100 Z2681 100) 124),(R Z6762 u82 82),(R u124 (R u100 Z2681 100) 124),(R u124 (R u100 Z2681 100) 124)⟩,⟨Z3578,(R Z7246 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R Z7406 u88 88),(R u65 Z68 65)⟩,⟨(R u20 Z988 20),(R Z5051 u76 76),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6367 u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),(R Z6914 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4147,(R (R Z7551 u88 88) u104 104),(R u79 Z341 79)⟩,⟨(R u26 Z1295 26),Z5728,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2316,Z6559,Z2316,Z2316⟩,⟨Z3194,(R Z7093 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z581,Z4536,Z7692,Z581⟩,⟨(R u26 Z1512 26),Z6024,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2529 113),Z6684,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7184 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4827,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1852 100),Z6159,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2744 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,(R (R Z7274 u82 82) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3990,(R Z7497 u88 88),(R u20 Z153 20)⟩,⟨(R u86 Z1122 86),Z5142,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2134 u106 106),Z6406,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),Z6960,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z377,Z4322,Z7573,Z377⟩,⟨(R u26 Z1313 26),Z5828,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2348,Z6591,Z2348,Z2348⟩,⟨Z3215,Z7113,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z647 79),Z4648,Z7730,(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6067,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6713,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z763 15),Z4882,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1894 u38 38),(R Z6190 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2793 102),Z6828,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3690,(R Z7291 u82 82),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,Z7340,(R u65 Z20 65)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z4955 u76 76),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u102 Z1969 102),(R Z6220 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2855,(R Z6868 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z258,Z4046,(R Z7518 u88 88),Z258⟩,⟨Z1181,Z5460,Z1181,Z1181⟩,⟨(R u42 Z2155 42),Z6472,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u124 Z3112 124),(R Z7047 u82 82),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4440,Z7634,(R u65 Z450 65)⟩,⟨(R u26 (R u20 Z1405 20) 26),Z5959,(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨Z2401,(R Z6631 u104 104),Z2401,Z2401⟩,⟨(R u63 Z3239 63),Z7147,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z702,(R Z4736 u76 76),Z7836,Z702⟩,⟨(R Z1657 u88 88),Z6108,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2632 113),Z6745,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R Z7233 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,Z7387,(R u1 Z38 1)⟩,⟨(R u20 Z976 20),(R Z5011 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2022,Z6284,Z2022,Z2022⟩,⟨Z2896,(R Z6894 u104 104),Z2896,Z2896⟩⟩,⟨⟨Z300,(R Z4104 u76 76),(R Z7538 u88 88),Z300⟩,⟨Z1280,Z5655,Z1280,Z1280⟩,⟨Z2241,Z6535,Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z7081,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4496,(R Z7671 u104 104),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1494,(R Z6003 u104 104),Z1494,Z1494⟩,⟨(R Z2501 u104 104),Z6663,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3263 127),Z7169,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4764,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1787 u36 36),Z6140,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2701 49),Z6767,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3596,(R Z7252 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7410 u88 88),(R u1 Z92 1)⟩,⟨Z1023,Z5091,Z1023,Z1023⟩,⟨(R u42 Z2084 42),(R (R Z6374 u88 88) u104 104),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2956 113),Z6927,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4166,(R Z7558 u88 88),Z349⟩,⟨(R u26 Z1299 26),Z5739,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2326,Z6566,Z2326,Z2326⟩,⟨Z3198,Z7097,Z3198,Z3198⟩⟩,⟨⟨Z588,Z4544,Z7709,Z588⟩,⟨(R u86 Z1528 86),Z6031,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2533 113),Z6691,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4846,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1859 100),Z6167,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2755,(R Z6803 u88 88),Z2755,Z2755⟩,⟨Z3645,(R Z7278 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4002,(R Z7501 u88 88),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5147,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u42 Z2139 42),Z6412,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6985 u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z390,Z4338,Z7583,Z390⟩,⟨Z1369,Z5834,Z1369,Z1369⟩,⟨(R u42 Z2354 42),Z6599,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3219,Z7117,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z658 79),Z4682,Z7756,(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6076 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6719,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3399,(R (R Z7212 u82 82) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z767 15),Z4894,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1900 102),(R Z6196 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u86 Z2797 86),Z6833,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3697,(R Z7308 u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,Z7349,(R u65 Z24 65)⟩,⟨Z960,(R Z4965 u76 76),Z960,Z960⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6227 u82 82),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2872,Z6874,Z2872,Z2872⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4062 u76 76),(R (R Z7524 u88 88) u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1190,Z5495,Z1190,Z1190⟩,⟨(R u42 Z2162 42),Z6484,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u124 Z3116 124),(R Z7052 u82 82),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u42 Z463 42),Z4454,Z7639,(R u42 Z463 42)⟩,⟨(R u124 Z1427 124),(R Z5964 u82 82),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6639 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7155 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z709,(R Z4745 u76 76),Z7846,Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6120,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6751 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R Z7238 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,Z7395,(R u1 Z42 1)⟩,⟨(R u20 Z980 20),(R Z5033 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2028 u104 104),Z6307,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6901 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4112 u76 76),(R Z7543 u88 88),(R u15 Z309 15)⟩,⟨(R Z1286 u90 90),Z5662,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2249,(R Z6543 u104 104),Z2249,Z2249⟩,⟨(R u127 Z3154 127),(R Z7085 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4504,Z7681,(R u15 Z531 15)⟩,⟨Z1499,Z6011,Z1499,Z1499⟩,⟨(R Z2505 u104 104),Z6670,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3268 63),(R Z7175 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4801,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1797 100),Z6147,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2719 49),Z6775,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,(R Z7256 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,Z7485,(R u65 Z117 65)⟩,⟨(R u86 Z1052 86),Z5116,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2109,(R Z6383 u88 88),Z2109,Z2109⟩,⟨(R u42 Z2971 42),(R Z6948 u88 88),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨Z359,Z4174,(R Z7562 u88 88),Z359⟩,⟨(R u26 Z1303 26),Z5744,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2331,(R Z6575 u104 104),Z2331,Z2331⟩,⟨Z3203,Z7102,Z3203,Z3203⟩⟩,⟨⟨Z618,Z4628,(R Z7717 u104 104),Z618⟩,⟨(R u86 Z1535 86),(R Z6047 u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2538 113),Z6699,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,(R Z7197 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),Z4854,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6176 u82 82),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6807,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3665,(R Z7283 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4007,(R (R Z7505 u88 88) u104 104),(R u1 Z200 1)⟩,⟨Z1130,Z5178,Z1130,Z1130⟩,⟨(R u42 Z2143 42),Z6432,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3062 127),(R Z7020 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4352,Z7592,(R (R Z403 u88 88) u104 104)⟩,⟨Z1382,Z5856,Z1382,Z1382⟩,⟨(R u42 Z2361 42),Z6607,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3223,Z7123,Z3223,Z3223⟩⟩,⟨⟨Z671,Z4694,Z7765,Z671⟩,⟨Z1617,Z6084,Z1617,Z1617⟩,⟨(R u113 Z2572 113),Z6728,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3439,(R Z7216 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z788 79),Z4900,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1907 102),(R Z6204 u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2814 63),Z6837,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3716,(R Z7314 u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,Z7357,(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z4988 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z6232 u82 82),Z1977,Z1977⟩,⟨Z2878,Z6880,Z2878,Z2878⟩⟩,⟨⟨(R u102 Z282 102),(R Z4076 u76 76),(R Z7528 u88 88),(R u102 Z282 102)⟩,⟨(R u20 Z1200 20),Z5503,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2211,Z6503,Z2211,Z2211⟩,⟨(R u124 Z3120 124),Z7058,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u42 Z474 42),Z4466,(R Z7645 u104 104),(R u42 Z474 42)⟩,⟨Z1468,Z5980,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6647 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z7159,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z716,(R Z4750 u76 76),Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6126,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2660 20),(R (R Z6757 u82 82) u104 104),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3540,(R Z7242 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R Z7400 u88 88),(R u65 Z62 65)⟩,⟨(R u20 Z984 20),(R Z5044 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2040,(R Z6356 u88 88),Z2040,Z2040⟩,⟨(R u49 Z2932 49),(R Z6906 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4138,(R (R Z7547 u88 88) u104 104),(R u79 Z331 79)⟩,⟨(R u26 Z1291 26),Z5704,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6551,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u127 Z3165 127),(R Z7089 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4522,Z7685,(R u79 Z556 79)⟩,⟨Z1504,Z6018,Z1504,Z1504⟩,⟨(R u113 Z2525 113),Z6676,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7180 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4809,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z6152,Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R Z6793 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3620,(R Z7264 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3974 u76 76),(R Z7492 u88 88),(R u65 Z128 65)⟩,⟨Z1075,Z5134,Z1075,Z1075⟩,⟨Z2128,(R Z6395 u88 88),Z2128,Z2128⟩,⟨(R u124 Z3002 124),(R Z6955 u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z372,Z4186,(R Z7566 u88 88),Z372⟩,⟨(R u26 Z1307 26),Z5751,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2343,Z6583,Z2343,Z2343⟩,⟨Z3211,Z7108,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z622 15),Z4636,Z7725,(R u15 Z622 15)⟩,⟨Z1542,Z6055,Z1542,Z1542⟩,⟨(R u49 Z2543 49),Z6707,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R (R Z7204 u82 82) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z759 15),Z4877,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6182 u82 82),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u102 Z2787 102),Z6818,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3684,(R Z7287 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4026,(R Z7509 u88 88),(R u65 Z225 65)⟩,⟨Z1167,Z5186,Z1167,Z1167⟩,⟨(R u42 Z2147 42),Z6446,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u124 Z3101 124),(R (R Z7039 u82 82) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4360,(R Z7617 u104 104),(R u1 Z426 1)⟩,⟨Z1392,Z5863,Z1392,Z1392⟩,⟨(R u102 Z2376 102),Z6615,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3228,Z7131,Z3228,Z3228⟩⟩,⟨⟨Z690,Z4708,Z7770,Z690⟩,⟨Z1630,Z6092,Z1630,Z1630⟩,⟨(R u49 Z2597 49),(R Z6734 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,(R Z7222 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R Z810 u76 76),(R Z4909 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1955 102),(R Z6210 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2837 127),Z6843,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3735,(R Z7318 u88 88),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33615 ok33615)
