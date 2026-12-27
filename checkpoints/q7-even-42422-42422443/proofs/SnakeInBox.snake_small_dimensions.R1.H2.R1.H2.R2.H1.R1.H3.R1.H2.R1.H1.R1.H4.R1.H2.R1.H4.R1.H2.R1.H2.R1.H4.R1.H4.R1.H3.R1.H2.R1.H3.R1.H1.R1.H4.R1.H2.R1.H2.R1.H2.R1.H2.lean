import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s26917 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131953073610798) (lf 90117) (lf 90117)) (node (lf 57728185999397) (lf 1135019268766662714) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634004080183119200394) (lf 6936741458422261956616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528306077785) (lf 8560181070686570725444) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11476787339) (lf 131955758227542) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 972882532000006152) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 7969822179145682452492) (lf 1794139) (lf 1794139)) (lf 1153060609606779068)) (node (node (lf 1761431) (lf 1135043455203901560) (lf 1761431) (lf 1761431)) (node (lf 12953526453) (lf 1098983323579875366) (lf 12953526453) (lf 12953526453)) (node (lf 8929278100447367282850) (lf 765703203366191142) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162411)) (node (node (lf 221207) (lf 105558753935400) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 1004421477447696454) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175194287) (lf 8560172053591711318066) (lf 16175194287) (lf 16175194287)) (lf 3539321))) (node (node (node (lf 1597575) (lf 864791194952532022) (lf 1597575) (lf 1597575)) (node (lf 102816082649227) (lf 16107815116) (lf 102816082649227) (lf 102816082649227)) (node (lf 999912930287337614) (lf 7748461248061741924360) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303956283577) (lf 9003002007648207601732) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86321394720901) (lf 85771571331100) (lf 86321394720901) (lf 86321394720901)) (node (lf 12685058227) (lf 882810539720867852) (lf 12685058227) (lf 12685058227)) (node (lf 9224371956382669815962) (lf 828755793682972708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023647)) (node (node (lf 1777801) (lf 810733700471226396) (lf 1777801) (lf 1777801)) (node (lf 138001260109995) (lf 1004410480989077554) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274567) (lf 828753598149492774) (lf 7047274567) (lf 7047274567)) (lf 3506491)) (node (node (lf 1826959) (lf 1135026961187029032) (lf 1826959) (lf 1826959)) (node (lf 1728707) (lf 1044957723190165586) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 7748515317645549535288) (lf 16846332147) (lf 16846332147)) (lf 10939924520))) (node (node (node (lf 1155205) (lf 131953878917178) (lf 1155205) (lf 1155205)) (node (lf 96218744414351) (lf 131955758317654) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 7748515291257270468616) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332411) (lf 8560262143176444936274) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892968591) (lf 1116991673299042356) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855654) (lf 122608163455012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553297944780) (lf 1098979471933243428) (lf 138553297944780) (lf 138553297944780)) (lf 17249018097)) (node (node (lf 12550627475) (lf 112160655704092) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 972882535221231672) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121032745) (lf 8560280133385698639910) (lf 8121032745) (lf 8121032745)) (lf 3424597)) (node (node (lf 1368227) (lf 918839889179967540) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 1099005865245966440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 112434528969722038816768052) (lf 9002956965054864048184) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 138549405024380))) (node (node (node (lf 7305658333200028598407) (lf 13691805780) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439284424723) (lf 860278797419986952) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061571270) (lf 8560262102494514708488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727329366109)) (node (node (lf 12013723795) (lf 16107798672) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 860280998456541222) (lf 31339772813353) (lf 31339772813353)) (node (lf 942115) (lf 990907372917112868) (lf 942115) (lf 942115)) (lf 3293453)) (node (node (lf 14832345243) (lf 98961684070440) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472861) (lf 891820491177246788) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181262891) (lf 8560181056392919564330) (lf 7181262891) (lf 7181262891)) (lf 3342691)) (node (node (lf 88859811084653856798556166) (lf 918836590779252790) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7046995977) (lf 972852292208590856) (lf 7046995977) (lf 7046995977)) (node (lf 2023543) (lf 8560181066288524214332) (lf 2023543) (lf 2023543)) (lf 1116982328255512604)))) (node (node (node (node (lf 155655) (lf 864790095440904244) (lf 155655) (lf 155655)) (node (lf 32438747488267) (lf 9298276008120105762874) (lf 32438747488267) (lf 32438747488267)) (node (lf 112713566560397) (lf 8560054936911655288840) (lf 112713566560397) (lf 112713566560397)) (node (lf 113643749955258445950943288) (lf 7969903274725300846660) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13624500363) (lf 1135026963804553306) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864371) (lf 1044957718224109576) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 7969876222341210996748) (lf 121510733439179) (lf 121510733439179)) (lf 1007735)) (node (node (lf 14429642887) (lf 864776894657396764) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 1004406082405629994) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 7231925408891845099558) (lf 7047258181) (lf 7047258181)) (lf 3162419)) (node (node (lf 1319063) (lf 1135012667535654952) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705568800) (lf 122608834936902) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911023) (lf 8560262125584258891826) (lf 16040911023) (lf 16040911023)) (lf 3391869))) (node (node (node (lf 1335443) (lf 981884785264377910) (lf 1335443) (lf 1335443)) (node (lf 12684976269) (lf 138552156323924) (lf 12684976269) (lf 12684976269)) (node (lf 1728595) (lf 828737105475076104) (lf 1728595) (lf 1728595)) (node (lf 141303956185305) (lf 7748542346939895201862) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 13758505101) (lf 98965710602280) (lf 13758505101) (lf 13758505101)) (node (lf 134702859493557) (lf 1004421473555382284) (lf 134702859493557) (lf 134702859493557)) (node (lf 6241869853) (lf 846774590507466788) (lf 6241869853) (lf 6241869853)) (lf 1827007)) (node (node (lf 14564139169) (lf 927841589265874972) (lf 14564139169) (lf 14564139169)) (node (lf 9224227824150620029082) (lf 1004421476105519154) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6912794663) (lf 8117414160427787976742) (lf 6912794663) (lf 6912794663)) (lf 3408193)) (node (node (lf 270365) (lf 6862999539014284247086) (lf 270365) (lf 270365)) (node (lf 125358017388738) (lf 990910678095855704) (lf 125358017388738) (lf 125358017388738)) (node (lf 16577880243) (lf 882806689282687032) (lf 16577880243) (lf 16577880243)) (lf 98966986424372))) (node (node (node (lf 2617319431) (lf 1135014320964337722) (lf 2617319431) (lf 2617319431)) (node (lf 1433745) (lf 1117010363385823316) (lf 1433745) (lf 1433745)) (node (lf 64327403610181) (lf 882780301003620360) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599003) (lf 9003056058540317540434) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731940489) (lf 1116992772810670134) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 122609103093796) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553297830044) (lf 1044938474622779428) (lf 138553297830044) (lf 138553297830044)) (lf 3162371)) (node (node (lf 14698373275) (lf 131955221037084) (lf 14698373275) (lf 14698373275)) (node (lf 12953559227) (lf 1098983324787834936) (lf 12953559227) (lf 12953559227)) (node (lf 1117024664621465828) (lf 9003056034351061729318) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359067)) (node (node (lf 10773132748219717271556) (lf 981896881033134132) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4765294601) (lf 6124949611188743929864) (lf 4765294601) (lf 4765294601)) (node (lf 136905641320629) (lf 9002983986652628320312) (lf 136905641320629) (lf 136905641320629)) (lf 864780749122306076))) (node (node (node (lf 9731907717) (lf 138552156643452) (lf 9731907717) (lf 9731907717)) (node (lf 92487031301390908245950482) (lf 860285394489851912) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 9003001974662858768392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658288700)) (node (node (lf 14161436819) (lf 119860593033306) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136297) (lf 860290894061338662) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990885) (lf 1044956066809085988) (lf 1990885) (lf 1990885)) (lf 3490077)) (node (node (lf 12684894365) (lf 837769590141796392) (lf 12684894365) (lf 12684894365)) (node (lf 9298023808194401697948) (lf 945863686705791044) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16846250155) (lf 7305739413381651562546) (lf 16846250155) (lf 16846250155)) (lf 3244397)) (node (node (lf 819750800901554310) (lf 9297996782744185028662) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047159817) (lf 1098953083654012936) (lf 7047159817) (lf 7047159817)) (node (lf 7986667575) (lf 9002956967253887303740) (lf 7986667575) (lf 7986667575)) (lf 100066497314856)))) (node (node (node (node (lf 1106053) (lf 107214463991860) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 131955221332032) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 990904631520952460) (lf 7305712368694143107080) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 113643749955257345633878072) (lf 8117513256112264724548) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 147335430619140) (lf 138554572824700) (lf 147335430619140) (lf 147335430619140)) (node (lf 33538930286629) (lf 1099000913752653832) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733373595) (lf 846767993437601828) (lf 121510733373595) (lf 121510733373595)) (lf 2105583)) (node (node (lf 1777815) (lf 131951864643612) (lf 1777815) (lf 1777815)) (node (lf 67623924883483) (lf 972882534281707562) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315693605) (lf 801732000385220646) (lf 7315693605) (lf 7315693605)) (lf 3375413)) (node (node (lf 1269911) (lf 136353133035560) (lf 1269911) (lf 1269911)) (node (lf 9445602264933595545760) (lf 1004421477716131914) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17248952553) (lf 7231970454783723536440) (lf 17248952553) (lf 17248952553)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 1135007172595253302) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 136355549642872) (lf 25841409253391) (lf 25841409253391)) (node (lf 981902380672499858) (lf 7453331357280361742344) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445854497302812360888) (lf 8560262136579375169606) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7526974222789667537028) (lf 13825605672) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 122606686879780) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 1098976173398310948) (lf 8389369941) (lf 8389369941)) (lf 1056893)) (node (node (lf 3959660571) (lf 837755298235498524) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026805) (lf 860290895269298232) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638257831) (lf 7305793449980110340134) (lf 15638257831) (lf 15638257831)) (lf 3547567)) (node (node (lf 1319057) (lf 6863008549512073887796) (lf 1319057) (lf 1319057)) (node (lf 1026932878448541828) (lf 118760074477656) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007157) (lf 8117459206319666413624) (lf 2007157) (lf 2007157)) (lf 107214867136570))) (node (node (node (lf 10134560903) (lf 105564055699520) (lf 10134560903) (lf 10134560903)) (node (lf 1974465) (lf 1135043453861691476) (lf 1974465) (lf 1974465)) (node (lf 12618104419557713788950) (lf 8117459179931387346952) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16846250203) (lf 9003056064037875679324) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422740499) (lf 112163072114752) (lf 3422740499) (lf 3422740499)) (node (lf 135801968418983) (lf 122610042732580) (lf 135801968418983) (lf 135801968418983)) (node (lf 761945) (lf 972885277557686308) (lf 761945) (lf 761945)) (lf 3252619)) (node (node (lf 10478020867438799962124) (lf 9298140883638609985564) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12685107357) (lf 1004411581171810364) (lf 12685107357) (lf 12685107357)) (node (lf 136355549880550) (lf 7969822195638356869162) (lf 136355549880550) (lf 136355549880550)) (lf 3318163)) (node (node (lf 10773348927598900822020) (lf 981897980544761908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047159879) (lf 8559919828922833928200) (lf 7047159879) (lf 7047159879)) (node (lf 136905641205941) (lf 9003056044246666379320) (lf 136905641205941) (lf 136905641205941)) (lf 113262785167388))) (node (node (node (lf 2885787659) (lf 136353267867768) (lf 2885787659) (lf 2885787659)) (node (lf 133602945179827) (lf 860290892048072712) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120901719) (lf 828739301008506892) (lf 8120901719) (lf 8120901719)) (lf 139105067049149)) (node (node (lf 1482909) (lf 117657408553044) (lf 1482909) (lf 1482909)) (node (lf 66524816023593) (lf 1004413778718703654) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 134148204101668) (lf 1990887) (lf 1990887)) (lf 3178789)) (node (node (lf 12684861581) (lf 131953609588776) (lf 12684861581) (lf 12684861581)) (node (lf 516151) (lf 1044942878508122180) (lf 516151) (lf 516151)) (node (lf 200118431989860) (lf 7231970451485188653106) (lf 200118431989860) (lf 200118431989860)) (lf 3285391)) (node (node (lf 8486322024707295297670) (lf 1117004869988712502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 7231871349203642138632) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130743) (lf 8560280145480326545468) (lf 16712130743) (lf 16712130743)) (lf 13826023464)))) (node (node (node (node (lf 1597573) (lf 1135006073083625524) (lf 1597573) (lf 1597573)) (node (lf 15772016811) (lf 1135012667535818816) (lf 15772016811) (lf 15772016811)) (node (lf 120960037978252) (lf 6936804508817045258248) (lf 120960037978252) (lf 120960037978252)) (node (lf 136905775456473) (lf 8560262135479863541828) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86321394720907) (lf 819740903752515612) (lf 86321394720907) (lf 86321394720907)) (node (lf 11363716799950966136882) (lf 1004393985764278284) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9224371956933029675210) (lf 990883183660941348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056431)) (node (node (lf 1319049) (lf 6715425576528734748700) (lf 1319049) (lf 1319049)) (node (lf 103916399648923) (lf 860288695843356722) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443580645) (lf 7305739406784581795878) (lf 16443580645) (lf 16443580645)) (lf 3506487)) (node (node (lf 1237135) (lf 16106815528) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 972892981051457618) (lf 680003) (lf 680003)) (node (lf 7852679219) (lf 8560136028093227171896) (lf 7852679219) (lf 7852679219)) (lf 89620667195420))) (node (node (node (lf 4630814725) (lf 113262181244986) (lf 4630814725) (lf 4630814725)) (node (lf 11745452175) (lf 119860592590932) (lf 11745452175) (lf 11745452175)) (node (lf 51133264076883) (lf 8560136001704948105224) (lf 51133264076883) (lf 51133264076883)) (node (lf 9445854496202495295672) (lf 9003056051943247773766) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11745222795) (lf 864790094165835828) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 122607492284452) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103053766861) (lf 972878680487821348) (lf 139103053766861) (lf 139103053766861)) (lf 1056833)) (node (node (lf 10537361555) (lf 918839887569354780) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 1004411580903374904) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781927) (lf 9002893904764476096550) (lf 16577781927) (lf 16577781927)) (lf 3342661)) (node (node (lf 303139) (lf 9297978767246163886132) (lf 303139) (lf 303139)) (node (lf 1035945575865442498) (lf 1044956072647655516) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528305913909) (lf 909828287046959160) (lf 66528305913909) (lf 66528305913909)) (lf 13087408212))) (node (node (node (lf 13355835527) (lf 1116998271643877440) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 860264503768612872) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 7969939270536971042824) (lf 135804250415303) (lf 135804250415303)) (lf 2072701)) (node (node (lf 1237139) (lf 1135012668878323776) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651826838) (lf 12818677796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 1098986069003108388) (lf 876647) (lf 876647)) (lf 3350935)) (node (node (lf 10478164998020038606860) (lf 837768490630152232) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115557138589) (lf 1004421476776607804) (lf 106115557138589) (lf 106115557138589)) (node (lf 8255283307) (lf 8560136020396645777450) (lf 8255283307) (lf 8255283307)) (lf 3490145)) (node (node (lf 56628003282983) (lf 9298122882434240004148) (lf 56628003282983) (lf 56628003282983)) (node (lf 860229) (lf 828737101985251336) (lf 860229) (lf 860229)) (node (lf 1135043461982863540) (lf 8117450201319434911804) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 981874339434151964))) (node (node (node (lf 9597722763) (lf 119857706909780) (lf 9597722763) (lf 9597722763)) (node (lf 6863008549520194945170) (lf 891817738707189768) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120901717) (lf 9002758782482003574796) (lf 8120901717) (lf 8120901717)) (lf 139104664395965)) (node (node (lf 5838921751) (lf 1117012564019970138) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297269) (lf 1004423674323501094) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925315) (lf 7231889380094826070054) (lf 1925315) (lf 1925315)) (lf 3309861)) (node (node (lf 8117414157133615939724) (lf 102260219002920) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564855) (lf 1098986074036666436) (lf 1564855) (lf 1564855)) (node (lf 7449927727) (lf 846774593728774194) (lf 7449927727) (lf 7449927727)) (lf 3342709)) (node (node (lf 31338833174537) (lf 918839889582620730) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410282221707) (lf 8560036922513145774088) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781943) (lf 9003056046445689634876) (lf 16577781943) (lf 16577781943)) (lf 16107462696))))) (node (node (node (node (node (lf 155653) (lf 131954482987054) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 981886979388637242) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058123378647646346) (lf 7231889363602151653384) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528306077753) (lf 891820485607211076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624270987) (lf 1135024764781297750) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 1004421473286946824) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 9002839847275296391180) (lf 51133398278219) (lf 51133398278219)) (lf 1139548161054572732)) (node (node (lf 12282159251) (lf 810733698323644444) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 1099000915765919782) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 9002776811174164250662) (lf 1876069) (lf 1876069)) (lf 3244331)) (node (node (lf 221199) (lf 981890277923356712) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 1004423676470984774) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943823) (lf 9002893911361545863218) (lf 16040943823) (lf 16040943823)) (lf 3187075))) (node (node (node (lf 1204363) (lf 112163273752630) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 119860458373204) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 7969822176946659196936) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641238745) (lf 1044942872938086468) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9731940485) (lf 981870490338148380) (lf 9731940485) (lf 9731940485)) (node (lf 134702859460787) (lf 1004410478438940684) (lf 134702859460787) (lf 134702859460787)) (node (lf 1810525) (lf 846770192460890148) (lf 1810525) (lf 1810525)) (lf 2023615)) (node (node (lf 1777849) (lf 9297969746852769595420) (lf 1777849) (lf 1777849)) (node (lf 138001260109979) (lf 1004411580500721714) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274535) (lf 9002839861568947552294) (lf 7047274535) (lf 7047274535)) (lf 3277117)) (node (node (lf 8191210140627507527822) (lf 136355548954664) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613893) (lf 122609640243282) (lf 1613893) (lf 1613893)) (node (lf 16443662547) (lf 7969876246530466807864) (lf 16443662547) (lf 16443662547)) (lf 13087408168))) (node (node (node (lf 13221601413) (lf 131954483085370) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 1117010369157464150) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 7969876220142187741192) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255135803) (lf 9002984000946279481426) (lf 8255135803) (lf 8255135803))) (node (node (lf 7600842263877932630150) (lf 1135006071808557108) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 107764957872164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510666272924) (lf 882808885621522468) (lf 121510666272924) (lf 121510666272924)) (lf 17249018049)) (node (node (lf 14698111123) (lf 981896879422521372) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810909) (lf 1004421476508172344) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196222757368004648) (lf 990883184735125542) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3408215)) (node (node (lf 1400995) (lf 864790090139303988) (lf 1400995) (lf 1400995)) (node (lf 581701) (lf 1099005867393450088) (lf 581701) (lf 581701)) (node (lf 112434676543674628493180980) (lf 8117540271112959230008) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 89620666974236))) (node (node (node (lf 1122313) (lf 117661435977814) (lf 1122313) (lf 1122313)) (node (lf 63225878437907) (lf 1004393985495842824) (lf 63225878437907) (lf 63225878437907)) (node (lf 8191327264458147414166) (lf 972852293551194120) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 68727329366077)) (node (node (lf 14161207443) (lf 138552156487804) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 860285396503117862) (lf 66524279136309) (lf 66524279136309)) (node (lf 106994141370981130044981282) (lf 1098993765584617508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326221)) (node (node (lf 121506572230797) (lf 963869282075574312) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058205) (lf 1004411581708681284) (lf 12685058205) (lf 12685058205)) (node (lf 16040943819) (lf 9003001993354556440618) (lf 16040943819) (lf 16040943819)) (lf 3211625)) (node (node (lf 88859811120682653817520134) (lf 837769591886659638) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 860249) (lf 990866690986508296) (lf 860249) (lf 860249)) (node (lf 8121147479) (lf 8117477222917199183932) (lf 8121147479) (lf 8121147479)) (lf 1134996726765027356)))) (node (node (node (node (lf 155659) (lf 112163273736244) (lf 155659) (lf 155659)) (node (lf 58827831894059) (lf 131955087114304) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793849485) (lf 6789203534629336137736) (lf 121509793849485) (lf 121509793849485)) (node (lf 113643749955258445950812216) (lf 8117477227315245695044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7453250302387237781643) (lf 1135026965952036954) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661834789) (lf 105012488142856) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139091) (lf 765703198936973348) (lf 138003542139091) (lf 138003542139091)) (lf 14093889000144529899582)) (node (node (lf 14429905047) (lf 112160655343644) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487979) (lf 882810541734133802) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258149) (lf 7453286337776762372134) (lf 7047258149) (lf 7047258149)) (lf 3227955)) (node (node (lf 1319055) (lf 13826097192) (lf 1319055) (lf 1319055)) (node (lf 12953559225) (lf 1099000917913403462) (lf 12953559225) (lf 12953559225)) (node (lf 16040714415) (lf 9002983983354093436978) (lf 16040714415) (lf 16040714415)) (lf 3416479))) (node (node (node (lf 1597587) (lf 131953610481718) (lf 1597587) (lf 1597587)) (node (lf 1548429) (lf 131955758301270) (lf 1548429) (lf 1548429)) (node (lf 50033618231379) (lf 9002839845076273135624) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303956185273) (lf 9002920943954426413126) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537246853) (lf 100065222246440) (lf 10537246853) (lf 10537246853)) (node (lf 16443187381) (lf 1004423672578670604) (lf 16443187381) (lf 16443187381)) (node (lf 68725718605909) (lf 882803388063301668) (lf 68725718605909) (lf 68725718605909)) (lf 9445859000902036996286)) (node (node (lf 14564139145) (lf 819740899725983772) (lf 14564139145) (lf 14564139145)) (node (lf 9224227824150619963546) (lf 1004423675128807474) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040927463) (lf 8560136018197622521894) (lf 16040927463) (lf 16040927463)) (lf 3440961)) (node (node (lf 532513) (lf 9297969756748374245422) (lf 532513) (lf 532513)) (node (lf 112163408068740) (lf 1004423677678944344) (lf 112163408068740) (lf 112163408068740)) (node (lf 16846315731) (lf 9002893914660080746552) (lf 16846315731) (lf 16846315731)) (lf 100066498052150))) (node (node (node (lf 4764803079) (lf 112163072270400) (lf 4764803079) (lf 4764803079)) (node (lf 1974447) (lf 1135024762163740756) (lf 1974447) (lf 1974447)) (node (lf 64327672045637) (lf 9002893888271801679880) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 8560280160873489334360) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805715085) (lf 864793392700719162) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669491) (lf 115461539381284) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 1098981670956531748) (lf 1827035) (lf 1827035)) (lf 3187075)) (node (node (lf 8043618171440365453450) (lf 963856087936303132) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 1099000916973879352) (lf 106115557187741) (lf 106115557187741)) (node (lf 1117024664621465828) (lf 1098969576329019430) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391835)) (node (node (lf 10773348927599102173218) (lf 1135019268364009524) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 729159) (lf 6789032397843495747592) (lf 729159) (lf 729159)) (node (lf 139104664576181) (lf 8560280143281303289912) (lf 139104664576181) (lf 139104664576181)) (lf 112161126055964))) (node (node (node (lf 79174032212100) (lf 13826023508) (lf 79174032212100) (lf 79174032212100)) (node (lf 92487031319405306755432466) (lf 1004400582565707784) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777753) (lf 1044909887589253128) (lf 1777753) (lf 1777753)) (lf 114852675792889672121417788)) (node (node (lf 1286291) (lf 16107815056) (lf 1286291) (lf 1286291)) (node (lf 35737953542185) (lf 882810541465698342) (lf 35737953542185) (lf 35737953542185)) (node (lf 1876163) (lf 1098999263142838308) (lf 1876163) (lf 1876163)) (lf 3522845)) (node (node (lf 14832378013) (lf 864791188308672552) (lf 14832378013) (lf 14832378013)) (node (lf 1564735) (lf 1004418178778546244) (lf 1564735) (lf 1564735)) (node (lf 15772246187) (lf 7969822200036403380274) (lf 15772246187) (lf 15772246187)) (lf 3260781)) (node (node (lf 1035927981531652258) (lf 918839889314185270) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 6272640657369000624136) (lf 1663051) (lf 1663051)) (node (lf 16712130803) (lf 8117540273311982485564) (lf 16712130803) (lf 16712130803)) (lf 102265520603176)))) (node (node (node (node (lf 1138821) (lf 963869287243235380) (lf 1138821) (lf 1138821)) (node (lf 10994736881380117200906) (lf 963875879145603136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 112713499443340) (lf 7969795155348894924808) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905775554793) (lf 8560235113882099269700) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 147336437276682) (lf 1135043458626453624) (lf 147336437276682) (lf 147336437276682)) (node (lf 64325524332597) (lf 105012755988492) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139035) (lf 882796790993436708) (lf 138003542139035) (lf 138003542139035)) (lf 2105567)) (node (node (lf 12416376969) (lf 1116978477548240924) (lf 12416376969) (lf 12416376969)) (node (lf 94905178124558541550665754) (lf 1004423674591936554) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 9002812839971183280166) (lf 7852564549) (lf 7852564549)) (lf 3424565)) (node (node (lf 1269903) (lf 138552156323880) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 1004423676739420234) (lf 565315) (lf 565315)) (node (lf 140753663541480) (lf 7305757431078695960632) (lf 140753663541480) (lf 140753663541480)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 864793393975787578) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 138554572898428) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 7748479262460251439112) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9445854497302812229816) (lf 9002983994349209714758) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9731956875) (lf 16107307048) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 105014769303588) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820701) (lf 846777889042399268) (lf 6241820701) (lf 6241820701)) (lf 8658067521)) (node (node (lf 6107144219) (lf 1080966175619760156) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 1004406083345154104) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911047) (lf 7969876236634862157862) (lf 16040911047) (lf 16040911047)) (lf 3178821)) (node (node (lf 1581217) (lf 7084369478396991160372) (lf 1581217) (lf 1581217)) (node (lf 1630279) (lf 122610042896472) (lf 1630279) (lf 1630279)) (node (lf 66528306159669) (lf 8560181064089500958776) (lf 66528306159669) (lf 66528306159669)) (lf 105564056191040))) (node (node (node (lf 11208302727) (lf 963875884313002048) (lf 11208302727) (lf 11208302727)) (node (lf 1974417) (lf 9298140915524447191126) (lf 1974417) (lf 1974417)) (node (lf 12618104419557713690646) (lf 8560181037701221892104) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 16846250171)) (node (node (lf 3422773267) (lf 113262583742528) (lf 3422773267) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 120959097602084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585337443753328672) (lf 990899676335603748) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3285391)) (node (node (lf 10478164982626875817996) (lf 1135039057962696732) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16980091067) (lf 1004413780195098684) (lf 16980091067) (lf 16980091067)) (node (lf 136355549880548) (lf 8560118005998136262698) (lf 136355549880548) (lf 136355549880548)) (lf 3375457)) (node (node (lf 1368103) (lf 131955221233716) (lf 1368103) (lf 1368103)) (node (lf 5973270537) (lf 747672307484622856) (lf 5973270537) (lf 5973270537)) (node (lf 139104664461493) (lf 1098979471933669432) (lf 139104664461493) (lf 139104664461493)) (lf 89620667334684))) (node (node (node (lf 5033271307) (lf 138552290861180) (lf 5033271307) (lf 5033271307)) (node (lf 102816485367955) (lf 1004406080123928584) (lf 102816485367955) (lf 102816485367955)) (node (lf 8120901719) (lf 1044912086343516172) (lf 8120901719) (lf 8120901719)) (lf 141304224719069)) (node (node (lf 1482885) (lf 119856431841364) (lf 1482885) (lf 1482885)) (node (lf 11511056563710617616424) (lf 945860936248999974) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1892547) (lf 6567806593440074252326) (lf 1892547) (lf 1892547)) (lf 3195173)) (node (node (lf 14832345229) (lf 1116992771199516712) (lf 14832345229) (lf 14832345229)) (node (lf 516143) (lf 1044957722250641476) (lf 516143) (lf 516143)) (node (lf 200119438647402) (lf 7969840214434912895026) (lf 200119438647402) (lf 200119438647402)) (lf 3178869)) (node (node (lf 31338833174565) (lf 981884780365381686) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206509478091) (lf 7305658325498614562824) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880279) (lf 990895279363031100) (lf 16577880279) (lf 16577880279)) (lf 10939433000)))) (node (node (node (node (lf 1138823) (lf 1135006070465912884) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 9150548936441364922432) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717255) (lf 7231952413996934955016) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775456441) (lf 972885278900027460) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731940491) (lf 837755302262030364) (lf 9731940491) (lf 9731940491)) (node (lf 103916265447603) (lf 1004400582834143244) (lf 103916265447603) (lf 103916265447603)) (node (lf 8191345281055680184474) (lf 1044926379994693668) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056415)) (node (node (lf 1515681) (lf 6862999529118679597084) (lf 1515681) (lf 1515681)) (node (lf 138001394393267) (lf 1004403883919212594) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638241477) (lf 7969822193439333613606) (lf 15638241477) (lf 15638241477)) (lf 3277113)) (node (node (lf 1564823) (lf 136347495596072) (lf 1564823) (lf 1564823)) (node (lf 1614019) (lf 1004421478253002834) (lf 1614019) (lf 1614019)) (node (lf 7986896947) (lf 846777892263657528) (lf 7986896947) (lf 7986896947)) (lf 10939293736))) (node (node (node (lf 9463472261) (lf 113262785413178) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 16107814996) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369477) (lf 846751503984590856) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056315) (lf 8117513259410799607882) (lf 2056315) (lf 2056315))) (node (node (lf 13892706443) (lf 112162266808372) (lf 13892706443) (lf 13892706443)) (node (lf 65424767508519) (lf 105015708942372) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733389981) (lf 990893079265738788) (lf 121510733389981) (lf 121510733389981)) (lf 17249050873)) (node (node (lf 10537361547) (lf 864776895999770652) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 1004413779926663224) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 8560181054193896308774) (lf 15503777959) (lf 15503777959)) (lf 3162443)) (node (node (lf 319523) (lf 7084387492795500675124) (lf 319523) (lf 319523)) (node (lf 963883583311200390) (lf 122610311331932) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727329169461) (lf 7969939296925250109496) (lf 68727329169461) (lf 68727329169461)) (lf 117660831580246))) (node (node (node (lf 11208417415) (lf 1135012670153392192) (lf 11208417415) (lf 11208417415)) (node (lf 32439284441139) (lf 1004379691844468744) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441649815) (lf 8117513223126915891208) (lf 119311441649815) (lf 119311441649815)) (lf 68727732084845)) (node (node (lf 1269907) (lf 13826097296) (lf 1269907) (lf 1269907)) (node (lf 9076653868811560468630) (lf 14966161444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 972886377069330468) (lf 942183) (lf 942183)) (lf 3211529)) (node (node (lf 10478164998020239958028) (lf 864790088797028392) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 139101174472885) (lf 1044940129527726140) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315742795) (lf 7305793452179133595690) (lf 7315742795) (lf 7315742795)) (lf 3514795)) (node (node (lf 30239724199943) (lf 9298140896832749518900) (lf 30239724199943) (lf 30239724199943)) (node (lf 565257) (lf 846751500763168776) (lf 565257) (lf 565257)) (node (lf 1117027414004498612) (lf 8560172059089269456956) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 981891931620196380))) (node (node (node (lf 10403029131) (lf 16107724884) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273753084066) (lf 1004411577682149384) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 991321) (lf 6789167508031340363788) (lf 991321) (lf 991321)) (lf 1153060609606975708)) (node (node (lf 1237139) (lf 1135026962529484890) (lf 1237139) (lf 1237139)) (node (lf 12953526455) (lf 1044940128051331110) (lf 12953526455) (lf 12953526455)) (node (lf 1925283) (lf 7748398214159633039398) (lf 1925283) (lf 1925283)) (lf 3326245)) (node (node (lf 270363) (lf 1116994970222805032) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 1099000917779185732) (lf 1564847) (lf 1564847)) (node (lf 16175194347) (lf 9002857882564526833714) (lf 16175194347) (lf 16175194347)) (lf 3252619)) (node (node (lf 57728185999399) (lf 864793388674187322) (lf 57728185999399) (lf 57728185999399)) (node (lf 129207314800843) (lf 747672312182259720) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577650871) (lf 7748524331441874059332) (lf 16577650871) (lf 16577650871)) (lf 16107724840))))) (node (node (node (node (node (lf 286725) (lf 819754099167117364) (lf 286725) (lf 286725)) (node (lf 57728185999369) (lf 1135009369000935482) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 7305676339897124077576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528305946681) (lf 9002902928456405270596) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11476885643) (lf 1135024766928781398) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286643) (lf 1004423672310235144) (lf 33538930286643) (lf 33538930286643)) (node (lf 12765696388745191374874) (lf 8117414146134136815628) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1153060609204125884)) (node (node (lf 14429642899) (lf 819740897712603164) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 1004400584847409194) (lf 16711688377) (lf 16711688377)) (node (lf 7315726437) (lf 6789203551122010554406) (lf 7315726437) (lf 7315726437)) (lf 3309867)) (node (node (lf 10551816850932691550222) (lf 131954280759336) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 96718788228421268288241696) (lf 1044943978019749958) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943791) (lf 7969885250431186681906) (lf 16040943791) (lf 16040943791)) (lf 3219847))) (node (node (node (lf 1335435) (lf 113262785380406) (lf 1335435) (lf 1335435)) (node (lf 1548459) (lf 16107798612) (lf 1548459) (lf 1548459)) (node (lf 1071978770998018190) (lf 8117396129536604045320) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641238713) (lf 9003056050843736145988) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537279629) (lf 131951865495580) (lf 10537279629) (lf 10537279629)) (node (lf 16443154611) (lf 1004411577950584844) (lf 16443154611) (lf 16443154611)) (node (lf 6241869909) (lf 1044928579017981988) (lf 6241869909) (lf 6241869909)) (lf 1958111)) (node (node (lf 12416458889) (lf 6863008536317934354460) (lf 12416458889) (lf 12416458889)) (node (lf 7010609527555859234970) (lf 1004418177570586674) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986798663) (lf 7231970444888118886438) (lf 7986798663) (lf 7986798663)) (lf 3350935)) (node (node (lf 1318945) (lf 1135043453861691432) (lf 1318945) (lf 1318945)) (node (lf 11953940565910645915652) (lf 1098993770618060882) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443662515) (lf 8117450199120411656248) (lf 16443662515) (lf 16443662515)) (lf 95668451541038))) (node (node (node (lf 1613957) (lf 1135009371618508858) (lf 1613957) (lf 1613957)) (node (lf 8781505959233624260750) (lf 136355549659256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076869) (lf 8117450172732132589576) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980599027) (lf 8560280157574954451026) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956877) (lf 864791193677463606) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 122608700391460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553297944732) (lf 972880879511109668) (lf 138553297944732) (lf 138553297944732)) (lf 17248952513)) (node (node (lf 12550627467) (lf 131955086819356) (lf 12550627467) (lf 12550627467)) (node (lf 11658900736126696767540) (lf 1044940129259290680) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 136905372803303) (lf 9003001991155533185062) (lf 136905372803303) (lf 136905372803303)) (lf 3424599)) (node (node (lf 1466531) (lf 9298023803242437673012) (lf 1466531) (lf 1466531)) (node (lf 5973270597) (lf 134155384815724) (lf 5973270597) (lf 5973270597)) (node (lf 112434676557187076642734132) (lf 8560262128882793775160) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 819744752848519196))) (node (node (node (lf 1188972292462395396) (lf 119860459233370) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 92484965266054652776169490) (lf 860280996443275272) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798002144061571222) (lf 9002983960264349253640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727329235005)) (node (node (lf 12013756563) (lf 13825605716) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558569) (lf 860288695038050342) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892581) (lf 1044953867785797668) (lf 1892581) (lf 1892581)) (lf 3375389)) (node (node (lf 121508719730843) (lf 981883680853491752) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091061) (lf 909834889686761540) (lf 16980091061) (lf 16980091061)) (node (lf 16040943787) (lf 6936804531906789441586) (lf 16040943787) (lf 16040943787)) (lf 3178861)) (node (node (lf 100617059360903) (lf 1080966177364590646) (lf 100617059360903) (lf 100617059360903)) (node (lf 729097) (lf 1044909887320260616) (lf 729097) (lf 729097)) (node (lf 8121147447) (lf 8560199080687033729084) (lf 8121147447) (lf 8121147447)) (lf 1135014318951071772)))) (node (node (node (node (lf 548883) (lf 113261778591796) (lf 548883) (lf 548883)) (node (lf 10994520702000933650442) (lf 1117004870659801152) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793800333) (lf 6936777487219280986120) (lf 121509793800333) (lf 121509793800333)) (node (lf 113643491687329514818043960) (lf 9002920942854914785348) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1155085) (lf 136355549307000) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 122604674187272) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733439131) (lf 801731996492808228) (lf 121510733439131) (lf 121510733439131)) (lf 2105595)) (node (node (lf 1237129) (lf 85767544438812) (lf 1237129) (lf 1237129)) (node (lf 32439015923739) (lf 1004410480452206634) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 8117369124431514189862) (lf 7852630117) (lf 7852630117)) (lf 3277107)) (node (node (lf 1564833) (lf 13690896424) (lf 1564833) (lf 1564833)) (node (lf 17248559293) (lf 1004418179181199434) (lf 17248559293) (lf 17248559293)) (node (lf 8855513644349823500462) (lf 9003001997752602951730) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3441021))) (node (node (node (lf 7158066364012550996100) (lf 131954483052598) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12617859212) (lf 131956026736730) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020455122562727954) (lf 7231970428395444469768) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136904835801273) (lf 7969939304621831503942) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 13758472325) (lf 105562780467240) (lf 13758472325) (lf 13758472325)) (node (lf 16443220149) (lf 1099000914021089292) (lf 16443220149) (lf 16443220149)) (node (lf 51133398294557) (lf 972875381952888868) (lf 51133398294557) (lf 51133398294557)) (lf 2105473)) (node (node (lf 972878685320429704) (lf 9150404801462079504412) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9224227823600260169882) (lf 122607492759602) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577798375) (lf 846767996659007526) (lf 16577798375) (lf 16577798375)) (lf 3506497)) (node (node (lf 1319069) (lf 837765193840148526) (lf 1319069) (lf 1319069)) (node (lf 1026932878448541828) (lf 1044953873624399960) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846315699) (lf 7748524324844804292664) (lf 16846315699) (lf 16846315699)) (lf 107214598701110))) (node (node (node (lf 4765048839) (lf 113262583898176) (lf 4765048839) (lf 4765048839)) (node (lf 16174669969) (lf 1117012562409111636) (lf 16174669969) (lf 16174669969)) (node (lf 12544308438262711230532) (lf 7748524298456525225992) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16846315739) (lf 9003002018643323879512) (lf 16846315739) (lf 16846315739))) (node (node (lf 720655664502898824) (lf 112162669461562) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669479) (lf 122609640030244) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827031) (lf 891820483057057828) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 1286173) (lf 981870486714220572) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 882810542942093372) (lf 12685107381) (lf 12685107381)) (node (lf 131957033582820) (lf 7231952432688632627242) (lf 131957033582820) (lf 131957033582820)) (lf 3490139)) (node (node (lf 10773348921001831055364) (lf 113261777944628) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 860231) (lf 6936606350433440595976) (lf 860231) (lf 860231)) (node (lf 139104933028069) (lf 990893080339775544) (lf 139104933028069) (lf 139104933028069)) (lf 112163273539612))) (node (node (node (lf 1138699) (lf 119860593451098) (lf 1138699) (lf 1138699)) (node (lf 102816619602099) (lf 860288693024784392) (lf 102816619602099) (lf 102816619602099)) (node (lf 5973401685) (lf 9003056017858387312648) (lf 5973401685) (lf 5973401685)) (lf 139105067245789)) (node (node (lf 1482899) (lf 136353267449976) (lf 1482899) (lf 1482899)) (node (lf 66524816023605) (lf 1004411579695415334) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876131) (lf 127550597431332) (lf 1876131) (lf 1876131)) (lf 3359007)) (node (node (lf 121506840682637) (lf 112162400288808) (lf 121506840682637) (lf 121506840682637)) (node (lf 532543) (lf 1004421477313478724) (lf 532543) (lf 532543)) (node (lf 1126030764498567338) (lf 828760195219259442) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3309933)) (node (node (lf 1035923583015338118) (lf 864791189650931766) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1486246156182241290) (lf 6789149491433807593480) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16712130791) (lf 8560262131081817030716) (lf 16712130791) (lf 16712130791)) (lf 105564055535656)))) (node (node (node (node (lf 1204357) (lf 963877534721294388) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 981890277923520576) (lf 12550791339) (lf 12550791339)) (node (lf 120960038027404) (lf 8560090965708674318344) (lf 120960038027404) (lf 120960038027404)) (node (lf 136905775554777) (lf 9002956971651933814852) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1206980094170578948) (lf 85771570970652) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64325255864357) (lf 122604942032908) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407855819) (lf 909818389160312868) (lf 138003407855819) (lf 138003407855819)) (lf 2105535)) (node (node (lf 14563860617) (lf 1134992876326158364) (lf 14563860617) (lf 14563860617)) (node (lf 94905178124558541550600218) (lf 122606955888682) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 6936804525309719674918) (lf 7852564517) (lf 7852564517)) (lf 3359031)) (node (node (lf 1564827) (lf 16107814952) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 122609103372362) (lf 581699) (lf 581699)) (node (lf 1990771) (lf 7969840217733447778360) (lf 1990771) (lf 1990771)) (lf 3408255))) (node (node (node (lf 2483134469) (lf 112162669617210) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 1135043459230433400) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 7969840191345168711688) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9187586568371679461560) (lf 8560280150977884684358) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9731956871) (lf 136349106503720) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796951) (lf 122606955348004) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369885) (lf 882806686598234148) (lf 8389369885) (lf 8389369885)) (lf 1056889)) (node (node (lf 3959644179) (lf 9150422815860589019164) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311931) (lf 882810542673657912) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911015) (lf 8560172046994641551398) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 12953329809) (lf 918834391621746740) (lf 12953329809) (lf 12953329809)) (node (lf 127008023109831) (lf 1098997069152944216) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727597867093) (lf 9002902921859335503928) (lf 68727597867093) (lf 68727597867093)) (lf 107215269789760))) (node (node (node (lf 13355786375) (lf 981890282822516800) (lf 13355786375) (lf 13355786375)) (node (lf 16174817425) (lf 1135039062123446362) (lf 16174817425) (lf 16174817425)) (node (lf 119311441748167) (lf 891787500258377736) (lf 119311441748167) (lf 119311441748167)) (lf 16846119099)) (node (node (lf 5570256915) (lf 131954281414720) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 122610311200804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876645) (lf 1044942872669356068) (lf 876645) (lf 876645)) (lf 3293443)) (node (node (lf 10478164998020239958042) (lf 9298275991627431346204) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139100906021021) (lf 1004418178241675324) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 828755797172748330) (lf 1925227) (lf 1925227)) (lf 3408225)) (node (node (lf 30239724216359) (lf 981883680853753908) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047012361) (lf 765686706262540296) (lf 7047012361) (lf 7047012361)) (node (lf 1135043461982863588) (lf 7305793462074738245692) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 107212853379100))) (node (node (node (lf 2885902347) (lf 138552291123324) (lf 2885902347) (lf 2885902347)) (node (lf 102816619585683) (lf 882810539452432392) (lf 102816619585683) (lf 102816619585683)) (node (lf 729173) (lf 6789149493632830849036) (lf 729173) (lf 729173)) (lf 141304224719037)) (node (node (lf 98966516678788) (lf 16107307092) (lf 98966516678788) (lf 98966516678788)) (node (lf 94300641436780481776877608) (lf 972882534013272102) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1892515) (lf 6789167522324991524902) (lf 1892515) (lf 1892515)) (lf 3227941)) (node (node (lf 14832607389) (lf 864793387331960872) (lf 14832607389) (lf 14832607389)) (node (lf 1581247) (lf 107764958199876) (lf 1581247) (lf 1581247)) (node (lf 1639378441399517284) (lf 8117414167024857743410) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3228021)) (node (node (lf 22542605918217) (lf 1116992771199762486) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455051) (lf 7969741112153366380552) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880247) (lf 9003002003250161090620) (lf 16577880247) (lf 16577880247)) (lf 13086916648)))) (node (node (node (node (lf 1204359) (lf 1135014320561684532) (lf 1204359) (lf 1204359)) (node (lf 15772115115) (lf 9298276011418640646208) (lf 15772115115) (lf 15772115115)) (node (lf 113813078204559) (lf 7305739390291907379208) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956283625) (lf 9002983993249698086980) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537246859) (lf 864776900026302492) (lf 10537246859) (lf 10537246859)) (node (lf 12416622771) (lf 1004403881369075724) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956933029675162) (lf 91266713174052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056383)) (node (node (lf 1777825) (lf 7084360458003596869660) (lf 1777825) (lf 1777825)) (node (lf 138001394393243) (lf 1004406082942500914) (lf 138001394393243) (lf 138001394393243)) (node (lf 16443547845) (lf 8117396146029278461990) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 1826967) (lf 138546787287080) (lf 1826967) (lf 1826967)) (node (lf 1630403) (lf 1004423677276291154) (lf 1630403) (lf 1630403)) (node (lf 7718199347) (lf 9002857885863061717048) (lf 7718199347) (lf 7718199347)) (lf 89620667826204))) (node (node (node (lf 1122437) (lf 981886984287633466) (lf 1122437) (lf 1122437)) (node (lf 11745419407) (lf 136353267253332) (lf 11745419407) (lf 11745419407)) (node (lf 64327403610195) (lf 9002857859474782650376) (lf 64327403610195) (lf 64327403610195)) (node (lf 8389615707) (lf 9003002010946742485066) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222791) (lf 113261778436148) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 122607894986788) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766813) (lf 1044936275599491108) (lf 139103053766813) (lf 139103053766813)) (lf 17249050865)) (node (node (lf 12550643867) (lf 9150449837458353291292) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 945860937456959544) (lf 35738221977629) (lf 35738221977629)) (node (lf 9076870068535266164902) (lf 909818391442309158) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293515)) (node (node (lf 352291) (lf 918836590645035060) (lf 352291) (lf 352291)) (node (lf 1035941177349128326) (lf 1099000919389798492) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 112434676557187077582389300) (lf 8117513249515194957880) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 119859854835802))) (node (node (node (lf 13355901063) (lf 13826097347) (lf 13355901063) (lf 13355901063)) (node (lf 32439150206995) (lf 105012487553032) (lf 32439150206995) (lf 32439150206995)) (node (lf 135804116164807) (lf 9002956938666584981512) (lf 135804116164807) (lf 135804116164807)) (lf 70926889558125)) (node (node (lf 1466515) (lf 13691387988) (lf 1466515) (lf 1466515)) (node (lf 1515577) (lf 134153237332004) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 1044943972181000228) (lf 942187) (lf 942187)) (lf 3178765)) (node (node (lf 10537361549) (lf 112162266054696) (lf 10537361549) (lf 10537361549)) (node (lf 12953559197) (lf 122608163848252) (lf 12953559197) (lf 12953559197)) (node (lf 7315742763) (lf 7969876238833885413418) (lf 7315742763) (lf 7315742763)) (lf 3539297)) (node (node (lf 56628540203047) (lf 1117024661063794740) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159877) (lf 882780298319003656) (lf 7047159877) (lf 7047159877)) (node (lf 1135041812513980596) (lf 9002893916859104002108) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 131952335355932))) (node (node (node (lf 11476770955) (lf 136352529055828) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 1004413776705437704) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711885015) (lf 6789203536828359393292) (lf 16711885015) (lf 16711885015)) (lf 1153060609606975676)) (node (node (lf 1237127) (lf 136355549151352) (lf 1237127) (lf 1237127)) (node (lf 136902151184567) (lf 105014501408806) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990851) (lf 8117333095634495160358) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 270359) (lf 1135009369000722472) (lf 270359) (lf 270359)) (node (lf 1581121) (lf 1004413780866187334) (lf 1581121) (lf 1581121)) (node (lf 16175194343) (lf 7305793456577180106802) (lf 16175194343) (lf 16175194343)) (lf 3424633)) (node (node (lf 57727112241161) (lf 9150449853951027707962) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478226456770) (lf 9002758780282980319240) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9150697582724241866934) (lf 7969885260326791331908) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 136350381572136))))) (node (node (node (node (node (lf 548869) (lf 819754092724666420) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 1135039059975962682) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 7969759126551875895304) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500640313) (lf 7748542345840383574084) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624369291) (lf 131956026663002) (lf 13624369291) (lf 13624369291)) (node (lf 31339638579237) (lf 1044940126038065160) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696388745191309338) (lf 8560136003903971360780) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1056887)) (node (node (lf 12282159239) (lf 837755296490520604) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780468) (lf 1004403883382341674) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7852597349) (lf 6936777503711955402790) (lf 7852597349) (lf 7852597349)) (lf 3359023)) (node (node (lf 1319067) (lf 1116998268757737512) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601568) (lf 1044957722384859206) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911055) (lf 8560181060790966075442) (lf 16040911055) (lf 16040911055)) (lf 3375485))) (node (node (node (lf 1597579) (lf 100066497560630) (lf 1597579) (lf 1597579)) (node (lf 1400973) (lf 136353133035604) (lf 1400973) (lf 1400973)) (node (lf 8781650092016033906830) (lf 8560117987306438590472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641107641) (lf 1098986069003436100) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 112710479126669) (lf 1134992877669023772) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685090997) (lf 972882532268441612) (lf 12685090997) (lf 12685090997)) (node (lf 8389369947) (lf 828760191729549348) (lf 8389369947) (lf 8389369947)) (lf 1958079)) (node (node (lf 14563942537) (lf 918834390011133980) (lf 14563942537) (lf 14563942537)) (node (lf 9224227824150620029098) (lf 972882534818578482) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7986798631) (lf 7453331373773036159014) (lf 7986798631) (lf 7986798631)) (lf 3375425)) (node (node (lf 4362346525) (lf 6715425586424339398702) (lf 4362346525) (lf 4362346525)) (node (lf 125907840311429) (lf 1099000918718709842) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577880275) (lf 8560172056890246201400) (lf 16577880275) (lf 16577880275)) (lf 107214061830190))) (node (node (node (lf 1105927) (lf 1135009369000796218) (lf 1105927) (lf 1105927)) (node (lf 1581231) (lf 981902372551442516) (lf 1581231) (lf 1581231)) (node (lf 64327672078421) (lf 8560172030501967134728) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980599019) (lf 9003002015344788996178) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956873) (lf 131953610326070) (lf 9731956873) (lf 9731956873)) (node (lf 101717107957927) (lf 122608834625572) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135028616763637916) (lf 990895278289027108) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 1157563659344281792)) (node (node (lf 14698111115) (lf 1135019266753396764) (lf 14698111115) (lf 14698111115)) (node (lf 11658900734477227950108) (lf 122607895412792) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 136905372803301) (lf 1044926380263669798) (lf 136905372803301) (lf 136905372803301)) (lf 3490135)) (node (node (lf 29139809902597) (lf 112162266316852) (lf 29139809902597) (lf 29139809902597)) (node (lf 7047012421) (lf 630578717038575624) (lf 7047012421) (lf 7047012421)) (node (lf 139104933028083) (lf 972878681830260792) (lf 139104933028083) (lf 139104933028083)) (lf 837759151358033948))) (node (node (node (lf 9731907719) (lf 16107798691) (lf 9731907719) (lf 9731907719)) (node (lf 92487031319406406334308386) (lf 1004396184519131144) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798002144061472918) (lf 8560280116893024223240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68726792364093)) (node (node (lf 14161240211) (lf 117661569777750) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 1004403883113906214) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 1098997064119549988) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 10805813389) (lf 1135006070465789992) (lf 10805813389) (lf 10805813389)) (node (lf 16980091037) (lf 1004413780731969604) (lf 16980091037) (lf 16980091037)) (node (lf 16846250187) (lf 7231952437086679138354) (lf 16846250187) (lf 16846250187)) (lf 3195245)) (node (node (lf 127005338427527) (lf 9150422830154240180278) (lf 127005338427527) (lf 127005338427527)) (node (lf 860169) (lf 74774038741000) (lf 860169) (lf 860169)) (node (lf 7986896951) (lf 9002920938456868274236) (lf 7986896951) (lf 7986896951)) (lf 98960543219752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113262785364020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 1135019269169315904) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120960038027460) (lf 7231925392399170682888) (lf 120960038027460) (lf 120960038027460)) (node (lf 113643749955258445145505848) (lf 7969939303522319876164) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1206980094170578948) (lf 136355549569144) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64324987412517) (lf 1098983321566609416) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139083) (lf 828753594659684388) (lf 138003542139083) (lf 138003542139083)) (lf 2105591)) (node (node (lf 1515671) (lf 981870486713860124) (lf 1515671) (lf 1515671)) (node (lf 67623924949035) (lf 1004413778987139114) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 8560090982201348735014) (lf 7315693637) (lf 7315693637)) (lf 3326259)) (node (node (lf 1826977) (lf 16107798568) (lf 1826977) (lf 1826977)) (node (lf 17248559289) (lf 972888583004946506) (lf 17248559289) (lf 17248559289)) (node (lf 16175194345) (lf 9003056040948131495986) (lf 16175194345) (lf 16175194345)) (lf 3506557))) (node (node (node (lf 872488965) (lf 1116992774085738550) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 1135026966556016730) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 7305757404690416893960) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445854497302812360920) (lf 8117540278809540624454) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 13758603405) (lf 13691387944) (lf 13758603405) (lf 13758603405)) (node (lf 1098981675520925874) (lf 105014500835364) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718605853) (lf 1044932977064558628) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577)) (node (node (lf 1269787) (lf 7084387479601361141788) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1099000916571226162) (lf 1548349) (lf 1548349)) (node (lf 15638257863) (lf 9002857875967457067046) (lf 15638257863) (lf 15638257863)) (lf 3522881)) (node (node (lf 12953329821) (lf 9297996778346138517550) (lf 12953329821) (lf 12953329821)) (node (lf 125357547602052) (lf 1044957723592818776) (lf 125357547602052) (lf 125357547602052)) (node (lf 16309182643) (lf 7969885253729721565240) (lf 16309182643) (lf 16309182643)) (lf 102265521307706))) (node (node (node (lf 9597689991) (lf 113262785462336) (lf 9597689991) (lf 9597689991)) (node (lf 1581201) (lf 1135026961187029076) (lf 1581201) (lf 1581201)) (node (lf 48934106587207) (lf 7969885227341442498568) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 9003056061838852423768) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 1135009370343440442) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 118760074313764) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827023) (lf 945863679390810148) (lf 1827023) (lf 1827023)) (lf 3227907)) (node (node (lf 33537319477261) (lf 1134992876326518812) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021045) (lf 1004410481660166204) (lf 139100906021045) (lf 139100906021045)) (node (lf 136355080093924) (lf 7453313361573549899818) (lf 136355080093924) (lf 136355080093924)) (lf 3539291)) (node (node (lf 88255274414891845003001860) (lf 963883582035247156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581641) (lf 7231754255613330292744) (lf 581641) (lf 581641)) (node (lf 139104933028021) (lf 9003002001051137835064) (lf 139104933028021) (lf 139104933028021)) (lf 113260637683740))) (node (node (node (lf 1812045835) (lf 16107815107) (lf 1812045835) (lf 1812045835)) (node (lf 100617462112403) (lf 1004403881100640264) (lf 100617462112403) (lf 100617462112403)) (node (lf 729175) (lf 747674506507878412) (lf 729175) (lf 729175)) (lf 139105067245757)) (node (node (lf 1286277) (lf 138552290705532) (lf 1286277) (lf 1286277)) (node (lf 66524279119913) (lf 909832139229970470) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925351) (lf 1099005860212703268) (lf 1925351) (lf 1925351)) (lf 3490079)) (node (node (lf 121508719763613) (lf 100061195714600) (lf 121508719763613) (lf 121508719763613)) (node (lf 516155) (lf 1004423676336767044) (lf 516155) (lf 516155)) (node (lf 1639378441399517284) (lf 9002839868166017318962) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342701)) (node (node (lf 1035927981061849222) (lf 9150449851752004452406) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328519691862294538) (lf 6936723444023752441864) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712130775) (lf 9002983988851651575868) (lf 16712130775) (lf 16712130775)) (lf 13691543592)))) (node (node (node (node (lf 1335429) (lf 131953476263988) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 1116998268757901376) (lf 11745452171) (lf 11745452171)) (node (lf 990904631520952460) (lf 9002812823478508863496) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905775554745) (lf 8117540277710028996676) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 147336437276676) (lf 810733704497758236) (lf 147336437276676) (lf 147336437276676)) (node (lf 64325524299813) (lf 860278797688422412) (lf 64325524299813) (lf 64325524299813)) (node (lf 120410684874907) (lf 972868784883023908) (lf 120410684874907) (lf 120410684874907)) (lf 2056439)) (node (node (lf 14564139159) (lf 783712102706954268) (lf 14564139159) (lf 14564139159)) (node (lf 103916399648939) (lf 1099000916034355242) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 7231952430489609371686) (lf 6778560549) (lf 6778560549)) (lf 3424567)) (node (node (lf 1826971) (lf 117653516222504) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 1099000918181838922) (lf 614467) (lf 614467)) (node (lf 7852679251) (lf 8117414170323392626744) (lf 7852679251) (lf 7852679251)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 112163273785402) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 117661569302612) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 8117414143935113560072) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302006923448) (lf 1044943972449714246) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 13892722831) (lf 138548129792040) (lf 13892722831) (lf 13892722831)) (node (lf 65424767508531) (lf 105015306240036) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718556701) (lf 945857082320945188) (lf 68725718556701) (lf 68725718556701)) (lf 8658034753)) (node (node (lf 6107389979) (lf 9297996768450533867548) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 1004410481391730744) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781959) (lf 882796793678037030) (lf 16577781959) (lf 16577781959)) (lf 3293509)) (node (node (lf 1335331) (lf 819754093865517108) (lf 1335331) (lf 1335331)) (node (lf 118211393151111) (lf 1099000919121363032) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727597867061) (lf 7969903268128231079992) (lf 68727597867061) (lf 68727597867061)) (lf 13691543696))) (node (node (node (lf 11208351879) (lf 131954281570368) (lf 11208351879) (lf 11208351879)) (node (lf 131954281660560) (lf 122610311200831) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441748119) (lf 9002902895471056437256) (lf 119311441748119) (lf 119311441748119)) (lf 9298289549712696230074)) (node (node (lf 5570453523) (lf 1116998270368809024) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 127556167467044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 107759387836452) (lf 942181) (lf 942181)) (lf 3318163)) (node (node (lf 85837127663781805736280076) (lf 819754091852234792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559221) (lf 972882535489667132) (lf 12953559221) (lf 12953559221)) (node (lf 7449976939) (lf 8117414162626811232298) (lf 7449976939) (lf 7449976939)) (lf 3440993)) (node (node (lf 25841275035655) (lf 1135006070466052148) (lf 25841275035655) (lf 25841275035655)) (node (lf 729157) (lf 801715503818375176) (lf 729157) (lf 729157)) (node (lf 9298276040563618513076) (lf 7969876248729490063420) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 963859940924637212))) (node (node (node (lf 5033517067) (lf 117660831105108) (lf 5033517067) (lf 5033517067)) (node (lf 133603213631667) (lf 1004410478170505224) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901717) (lf 8560036924712169029644) (lf 8120901717) (lf 8120901717)) (lf 141304224522429)) (node (node (lf 1237015) (lf 131956026245210) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 990896932522786854) (lf 12416639157) (lf 12416639157)) (node (lf 1990891) (lf 6936741474914936373286) (lf 1990891) (lf 1990891)) (lf 3260709)) (node (node (lf 121508719730829) (lf 112162668757032) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564859) (lf 122608700719172) (lf 1564859) (lf 1564859)) (node (lf 200119438647396) (lf 8560136024794692288562) (lf 200119438647396) (lf 200119438647396)) (lf 3277173)) (node (node (lf 57727112241189) (lf 1135007169977679926) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314784459) (lf 8117315064743311228936) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781975) (lf 1044938474891575356) (lf 16577781975) (lf 16577781975)) (lf 119857706909736)))) (node (node (node (node (lf 1335431) (lf 837769597188259894) (lf 1335431) (lf 1335431)) (node (lf 15771984011) (lf 13826097236) (lf 15771984011) (lf 15771984011)) (node (lf 1071978770998051014) (lf 7453313342881852227592) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303956283609) (lf 8560280149878373056580) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13758472331) (lf 112160656195612) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025331) (lf 1004406080392364044) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029609626) (lf 1098969576328445988) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023663)) (node (node (lf 1515657) (lf 918833290499489820) (lf 1515657) (lf 1515657)) (node (lf 102816351084699) (lf 882810542271004722) (lf 102816351084699) (lf 102816351084699)) (node (lf 134155989721284) (lf 8560118003799113007142) (lf 134155989721284) (lf 134155989721284)) (lf 3391803)) (node (node (lf 1564815) (lf 1117010363385823272) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 1044950575089516626) (lf 1663171) (lf 1663171)) (node (lf 16577896691) (lf 7305793459875714990136) (lf 16577896691) (lf 16577896691)) (lf 107212853870620))) (node (node (node (lf 13221568645) (lf 981891933633462330) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 138552290541652) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 7305793433487435923464) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615675) (lf 8117540285406610391122) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706439) (lf 131953476108340) (lf 13892706439) (lf 13892706439)) (node (lf 65424633258023) (lf 105015977410596) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053652125) (lf 101162317971492) (lf 139103053652125) (lf 139103053652125)) (lf 17249050817)) (node (node (lf 14698127515) (lf 9298023790048298139676) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 1004418177973239864) (lf 68723839311925) (lf 68723839311925)) (node (lf 1908841) (lf 8560262118987189125158) (lf 1908841) (lf 1908841)) (lf 3162451)) (node (node (lf 417827) (lf 9297996781644673400884) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 127556167499880) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 112434676557187077582258228) (lf 945857084065988664) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 16107724944))) (node (node (node (lf 13356032135) (lf 13691543636) (lf 13356032135) (lf 13356032135)) (node (lf 63225878454323) (lf 122604673597448) (lf 63225878454323) (lf 63225878454323)) (node (lf 118211661586583) (lf 8117540244724680163336) (lf 118211661586583) (lf 118211661586583)) (lf 70926889558077)) (node (node (lf 1728659) (lf 119860458815578) (lf 1728659) (lf 1728659)) (node (lf 35737953558581) (lf 134155384815652) (lf 35737953558581) (lf 35737953558581)) (node (lf 942147) (lf 1098987168514752548) (lf 942147) (lf 942147)) (lf 3244301)) (node (node (lf 12684861595) (lf 113261777682472) (lf 12684861595) (lf 12684861595)) (node (lf 16980123837) (lf 1099000917242314812) (lf 16980123837) (lf 16980123837)) (node (lf 8255266859) (lf 8560172049193664806954) (lf 8255266859) (lf 8255266859)) (lf 3162467)) (node (node (lf 56628003266567) (lf 7084387493895012302902) (lf 56628003266567) (lf 56628003266567)) (node (lf 5973254153) (lf 891787497707962376) (lf 5973254153) (lf 5973254153)) (node (lf 1135043461982748852) (lf 7969885255928744820796) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 131954482839580))) (node (node (node (lf 13624254603) (lf 138551552344148) (lf 13624254603) (lf 13624254603)) (node (lf 8929061900174174208146) (lf 945860934235734024) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16644776150) (lf 7231952416195958210572) (lf 16644776150) (lf 16644776150)) (lf 9445872513900345000124)) (node (node (lf 1499287) (lf 138554572406908) (lf 1499287) (lf 1499287)) (node (lf 16711622839) (lf 122606687453222) (lf 16711622839) (lf 16711622839)) (node (lf 1990819) (lf 8560054953404329705510) (lf 1990819) (lf 1990819)) (lf 3326247)) (node (node (lf 270351) (lf 112163071459368) (lf 270351) (lf 270351)) (node (lf 70922862567481) (lf 1004418178912763974) (lf 70922862567481) (lf 70922862567481)) (node (lf 16175194319) (lf 7969876243231931924530) (lf 16175194319) (lf 16175194319)) (lf 3449251)) (node (node (lf 31338833158153) (lf 9298023806540972556346) (lf 31338833158153) (lf 31338833158153)) (node (lf 8043708269824413548682) (lf 6789167505832317108232) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2039929) (lf 8117459212916736180292) (lf 2039929) (lf 2039929)) (lf 138549404860456))))))
set_option maxRecDepth 524288 in
private def p26917 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0a6ddc36d1b7507b60e0805f047e07b2768c2c71cc91c1e39387930e0d3b3e0c6819f01991b9e3c586e69d9b06cc765c10102593afe32386450a013abe0e081ec9ccb07047324ead8a3218942a54eab8c9212f43404ea98266121a211c4cf0182108a74fc07f08051d66396875b0eb13a6e1b882e51b7706ac1c4478581fe06cc17d812c8e77190c09b83128db70ddc32986d78af61aaa368c4cb06ee195435546cb8b5e03a413e451f89c63a6c2ba41d18de61e1436d404d8a0601346e2851b1972368c0dc80390a3e3a7c0e8451f809a371428c8dc90df21b5c39b86d11b2a1bc4365873b0a36368c6e38ea919020e4c65c80390a0613ac27483a51d7e110c28f8dbb1b6e10d42ad848107de01dc1148d508da31be436b87370dea1b443b4804d1b8a146c6d18393197200e428c8dc91b8e140c33183a50aea147c2ad8db69d3f01346e2851b1b4614646e38ea9190232e46e48283052e0a3c6ca8d6b01ba370e020817101e913862708c228c73192c35546358c721a3c31a404d809a0f9c61146fd8ae61b4e75b86f48a3f112c2218dc31b76037c28f44e187c2368a26fc2030399136e37a86d10dbe0eaa22fc6610ae90eae0178090809b3ab46e484ed09d613a42728b410da6006c011806d0756136c26e84e10b2e16646dd8d6b07b2368c65c8dc709be36dc044807f1aa2320401a8eab0de21b2c37e870104263abc1848d1b050207dc15881e3009a36bc1df845f08ba0b6226fc6d31b8e3ab46e483ab0b2e36ec26f84dd00da008c28184eb09d210d424083ef1ceb39d42b843ab8756371a28fc4eb09d2110c74f43ab99721b4c28f83aa9d8b138c74dc7650f061d7a28fc55b1d350eae29f8ead0a3e1b4c6e485031b6e01fc64080350756346c75787010d961bc47558ec9051e35aa757c6d31b6e02246a8855d037201b400d84ed09ca084411781ec87571b4c03f8c81006a02246a8855d0a7e3ab428f81b90036004c28184eb09ca148c0fb81cd0de21b2c3af84e3072a36bc1de83f507551b4e75984ed09d63ab46e48cb91d8a0f646d1803f005a033c0dc850309ce03746b585991d5e072c37886cb0e1209ac1848ecb1aa2088c36982371a351b4e7568dc91d6632e476284ed09d60f646d1803f005a03746b580cf037216642818dc71d5e072c37886cb01be36ec36984411b861d7c1cc852309c6156c6db840707553b2e65c81b91d5a372475984ed09d63b141ec8da3007e00b406e8d6b0b32033c2818dc71d5e072c37886cb0e1209a415880df1b761d7c1cc84e50aba138c29181ef1a35072e0dc81ca9d5f32e475984ed09ca2d045a181f71a3607b411e8eae9d9306e401a81d08da70e6437886f50dee1b2c36886d30e7e1da43bb842d0b863ac424086590cc236546e18175098e101c6db8ec78ab615c2762c4ed09d60a3c6b5803d01ba00b2761c1b91d830a5c0e84ebf87260e9422180df1b753af62ae85709d77198c2b94eb98e6a3ade3bd87689d6b0f1c6d14eb380aa0f346d74eb1852e198c2e14e9d9d3a1c02757c4ed09d600f401681191d0d3ab628e83d91b453aae28d8dc50372140c27684eb09d213945a08b43039a074410181f705060a5c02280dd1846346c13f827d1b2a014c16781ed063200b405c811903453aa665c80351b9206e428184ed09d20e4c1d1851f1d563aa40e88d6b05060a5c06e827f1b2a0c2418b8d5100e2157410987010d961ccc3b283a50b7615d2755c3930a0613ac27486f10df21b2c36b873b0e6e0e9422584431b8636ec06f8435090212246db80730ab60fba754c1bf0a06146465c8dc9051e0742753c5fb02160b5a752c3d91b893a8e1e18dae9d4306e40e84e9f9b76122421a4e9d8f061cca74dcdc70a0601b41cb85711cea0fb274cc01b002601aa74bc119021a068a74ac4fd09d23a4e20683b09d2316b432a827e9d1f17ec08584649d1b184c30e86aa875b010c1d645778c3218a43554401873e10022b9c57709aa15ca745c11b1d13043c0d14e858ab615d2200c56b01121002002c00500063a12743c0db01b2068a211c58b084539561cd83aa8d0b05740b3809d0346036472a46838d061a343424e55838202c4016815d02ce3952730c1c5054a3982742c59904d11bfe26784228db31b6437f4e838f061cea740c39b076139ce1cd8e729cff1e0c3804e7d850603d273dc0050002157410847638202068a366c6cd0ec51c36369870c9cf30e6c1d7473d87da1cf43824e778aea39d639d87830ec939ce28e83b09ce3037407a473d8dae1cf2737c7830df91c0e385877b0e0539b606f80f49cd70414084802c8207041c081802c9cd303f407d802c9ccf192409f849c9ccb017c0f74e6389960fc421147878e3a1e4c3c3438786da0e1a4c3c0810472088a2efc29d01ba09f22ecc5df09d217624b9c98705da0b7c1758972930f398c4f782e1130d398e17182ef12d5398606e85a504f9397e0c4819102f139760d680ff0259396e0c5819302f13966225843f1b81379e1e383e107ba313a6bdc3e31bb507360dc81cc9acb329c6b28de719960a1c6bd4cb18d2a1a3410d832a994f329c1498285052232c26f4c42b10c5379e1448295195135be1d0839f1bce37a46fa848310c935966b28ca79ade0a3414b8ca69adf33041458d6e9acb32cc6b2828f1b39395e02b8e5580b6068a729c04101e9) (q (ReplayFast.packedGroup 6 0x2c2460c9dd11813dbe075802c9edb14c47b5c0531d5d3da62c0859293bb094c4ee4f678a623aba7b2c6b3070d3d8e09f849e9ec314ec1df4f5f832603327aec63d090d3d6e7ab8f598da615d27a6c3f108453d2e1f88f3f8292195424f4f198d720e1a78bc22b08313c2628c854e9ddf01440354ee98a623c5a771c52f0a9d1d163ab874508a13b660cc812c9d871dc43aa4eb18832104c1f884c480a3013c02881a29d5306143af4e9b8afe109273dc57f0b251e5e31e8ea88f2b1ac425a84d28f2703a42d7827e8d0b004400e80f48bc70104342424386f6090a0bec5e302f91e461bc8f088a4f06ec293478b83823c623c4c1c11e951e0e28a8eb088bf143422f477f86ee3d323bdc4cb1dc51b5e32386d68e7b01dc39e43b1873e0ec23bbc0ff1dd11d6e1b68e7a8ea30e4c777474d8ac23b62398c5151d85099635c8e9a837f06fc13241c9837207221c4c36d0711083e0de820e842706f41094211837a0842162c3710589078e0dd81e283c306ec0f0423586e608d21f6c39707d90b061b882c0839f06e40e7420d837a0832135c1bf04d5099e0df8266870b0db41c2438386da0e0a1c0c36d07010e961c983a48e5f1cc439741858eb60612374c75b0dd11c963ad874c8df71c9437d46e38e4a1b8a387c7250e1d003e3a8800e8dc31d4437047418efe1d02389c77f0e251d163bf87448ee31e2c3c4474b8f161d2a38fc78b0e3d1bbe3c986ee8dab1e4c36a47498f261d2238ec7930e391c563c987148ec31dc43bb47238ee21c8a38dc7710e351b7e3bd86de89c71e0c27146c98f061b2239fc7830e7d1a2e3ca868a8ebf1e5c34546ef8f221a2a271c75f09c51bb63b084e2830b1bbc0c246d58dda0612007c6d5001d1b3e367800e8d931b240074ec18832100a1b7c1b90a1a3b02189c36f06250c561b7831487df0e5c1f7442d873210b2799c1ab1e7d3c761bb8f32875f0e6c1d74f0d86ea3c3278bc1c11e2d3a4e1cd8e929deb133477a4f1b83863c72787c3771e1d3bc61d08f1a8b370c042cd4ed18a763b426ddc6b91b753b962b08ef0817b02f477244378b5e10da74fc39f1d3d3d5e2888ec89d230714748473b86de1cea74ac0431d290eb61cd83ac9eab146c73c4e67897a399a122c37b0489109e26784268933132c24c43a987360ea2202c39f08090ffe1cf83fe87fb0e7c1fe45df838a177a210c4cf0841107e267841e884b133c21242d586f20b5216cc37905b10b6e1bc82da885f0e84217432d86ee0cb2193c377064d0c961bb832483df07040f741eb838207aa0f8c1c103e1261e0e1898684f3071413c427d838a09f2218c3a1086107a60e081e8877f0e741df4469899a11a2233c4cd08cd1196266846485a70de416942d786f20b5a140c1c5050109ee0e2827a84ff071413f42238386088a1e0c39d07810ef61ce83bc87730e741dc43bb873a0eea201c39f080510d61d0843488c313342304463899a118a1c8c37507213d4e2bf8e628943132c250449d8996127224dc4cb0935127e265849e9e8f0e747a34f4185fe3d0278ac3a11e293a3e2668e8e8d9707143654ea786f23a9a739c0451ce53d4628c85d683db14ec0f64f4f82be068a3a3c44319691c6638c875b0e8d1c5e3bf87169e9b08541924f4b80ae3d147574f498a7214c431842438d56090c0d14f4780be14ec1e04f45817a02e40164f4389e600847574f4186f217c407f82d69e7f1ae42694cb1828a32c279ec3331e7510ce1d084329e7712cc78f4f39834e0ccc09881549dc7051c05981a282fb1ad409b842b0e921d2c3c9878b0ea61d0c771817d08a13cde35a847709663c9c79ac1a90eba0554375c7310dd53c7e0d58f1e826f04dc321842b09093cce3258326875f00fc1d74f31899a11fa797c5310a9d3cb62be857b0a013cae1bc80ff05a53ca63ab877d8efe1df2793c1a90966134a792c5310a953c8e34786970cf510ce2d784329e431af433e443381d210ca78fc6b909a61d641c34f1d873e15ac2804e9380863a4a194c37706510ec620383b09e37037c21a4f199e263c5e02981ee9e2b132c266842e9e2714e429a86aa84d306fc1344f118742037c2194f0f8c960ca236bc6bd0dad3c3635f83909e170e842194f0981fe0b6236cc1c10a6207aa2cdc37503660d6c1c845278a4e166c15f84e303c61b643b0432b86ee0caa783c3770c960caa782c13d02f13c0e35785b70cd13c062c485850a013bfe0de807104253bf677e8e1907aa37f277ec3e1079238c277dc55d037a01c41d582131df339fc36e4ef78d2e1a3431b4ef58202119239ec3970ac21cf47784ef3806e3bba778c1bd00ee084a777c50f07493a76287855d072606f4038803704263a741d247378ea21cda776c187032204b2775c5910b1e1aaa774c1c501fa03840f784f104f931a633c85d898b7316c634844318893b9e27784f10cad399629d8e649dcb1a7434c81e704893b8e23b84d29dc31afc3404e7b8d660e12342c0af014a0274342805700590eae03883aa8ed3143433185748e0314443b287690f061dec38086f51cf63b0a76fc5110aba06f40388ec9042239fc3784edd9d7e1aec3554edb8c3618ac3554ed980ee0842384c7830e113b5e0d88ed5816e0332769ced303fe07e46494ed39a2e07d465a4e279da614542888e269da7335c2868cd8886f03a421b42c386e2) (ReplayFast.packedGroup 6 0xa945bc50338c060a7459a503186f60dd412b502f8aba117a575c1cb14f31b4c2b8420994f20824353869515d6164c1bd8375205b02a412b44db80e2136a53ac30b1ff5296652c8033005e2a8252cca75006e2962104c20915d63f94353869506f60dd4767859304ad40ae0f584e503d240a60088e78a04f1c143708fe6a04b199c80e502386f22d247308b18a0430c2c5854a79841228cc53c501f807200cc52e501989ee088a570c07100e62c2c57a8b6494f308245708a789fdf1b342a14b858df6072a5b8c37706f22d8606e828096030b944fa4aaf86ee0de45bc8fef163d29e65578a7916e22e147f283c9150d2bf607a83670bb901f603e822295ef01c40484a7995ee29e47f28a7494f32abc1e38fe514f12bde55783d507c22d8257ac37706f62bce2b5808904452b86104837906f62b8427281ea95df15742714aeb946608222b0c56107d92ba637881ce95c32b8410441d183a20732570c37906f63a0400881e8955f0de41bd8a978a76017c0f84a6194c22a5c5da860317592a5e3038605178129865a08b450c022d22519c37906f61b62104caf515d608240228e8115ea2bac1048e7316021a7435386950a36164c57e867b15d228ca104caaf15fa14445708ae91cee2bd45758aaf041200d454b8afd15c20654580869d0812127c577803114c2000457b83ef09062bcc77884e9075d082657e8af515d62abc104828320322a5c2048aef15d240762888ea10da63a12574cb0115ee08243308ae8a0332b84557851116022bdc10482831eae1bd475b857508be2ba63338ae89fe30e947f887389603406457a8aea95d32ba41568b00a033406480dc0451ca94066557820905062bd45758407081a2bf45778a9715c23d5c03990178de23a0c1f64af587ae0f6c57a812114c1405603990138df240463708094a01f122474f500d80aa0efa805c33306822812804c51d1d25401e278854e8753146c1d4500586ee0de4801c0e90b5e0a02800c03f1d012bee28d83ac95c3157457d8ae09fff07247fec9b501213fee000800304261c0c1354fef8b4a09ea7f6c333137d3f9e038809495f70ddc1bd85550ab6088c0448aee95cb0c2c571c55d1dfd26d636f86f4923b05cc729491b923a246c19a892288a7115415ac52f077d08265578fef06f20ad41bd89a706ee26c45578453136a2ba41158225152e2bf457080351eae082c10486f90dea1b8475b837706ea15d404a8659029a0da24dac37906ea26cc1bb89b10d3a1a541978335066626e448c8681097e26d2229c503155e145c15b8aea856b0ad408f84528e3314741d7445388a62bd41bc82b5155e3fb42ff8fe706ee29840188fbd15c61c6457d8625160214542cc8ae51ff317047fbc7791fe31bec7504ae588922b9238cc45307d22bd2229c2b505ba2abc7f68fe708d618b4095847d15f6298410183d512c617a407c82c50e32114a15acfed0d2a1a8c7f88631056a2b9657587458a360ade0228e78856b0dd47f38ae51fda1a543518ff10c663fdc23e846b16022abc1bb83790886112c7de812115c6298415a82b703fe256c3a289629fef258417289c29fe7146c1d74ff195ca2abc7f68fe706ea3fc4172820115f6188c57a847513853fc67f88ff29feb168c7784ff395ea3f9c23a89609fe33fb4311812115f60f9c53047458e8a3cca7f6cfe706f20dd4460830715ca0b9c174895a9fd33fb43184fe79fce3fa27f7cfeb15c60de41ba8287051e2b9458083070c4e047c3128af514c20fa457d4fe99fd62b8c1bb837906ea2abc143828f05162b945808ae9060e189c08f8a611fd225e457a8fef0cf2134457b4fef86ee0dd44be836902ea12c457b4fed824618ba7f5c37706f23ef27f4c203051e2bec3128b009fcf0ddc1bc825b1f7a2b8a7f2c37906f63f8e02981e88eb70cd407c85e904b60b7c161875b1fc31c543934fdf9ef607327c4c5ad1f1119ae31f866a9fbb020c03c84129fb7052432a849c9d871ac47614fd9816602d40164139827604e47ebc06900ce00b27eac1310c7e0c4a783c3531e0d0b162f480f905893f4e25a899c84df040c016826f05ad3f46085846881c7039c07181a29f9f0a847b84fcd86ee04f40d14fcb827a0caa7e4c58b018210927e3c2831f7a35927e2c71f0e513e5e1aa8f969e3306ac78c4f0f827a3c3a7e1c5a50bb5154e09984ad02a915462a884e50aa53f0610a832a9d231a5c74882d69f7f02bc1a88f049f7b037413c4fbb8216119a7dcc10108cd3b0e2698ec30cd1126e1d0839f09353ed61f88fb49f6f050c0d14fb58d1a1a447d9c49f03261bfa390c6e90e413ec60c9849e9f5f1b8c39c4fad843a0caa7d5c03d00a200b27d4cc371a5207d46634fa7807e39527d2c4e709ee176a7d1c5190bb53e861c381570dd21cb27cfc21504593e7608084689f37079413a802c862b04c418a4f99827204ec016431586760c527cbc13d1e0d3e5634786970d013e4e2ba8f918dc61dba7c7c0af1e0a05e4340813b0c8e3e36111822c9f1717cc3554f898b521aaa7c3c56904453e163788ea09f0704c419981569ecb0d047b24f3586763cd218ac63f06293e0628e8e788ec713343b14f7f8ee21ca27b7c0ef1edd3df60218e549ef71bec39c4f79843215b27bbc10305b13dd632a84a09ee7028c04d802c9e6b04c425a8f349ee303fc16b49dd8082))) (q (q (ReplayFast.packedGroup 6 0x5dc33e48e78d4a1a4c2c990231742239c5e1842b099e28ea5e1d023174241345e186930d42413c21e904b175d413e26784cb1471413628e82b6a07f1334267900e970f40fc1e28b86a097048c3188f30a093132c4a784a9149d411e0ba84c2a08b132c2679043811215ac202503d880e40f2820c679098940fe26684cf07be0eec02a8a88a07b132c26783ff07fa004c2738e80a07713342658436a073133426584cf07720eec277801b080940de01c8fdf9fbe0e92529c4cd0996129c2588a46948313342658a4b094a294a473ca41099e13344734a4184a6290281ac3db16e5290626784cd148140ce1b386809eff3dfc3345023899a132c55250178b463c52552c0df086110de1d0843695332a947a38a98a01f01541dd5007929e2536253894c9ff719540a4832a977f143c5df4f6180be3d827afc6c10c6d18e635e86388e3f061c7af468b8d161c7c1894feb80e6156c80b4fd18a5e0ef27e1c6c10c5e3e8634f85929cef10a42518e769d8f192424c4e778932120c5114bcf8ad6100a5e0c3cd18ad2b7611b8eae95b31b8c3b78ec681ab01cc048406f8732035403786c8822f04a408b81a2959704fc2504ab78de20732559c2c703dd2abe163827c9527040423149fb8ba619f24f7c5fb1fa10fb6039855b1cee0fb24d8c03500622f3a4d4c0d7051609ac4d48ea08e1b1c3426b81cb0de239fc38489b08e1b099c7fd870d0dee07224f4c2a51f85279e104837906ea07dc0fa8307023e189454349e58b46278e2448ef09363099c0df84dd0016084a4d6c51700723a824d4c7090de125ee0d38fa0925b1894183478181ae167421646ed841206ec1bb837b03ba076c37686c90aaa01b41114775801609aa385c72f0f01034e4d480d3136101f63c18ac315261c2c496807d157e2aec55b837906ea1dd40918acf12f626b412d833113d926b65618123159e25ec55f869d06ee1a541ba89fb067a0cfc4988a0502e61a024bdc041087611145658ad301be05cc07a477586ee24b455f8783156e2b0c549870b00fa089c559830b06f226c4104837b1352034e0ea895880fb2afc55d8ab705060aac56e85130b3227940698ab300fa2b642aa877481a72aec1558add13ca16642898283157e1a741bb86950616278c06989e70b861dcc384826712f605cc33f8a0492f72afc1858abb04120ddc1bd8375135a27ec4988231034e0c0c4bd49e786ee0dd43328ad302e624c41a089fa93c70c2c2cc826b0e121dcc4f149e58892048c56749e38b86198c56c49e18816403a387c26b0e1e1bb24bdc20906d60af40ea81850e5a0ddc1ba897512f626de35b8388925b08ac549470b95261c2c4db4927855a0da2385c22b0e162adc10482b306ee0de455f822715660c2c4f4892502e62b4c3338ad88e171c2c55b820905660b741bb837906ea08ac55f89e1055e249c2e78acb13ce27bc21f833315a605cc49649e1850a0824159837706f226c418582271565249e55b82af0b9e249a385cab704120acc1bb83750bfe1c2c141828505122afc56e817106d2249c33c8acb087e2b4a385c5ff00822adc10482b305ba1c2c56e844308962b2c56980df02e603d411582ae8e172b644938acb0b3a035c21f826915a61c2c0b98eb713c217641568abf124a0c2c559807d13bf139c27b85d4924b0ddc1bc837513be27a41a0892493c3143c32c89e114fe2aca4f0c50f00fa15542ba491986ee0de41ba89b113660ccc48c492780822b6434e8695032a037c2d18435124e2b4c24f8af51566278434082ad02e239b24f0c37706f217641568abf0cce0c2c4f449278b46037c21a804106ee1a9c34a837902e603d41568abf124e12e42ea84e70a3201f42c98ab306162792493c37706f20dd449389eb066627824dbcab7152626dc1428bc0936f0824159900705ba1a541bc86a3136e048456e8633159e18144fa49b786ee0de41ba89b713da278c15680f1157e0ccc49547838f063fac55782a515b9401e1ed8a5c9fef0cec4fd4aaf8f062abc5498feb15862dc456c84f700fa2acc2ae90051596110c2cb828305422afc3bac6630b861dd475b8768978308ac55f4aaf8f062abc2898ac2955f1e0c1bb837915ba1694152827a8f0709643c185170a2a40d45574bbf874a3ae42b84ba589d2401a59ec3db14d91e0e819820906ee0de47308b711f7a13dc141829d05421e0c5508b3500fa07cc58581cb0dea3adc5a68b79167a2dd25cfc2530a992cf63318a7f8aba15ba3c1c37906ee3ef414180391fee0de41bb8fbd05420a745b884e909e239848028a7f173e2cf42ff8ba50f062cc4302812116ad1e0e2ca85ff0f0613a4278854f177d2e962a78bc080fb0ddc1bd807c967b40141bc8e61173e00e41bb8fbd0506082459e81f3039e1be439b83a4973f2e7c5d2843b02422ed25cfc449088604845cc4a7f86f20ddc7de829d05062dc42ca8e61200a40dc5cf902307b629fa811c5c107b62a3a59ec37906ee3ef414e828316e2165412c9023167a170281bc20903e607d45364b9f8bfe0de41bb8fbd05422dc4274859509e23984802854f05060ddc5cf8bc116b6110c2e19037066a25e281bc375130129fe53f8443151d2cf61bc83771f7a0a7480282592046110c59e503387b20ddc1bc903305063ef2819c37706f23ef410481f703961bcc36682090a4607dc2a19033206b) (ReplayFast.packedGroup 6 0x26a27cdc1c51f353f9628285709f9f0bdc7e7417d88e205f23c5cfe50f152d9e0d48b66962b145c58a4b0989522c22529c035039918e61bb863893cf0aac4f34a4194a6290282cc50f1d0926c601c89b09fab0cec7ea4f65834e3d92779c3931de51d360de874ca0af1ae41c146bf816e3a6a2cdc6bf0b35399e2658e66908b415c82c884506661f8a82cc33506821f1a82bc83310b60cec3e45055879a0f64666505380e2157410850518912100a825ce8701e941061fa80bb08413eee2fd8fbaa07b14ac29686aa95bb14c456e50018a36400281cc5e5058540ce09f849ca05f10142074ff189e613ac2a44fe98a821fe27dbc05d07753ebe7d783db079e37f27d7cc4f0786310a7c1c56308093c5629983bc9e0f1a9c34f84cd0212119c5cac05903452e365ca8f07171a0f346234f079e0e2e561ed8b949e0f2e3461f4ba387860f6471c4b9b9c0a0a3c6be4b9587ce0f3c7004b8d87b20f0c6294b8987c20f2469d41d1841207dc0f98b4480cb07d40e8806496fb3e2413f4b77899e02dc0d14b678952134a5aec25b05312d4e2c185009677021c2488402962b00e47f84b0f8d7618ba3bdc1b10ef63f5c2658fb6961b06bc1c84b0982662c160d4815695ff069c7c14af18b3209a2577c4cd09963c5421884e9002a39e20bbd00902ed2bb61c5830695d308547834ae7846e0caa036c3cd00d92ac626684cf1561298e81483ba80db01b453144df8062137a3c0c2c7060d01b681f8ae70f0201b45634ae7a07e2bb4564c053156d01b629f806c956f00ec54cc0c900d52a36163827d003a2aca53ec44316fd298e1f38a6294cf133426783b894c713342678a7b1e8e298a515c4cd099e2ce47a38ae68e1f06e438784e300062ba23c0c4cd099e2a6239cc739050e0a4458e473996660a2c58d4733808639e222fc3d1078e2db21ffc1bd0a0a2bba1cbc3ff00da0e5c4738a6715aa117c2688ad088bf239c8228ab514ce2b5422f8ac50aba14142b8876d0dc20eac515445f8aba01c42828393006e117c56f9023159a10fc7798e9d0e661ce439a83090e7e1b8c75b8a89012a15d455c84af0f01299e81e8b7c88bf0e4c225902f1d723bca1ffcadb00db0e5c473806d20720f345c4406d80da157401a88e70a1615c43b686e115ed01b61cb9045006a2c5447383ff08be2c4c036850b096a15cc3b786fb039a137c1008a6688bf239c8228a8d08bd299e5338b0688bf132c261406d806a142c82284cb099e01b401a850b039a080453e8b0687ff00d428590450996133c0a683ff08be2c1c10081cd00db1be437a86e11d6e025403684050aaa15c21ffc14d006a4114046869b031e065c0bc832b16120ffc37c8f5706de0a2c58b8a8916090ffe82286e107fe2a3620383d916190ffe26584cf07fe01b404a445f829a00d428590450996133c0ba82a7162629f437c86f50dc23adc04a806d080a155427384f70aea117c32c85dd162d29f601a84df14cf047c5334a2b94be1c645c345bd874a3ebc04a45078e12099a1cbca2b072e16f447385050a0e19641f6450794560e5c47385050a0e16f403984cb098a053456c80948b7b141c1cb8ac90b7a239c1f38a7d07b21c645b345bd91ce2e5c2de8b53151a0f9c53e45bda0462e342cb85050cc60dbc14b86f70ec2170c2de843d0c063fa2546d023171a2e5c2cb81b90732239c5788505023e2cec1008225039a2c3c57786f083c3148c02481fd03c1141e01a802f11ce2e6c52f4397872e00d456d44df8a16137a1cbcb5d151a2e5428388e715b6080c2858ab715fe01cc1cb81b90a161b240e680cf0df21b845d1804507c22dda5d1c0f5029a023a5b9c50b03992d760908bb3165b0f8c473450780e60e5c8118ba311ce0a0c283829d15b62cb40dc803516e6035c37886c915fe047c5464aff899a133c025804917123d1c57f45078506408c5d188e7033a1a845a38507055a0a945ae8adb05ae2cb40dc850b006a2dcc06b859d13521bc4364830b0e12011c58a8269056640cc57f4507968e0a0c8118ba311ce132c5e285070b2e180c56d8b730dee1d842de86591cef03c42624ba182ea132c8204b9ba07e0f345634b7d87b22b12558cab11e8e2b1a526c1ab0d720e243ac8f32947b0f344734a2b974228ac51e8b7d149a2e1e34986a12095293681186930d4218bc26884cb176e2e6c2208a4c96fb28ac5d08a3d20462df426684cb170e2edc5d384391ced2e1e4738601173611045c34b7d8bfe3cc251ec8e7172e2df451e86030c023fa659d812317212df634986a11fd128f65cb9023171a11042678a3c95e3133426785230a422bc47a38b7ca06b048c55e5033846e07a273bc48308e2291a73ac4cd099e2c0c7a38b8a949b120c5264bc381ba09fa515cbc320462e743528693099a132c2c98a2d145610ac5124bc3811a10525d7caf91e8e2e0a5d0c08d11ce41345d08baf16de10442678a1f11ce405c5ce80730d4a1a4c2668bbb178610ac2c98a2a9787156c2848e7507dd2ebe5d08baf07b2405c046869b031e065c2658b6b090639dc25884b3145e250c1b38178975f02342084ba1a02e2e345c98b67087e023434d86930996105c51184a7095228a48198940970f120c8274b738a163b22544c5a501ba0a9413f48e791ce2dcc5d08a89170e04845d74ba191ce40d20bbc69b0d26132c20684c10986)) (q (ReplayFast.packedGroup 6 0x32ea875c3ad06ca43ac064910b838608b24bbc90b12ee0ccc4bf51099102221c215887aa20f047c1d65105810a0c7c072814aa20737b41ec8dd68b1b14ac2c64a15927612a450a510180a6438a869c087092e052a0a2c14521a543c66fc8d2f03ee332a852c3651e410eb612983ac97ef2fdc878820303ea350229ac53503d5353e10a90d2997f345460c81f51965210e42183330fbd0eb61d68249213a3b5c8524bfb8ab615746a7496d932225fc173896c97cf2fec65f910117cd2fee881910103e62fea881cc2903ea3482880c1ff03f23272873cc6117ea07dc5f04ef987563be48294c6ba1ce351c67681f518d5439e8738be703ee2fea873c20321cd42f661183e71b8942ee85e90baa1ff06ac0d489088ac30f841e48e3880ef01dc2b04c5d889610fc62e4bf797ee2f8c0fb8c66921f31cc0fa8c7686b7129448741b5836a0d6c78650fd83fe07d46914bd183f2327a5e4cbc903ee2f4287dcc7303fa31ba878cce903fa3262873cc9d03fa33b25e9d0e717da2f945e981fb17b12fb65f6820103e62fe25f6cbed184d439e873820503f207fc64d50e79a3e323c0fe8cbc9a3f080c0fa8d1e8a13143c2848cec9c47142c28885171c45438e29a8eae97db07dc5f64beb981207dc5f550998ec23e762cb85c29e0f3c1c61c8bdb03ee2fba783cf07199207f46484f0783ea080c69549fb8b9e153a032c04900c90eb605483ac90cf308c65c81f51a3518367ce847e875b094c1d645cb8d321a4433e89fb0b963cb21d6c6990d22093c1b288c3049219f434083ad213a16c42e585cf2132219c875860c928b0ccc873460d814a032c5c685331e0e11ac5088945148a26540d3854105e218324b8c9711345267e23d899e9e0f0ee478a90e321e212347834a318a8228c287cd0f903fa080c64550f9994a07d467f50f7a1ee30e41ec8c2ca1ef0f9c1ed8ddaa1eb39a409650f38876112462e50f19e2a438c00e84348b5f156c7ad40e98b5e03a220dc41b08253ffe0388ffe9f2715740388f93012143be2878e26a1db110c58a50eb8d321a4433e89fb0b962d4a852d0c3214943a62548a22a14b06c485280cca1cf04c44bd50e587b20f346cf460d8d6e18341c450e38d3e14cc78190b68583179416050e18d221a7c86fc5cf0c6143762e78632941306240cc80cc92ab02a42094935842a04f41a8832a8e431c8419a834112691c864aa83331411154e19b873b0e42154a86dc3671d55436644d88d8a0731a9c35285650446431404081a29d8740e40c0c181062527e62da847709623b0a385c33913f11836385860ca1af23641a188b891970d9c34c8691097e1a0244dc89b113a0cec465493f866e0ce449f50d5807602c244dc3350682226a869c34d0655434609e8351065124de34c893711863cb2074c0e90869433e61583c91b55230e1b289fa912f230c19f8341112d230e453833d118543361db8060a1970f2471950c9802e009405850c78cce0d1a75acdaf1d6a3712862c0852171430e27a84fb0b1942761ce909ca183169413e509d873e427485fc0b70841419e35b9066989f42fc1f383cd189d42fe63083cf1c6142f685e83dd07d230b285ecddb07be30e285dcded1bae0f8461a50b98aca088a84cc519213142de29983b8a16b139485a4a139c5e392c1ea8c5e926f0d942e58f2088e70cc419e833f126d11b6509847308d942d6273858ca0bb0cfc82e509d89e64272858c6a70d321a9434890b080f701ec03c81a2a167004407a506180b20ef24cfc46f133d286e82d906088db11b450b4a13943611e450950b19e2607c2857c4b3012d42b6076802c8c1711ec30549c9894e2722445c3a11fb6222a855c1d5058942a6295854ca14f007c1de50a581da03cc7ec50a381ba2472343c2f70d0d428627884f70b19427e16b82d5020e3aba305c6af0352182a84ec4f90b190556098833702a9426e0e081c505a93ca6794860c8c170d0c25a85b70c16134a84cc52b0a912d4e2c38b529e071194230810907791a1e1388f708c2333741e48cd48c1b1844343860c8eaf06a444e46898b7216dc4ce460b8eae1d543be87710c161a247814a35946a16e44e550978b76230284ac5b70b6a2582849cb891a692e8e5d18e25079a38127b1c4bd1ec5114608582da81f303e4228509180aa1082847c3c319a942365f2828f1829422e35884b109a5422625a8341012d3bf60c882da9bcf3bf46f3508787c20f5466643a580720e92842c6670cc6373a841c149028210d2840c10b05b141fe01c81cea0fb11e42da86109c6f31ac71183c91c6d418e0729062936b1d2c394417b806a05ec57b4093806a024c0bdc9b50399056e316855082b305640bd815a93f71a6434889fa92e326141738970a0f7016c0f75079996a41de1ed8bd8a0eb0c142a85073881a3952838c79305b541be25c867aa0db41b41f283d717b941b65f083db19a141ae0a4832ca0d3017c7575067870a1c2c3074de798c2379c621506598ae31b41e38c4a88b7017422d83bea0c70c6413f4f339e66418c5ee83c517bd418e1e983df19994186095811308cd337e5f483c919bd3cce5f08cd10792336a701c0dd04f91d3673f874c8eb30f541f08e02812f3ccc3ac90568127025c0008092a0bf01547e8505d8b6e0bb46ce505b80aa0ef22f1c1c10bc50196018806495d7144457549a98b3a) (ReplayFast.packedGroup 6 0x2c2c579822716ca2dd4550855b0a223d5c5708f5b0df20cec80841d784c6082456181bb169a08941158b0b15422dd45708f571dbe1bc40eb81db03aa1f9c36441d7958608ac5508b751eae1bc41128b0b1dbe2b8410481bb06f2201c36481d712ad098e1bd837904122b0c36f81bb001a098413189a712322d34112822b16162a845ba820b0a223d5c37884e303b2255a48cc6df01ae2da41ba837904c226cc34e83770d2a0dec197830b066a246458589b915e63d8c7fa867c8dbf0ddc1bc8fbd163d1b3e8108b4c8d17144453c90808cbb0ddc1bc829d04f1196e2cc8b788af30acc58f45258c463c2226dc03d2096058474b41b9928212d4514404980922b5203acf911fcd012602488e700ea2e0c81f83e7150901d60248a3c80db13342678146809714c42a64049809246048958b6e809301248c08b6e80930124542804b00da400420a8aab006a41145898bbb00e2144475e80750ed902460388ffc80eb1b84048404b9556012c5b78745072d012e0248a85155600d428b81cd0df21cdc02586a1099e01d45de9017173a10ec1cb8bab20be188c3064075888645fa025cef317750126555804b177a145436f8b93009200d40e686f90dc241141d58b128093411458980711d86145402480350372295c26684cf03ea2be47a38b83072a1b3c0488bbb0dba15747c984db1df63be403a84e30cc6197432d8f5704ba15e4292868a8dbf0fac03181a1031e133c066841511b5012e36f8049899a133c024804b175d1b7e555869b032e2cac5c99045162601c48c18b6f0a3a405c5ce83990d9e033c06b86de9657460c8c38b6e8dbf2cac0228a890b4a0a9407a832b06aa1772367c03503721b3c36f8090a30f0fac8c2c4151ce5460e26684cf07c20f2447381471705460626783d907860f6c4738b8320be2a128bfd023173901b647381f700d93b0e2cc8597165640ec5ce4e339c66110c71647158812010c058471185c6096c31f85b70e2a1c445ae47158e2a1c74761474b9f1e03046704137895604da3a1c74b0e8516261bd85890d55051e29783b88287051c0a1517d81e213228add15b084945ee8ac850107f6127a8bac1491eea10cc8ba517986d23dd47ed83f1099145de0a491758caa0ca2883c305220d45ce297900ca2e314642c9516f89da13fc2ea516d8a3217528b5c587076a109274fc40b1d3d45a60648410a2cf0c1412b4143828600b28b2c6c10d56448c8ac51638afe42a28b0c54f0b2544ce8998500a2bf15fc78a86aaa2bb107c210869f22b7066423444a1832612827d8c41f08421a647d84feb9fd63d5a7bac1491ee9456632686510a01455e2bf86fe9f3b14542208665052e3e728aac6bd0cf5454e05b8424a2a314b42f98500a29f08dc7c7513f80fe44fa8a6c6610ae5452e01a8730a29315fc8a3c6c10b25451636085ef0c5d450e2bf911ca28310748304e858eca3a1289fc17313b93d662ae8f58a27b13a42728455077e0074785509780f201fc37f4fb9880e406a09ac0df005901d673f8075042604d43644b0d897e2c32218c48d086a10c42f98fb8a10f156c1f74ff988fa44ba283c1f30566072438686f109ba141a72bc3790be21aaa5e7c089179d338602f8ce09abf151c2a285009ab7395c0f84ccf9ab6357c1ea8c028c23333c843861099c314ec1de4ccf97ca2f741e38bde968717dc233489389de139c2a7487f9f1209ea43ec5151ff120766098c11078a303a408c81110fe224c2dc881c9023289c43e85b71021289e2da90968b4f16ac2d386aa93a3110466749cf888633823c3ca29138e16dc51345a18a6207ba2a9c25b0aa50c56357863f062a1e1c334459f8b42167c35549cd899a132c26789cf13a210ac4e64b4196862d040d1513b8bda17ac28051398606154289bc2ff0f2144d635d867aa2670094201513184122b3c0fb8baca25f17bc233512d868225ea895c0431ea944a61dc90b7219f14dc35549a58d122692865ce1d219631926dad0cf1b69392621f844b1c91449e07780eb06f63d140d1813b1edd2696460899b0b762692892c1c10489448e00b801f00d5448602c83baa23f446420f50a789ea429a88ec06b009e0154212511b877244661df80590dfd445e02a806a961b0d9c34143598ace0ff2161c35906022c320c0c72b0e4e1c5c38e81810585441e0d98390a1d71a643468592a0e3042c7dd8e8f1f1e41c2870c1b306be3c3284ec3650d053c562a385451d7d27ee00d840293e303fc16d49eb80da239a4b8c52f0a99254e72783d51c65230e19a89068f1724244c4833b12e90eb619a895286b712cc1ad41b58d321a94348869f220e0eb40da806711860d944fa90e1075e27ec4f8878b0492094c84e90eb1e2a3ee487289eb06ca27d44b850e5a1ca369c1e18db282fb12940be414584360512284c5170a1142062888a528d0f17d43434f638c923d8a834c5fb21013e3e29d90689e1f0d547874afd855a2bf2506c4bf1f1d27ee09083ac93eb1a64348852b13f619f24f8c6990d221a7c7b88fcf054a19f24f5c99f08da0b94178847513e925b64b689f113d628324f8c2e505e227c24f5c2e913d527ee2e989fa92e3444c4b85115a1ca0f5c6d34d1b9b8a32e40fb8d1aa227444c10081fb192d444e67281f31a7d444669981f319a1443e0fd82011931443669181f71981347668e8dcb03ee)))) (q (q (ReplayFast.packedGroup 6 0x272a0ecc0951732037c5da851506ee00241bc8fbd164e1664145832f0d3a1a541bd891d176219f45538663137e00d439881d9103626e44d582610de21bec3768b10812b2ed41bb800906f23ef4593828b065e08240cd869d0d2a1a8c1bd83750852119404a8ba9176219f433189bf138a275c4ec83330856084449189db15e62b2a04ac515065e128c3328f9d0cfe26e44d5877903aa2e12004c2090336067c0c68195050600245939005173202545d481df16ae0a741528acf16822ed40f98f9d0a2a2e143bc41df80120a84593409580122c9c04a82a116ad02560048b270016003404a8e9516e102565538bb1012a2ed40048b270506002c00686630a1a01145b88acf09d20ec42d78b8e812b00245938283001600341bb8379201214742d28aa705022b3c00a83b117623fac5c74009959e0024141809503be08465ab8b110616002c00682090d3a0ddc34a8bb1045a3a4c288855d2012146c33e8bb5175a44c42cc86630a46211c38741df83be084401a8aa6842300245ab809516220c2c005800d0412066c34e819f0d2a06340ca8211055639cc3408b41015e197a108c1df00622a040048259023e0aba0efcba9031a00245ab809516220c2c14182090336067c0ca850716820aac5da85990e62145433286f70ec21c8c2e184b3068d025604a8035044e2a9a04ac37b06ee2bcc5c78bb10ab600245ab82830a2240947508ba90dea3adc04a876917690256288800b001a40240078aa680132b3c104818d032a066c0cf82a7168207cc15982ad176a1454005800d0506072c3788e6f0e122bc400481e30a462eb47f9812c80172ec41bb800b176a02545448b26812b2b3c04a8e7f0de2143c01c82111d41025656781df012a2c44287803904223a8437b8723045205340b8817316ae2ea418590c684530254588850f0072084475086f51d6e002c5da8a7f0cb208a45ab830b0cce26a47728ba9173227945c7422986ee0dd4493421183be0254588803900162ed4287819b06ee067c0c6819506ea0a0c145828716ae2d040b8836913ce19647ac81cc83bf0254588855d0a1e0e4c1048aa7006e01c45678211029a3f9c36e86e11cfe1be4571905303be3a82108c09516222a9c56781d916ae01c401b855d0a1e0e4c10482111cfe2b8c82981df1ffa3d5a0efc1bb04be097427181df0d9108461bb83750de21d947508a7f050619641b441d995ca0a2c73f86f11ead025604a8039159d02561128b5706f60ddc5798b8f00162ed42878227154e2b3c007c0730ab60a2c7ab8f5b0de21be474186e107de0254240833b1fea26a45cc400b86ee0dec2bc844317324014593865b159e099c5ab800b16222bcc1148b8f1fd62a9a005c26716ae2b3c01c857908962ea42218b9901be4014593865b0b32143c1c982090376157475086f11cfe1c2427186cf15e2002c10881d90456003c55346cf8412066c0cf818d032a0774159905316822a9c153891c84cf2b3c01c857908862e648028b270cb616642d8850f072608240dd869d06ee1a541bd832f0cc60dbc33e86f10dea1c2475b9059171e2bd4588855d0616099c27181dd135d197e15989248cb70a3c5674579959e0ddc1bc8b15050615be1478fbd164d157e2668f8a8a4f08f475744dd9d0e03d40888f4e89ab00f409a437f8d6604cc257897a86d7139427885dc868b0ce438842678b320c2c13342f589de13dc13f909e857342544b342698f0e289c51a426381d227ba106d16f055d081e0748ff5055d076e518898e83af13bc273854a839338cc6fe41bf89ea13b42a5414f89ca0efa069c1c3224903467dd8f8f20d1033e2f882d6811f146c771400f8a2205ea006c36b04122b0c0698283001e2d34112822b16162a845ba8ae1029e2de4047800d054e2cd2006c55d1eae1bc473f82130dea3adc37b871b0df21b843848edf046208cc288803503e60032047c00f169a034c1508b1e801b1574186830f0b320acc134800d0012034429380cf011e069c179414f801e2d3415680d2819f06143af856f0d661abc17a400f81a60a0c561820906ee0dec0078b0b15e6089c5b28b751542156c2888f5715c200d47ad86f90cb2198c3708b79012a053419d82ab054a24942bc8b34801f0cbc103800f06162c7c3c1806f811a08b2007c0d3037e2c7c14e837906ee06fc58f900316d20e645618783006a2b840698283041206ec1b58b3503e6072437886f90dee39fc3708723041a084c11982310abe075c0ed82bb0572003c03780cf050216945bc808f029e06143af837f0cbe0d120ebcac304122cd40f9837706f225a20dfc0d305062b0c10481bf03ae2cd40f982b30396135438641d7837e034c0eb876505562dd45bc855d0ed1075e069828315861c2413184d509ba3a84001826a837f034c1418ac304121bc438481bf03ae2cd20dfc2b30a0e000c0df41d78de2075c131c7091cfe034c141821300160aac32d826a83af15745ba40d3958608241bb837906f61b7c0eb8263169a0a2c069426383ae1b7c561822504562c2c5508b7515c639fc3788f5721020a3c1438b7913ce2cd20ebc6df15860ddc1ba8263154200d40eb828f05160a1c5bc8b4d166a279c1128b0b16ea144484086f90dea1b8475b86cf06d2196453f46cf844a2c2c5618035029a3f9a131c22704561b3a0ebc6df15860ddc1bd81d70616) (q (ReplayFast.packedGroup 6 0x358c14088231b1a0d14185880b06c635ba161c39f074205543a184c115961a34438844d10c204dc3da802b0f1a03fc16182fb1d211e361cf83a102aa1d0c2608acb0d1a21c42268861026e1ed441183450586202a3a1c39b073e02bc20941378c7e06ac48c40f981f21d0c09b47418e820c5618a886a8e830e741d089ef0e82113431f88710f1a27e40d58aab0f751e3619c80f110291d06438817d0f7a26bc436415982b211360aa889082b305344cd815910d6056418ac9af0f71056627e84eb02aa175431f88710d5e0cec2da83150cd21e3c374878d0e8221dc0a6802b003203d422681591e720a0c4b487b5060221dc3e8812104991f4601b839d0fa23ffc66f47d19e862b3c5e94755a2ba21d20aac7d10742399c4d987cd0fa226cc4d284a310e221dc44086b503523c9c3aa86e702aa202c2cd888e91031f444d988608fa322043e882530f791f4644087d11246203c4388877073a0e84430817d10c627bc5708822901f129443047d1910221c443b839b073e1f4440787d5158612a43aa86e70826023457f8922901f0e6c1cf880e8fa30e6c1cf87d1101f12fc20747d193561f4425281a910ee21c456187550dce05544d5888f0b36203a440c87110f6221c0be8881073a0e7c1d0915d10dd03e621580f895c30b9c526488f9e7a1ed2438c871111d25561cd839f12a921c64d5887095871ad45b3434b86960db2448cac311212b561c58f06959f13ac279854e958726ac43a4aab849e1ed2553c325064e061c346839095430b848554a9984560762364c6c9089210ec6e040d78b3a035a542c3e31c0121de237846b150a11d443b4a85873a0e845494a819f8a3f52503c1970d551c0e28b907e84d717c416a40d781ae0c2c13587031dc91dae84c876a86db04f4192424d849a0e741b6837187860f64718436d946a008427584f300322a02179c37106da0bca126c24d07360e7c7048cd1140e2a64644803500e62a147fe8ea0950b0e6c5424a99946a008400c8a98940f0a0c51a839b140e047c6eb82911b452a162888e1a95032e7c03549a780d628d2126c019004228d4126806a8feb145c81b424d87360e741268cd10786336a126ca8109d613cc1ce8aa1150a1fd42a686bf04aa1ed412689a7087e1fc41758b14934f0e741d083c31c5909361ce86bf07361fc4888824d1e851fd65428aa70fea0f344d347f5950a0e6c5558e1904021fd2555c3c3154f0e6c1ce83a11bfa38b47188517007210fc1008fde9543047c51a4a8587360e747518da295030e6c1ce8e17078638ba491c2510f6911ce491847294af35ac1478dc8947b093c03541cd8062144453c81cc946b0e6c1ce8fae946334fc0fa8ce4944f080c0fe8c96940f00ac00c867e93ff092c4f3cf430451279634b868d0c65276635d90dc937f0d740ec49b98d2e19f2427c06b17191ed63da839d073e42fc42740a7873612fc0538418936712e44d249af873a0e7c85f49ab873a0e7c497490fa1f6080c48749a787360e847258e41087e38623cfc4b3094a1e7c24d87bc86c331ac5fb86671e0d06be0d783611e1925a61238968934b0e7c1d08ec6933712d425887d492d3213c2c5839d073e030421349339c7e385c2218e4c893704fc24d49278faa249c1cd839f082e2182497c57f083d24b613680ce924f02bc43045ab852e32b2217c5ab085d24960d68fcc92470d0404a4473812a11cc7f6491b88f611d44cd4919866a27e2423c015002605940a5481b8af21e4c7a044958d5612541c948078ba218d23f3c2d90f0f14dc2fd900c8eeb0bec795475f89721012398c08708091c8e84488948e230a541488dee8e1f1aec31b4489891213121d6c3ad12660d0450343ad86660eb2082c1050cbd1c3634f86910c6d1426711850919ae141466a46ed8b8e173428046df898a40ba05cc37b0172021c0d146cf868627fa364cda1087a36aa33fc17501e9197e2f784648cb722b417388aa8b870c2c3ba82128b5f1e4c7534579820217bc23e84648adf0ba44d945498d76457a283cf611f91138e07f907a88a317ec228449d891203a2214d02715c50fbe2a3913a8727169c21a434789e213a42a442678a3a1772130c283134909767538f4108fd08a62f89136842315fc1db842483b31b0c883400b89ce13dc2ee400980162d5c114825d162201c456781d9006a404c5678bb1001208240cd819f031a06541bc8375042242045da81f3226224b45a0425d801608945ab41d99762002c5ab81d9045308ac55341d9959e144434e81d900120dd41bb800b16ae05341b486950cf608a432c819b033e06340ca83791eb615d43b78fbd0df62c9c840828713ce2d02108c2111ead08a61bb837b0aba156c5888af3171d07660a681d9154e00241ba837700162d5c1b48679176a2ec42868659044a2b3c58882110aba3d6a108c00906ee0de42b741d9801608ac5ab4095923611cc49f892e8017002c567400f815e05e2005c37700120de47de8b270016003402280950a3a07645d4900907622ec45538b8f0a2200d400741d98016003404a851d06ee00241bc8fbd164e0a2c34e8195094608440ec86671761084619781df8d3a1a5434041d9894617744eb85a3094a12744ed409586ee00241bc8fbd164e0a2c005800d008a0cbc34e8695031a06545da80951732037c07a81d9175219fc0bc8665015e) (ReplayFast.packedGroup 6 0x2f2a3dcc1990489034e060858b01a503e62f480f88f4b200412987a48f6b07146fa8cc7051e35d23d8c1c503860d441b647ad815e442a3d3c0a504591e8e6978ccb03ea30f2269c14909a51e7e2c282448f1f00640d880ef1ede3f6404c80cc8f1b006478a8eea865b09d4196475b88aa3d823aac6150c3e1aaa326c69f0d2218ba1cec5ed0a7904d600c80bf017604d41ce84ff1edd0e760e4839d0c991d0e01f806a8e831acc7bf83828c9b15fc3608593003215fc05b80bf033e133c30d862d1db615142a383bf083e159c8998d5f22ca005c74085499f5e0f5c326439d8032072409a857f0d82164c2a28547073a0fcc6af80171cf202bc20c8175221507262bf86c1016e067c0cc84cf0bde15e47fc86ab083a072400b84ed1de239e4245840f0f6d072600c8135017e02ec7b74135803215fc36080bf0176067c26781c90bde15e42d387410e861d542a480ad02691d5601484348e870724267857f0d82067c2bc85a70bde02dc05d89dd0f6e152600c86c1099e067c2bf86ab060a0c0c2c982551abe15241b4856904591d0600c819903923fe41da84cf0afe1b040cf85790b4e17bc355847d0326126c245865122f6357c8b891448ca70cfc4a344f3844a0cb212ac0190c9e194c6af41c9803215fc3608303033e133c0e485930c361d042a441c98afe1b042c9801909e609542bf82ff017e0c14181819f099e18b476d8545073a0efc1f981c90c9e357c3a0c017005203d235fc28f10f913e61f284f88c9b0f941e58c3e839315fc1b480c115e602dc1168409081602b488e81c907ca3eba27ec449087a384221cc447088a10e470a41c986d213f40e484b3012a30b42228c34839307240d484a9142a27cc5238a4f13aa1d6c50144fd98be13e61e58c5089e709542bf80bf0176067c26791491db615141df841f0ace100a12ac01909360954328864d1abe4522275c33b1389095612a857f0d82067c26786ab0bda0e72269c1c503861954196449b8052005c226c30301e90e7e0d387b2873b15fc05f839b877e107a12ac57f0d82067c26782551db6164a12ac3fb07e215fc3608305060602dc32686490caa0da42c980191abe0936864910a8393245c4a5892b121a248449d8aa11fc20992015c35703b1009e18281ae80430f546cf4019849a13ac26980210056006401384f9073a1afc0e4887707360e7c526885d094645a422640278f6a25a401084f303de009c43b839b00320e7412a87ad00d61e9c51a849b03aa18b45f98bf9078e2fc2126c7bf073a0e7c12644f980d6113643b8a350392009c1cd839d171a18b422644eb8ff61e8c1ce84ea89a70e7426987fb0f4613ae35f87f089a7008401584f303de134c3d684eb10ee018c0918a3489d7072443b84f90f7207543d38969149a128c3cf44d384a6008401584f303de13ac1cd839d0a9a20b426981d50492200a27cc1c907360e7468c83c91a2d134e8498b8907aa34c224dc1c907360e74226cc1b08570f0c60e43a1983a0f1c613431587920f846d9402b804e08a418a802b13fe009a18ac9691e8500ae015802705fe0e740e4887709d60e6c27981210a9a3ad2015c0271e820bfc1ce83a113de072443b84fd00560e7c43d842b22123dd413f80f1062a42bc3ef442b83920e6c1ce83a11b5a36841e48c20862b03fc01382ff125a03c442141c9862a009c4f381c8862b13ac18a84f30a9a00841cd8019073a092442741c9862a07243fd82e510590c564d580270392092c7a182290fe20b9441242c398ae110c626424da17e21ba0e4c7b50042006451e84eb124613cc2a6839b073a2e320aac6bb21bd04de1f08d60826717c416c40a78d62134a013c027073a0e7c1d080a7026e20dc0e487cd1eea203c099413792aa10aa053c42b026e029c09b8027106e3c3c43b84fd00560e741d0824d08fe27bc161413389860c5408084690d1e07240998137004e20dc325886102aa1a0218ac877074211fc18a8e3e885721dc0108019085611fc4d3442b88563fc4010839b00320e74427442b873a0e8408084690d3e1a3c27584f322c10c564308de90393009c1cf83a1106e3dd44324137862a13f427585d5026e11341e1887707360e741d0842b0391113609b84fd09d6175443b839b073a0e8422183c307b607240908c4c88570f6c0908c56826f10ac09b80f1102104de27e84eb026d10ae22684fd09d61754438839b073a0e7c1d0849b09f21d043a185b50fca222c2568e1108561d54442474387360e847108e1509061f6c25b888a8e8313f427585d5004e21c41cd8849107e16d42558e2089f3009c1ce839f07423dd47d8883a8937009c1cf83a1098a3dd441d89af0f61113627e84eb0baa009c438839b073e0e8424d8e071c1a16d42208811109211347ba8e7689370e741cf83a10936110c1e18e28893713f427585d5073a0e7c1e18e2a889b0e6c1cf83a11c1638ec2218e3c868b192c1a98f20858703c413e415984561a0a0aac871065e3cda09bc5d507360e745678ba2804f009c0ac8871089a1f5409b87b504a21f7a013c2c302b20d14493849b10e2113427e84eb02aa1754184802b004e13e41cd839f0b6a12c409b874112d20a041118d8d1ac60c2c6fa817108210d1624d844d09fa13ac0aa85d5061221c4015802709f20e741d0886110ca203c2da813702fa25a4431822313de))) (q (q (ReplayFast.packedGroup 6 0x1bc78e87c7049a034c0e08233108220e41288253106608b478c808d21921cb4374873d1612349c1f8883c80ef166c40b4025838a07040988d0704b60934069820b03820934648806f0cb200940e1822d1a5a14442ba87650ede3a0c37d8077135a3a846938d2500621c540648bee82af3c64383823482630934069820b02fa01bc32c8373038a06dc11981dd02ae32a40bf820d0d723c64393818502620c443cc86ef1af2179c288851e830b3c64393871d01a607740ea83130c820714654806f0cb206dc6bc85110f36147a0bfc0d303aa093c3d0415781a60754118823306e60c3415e86b902ae09443f6417d835606a43e4824f0f39055e35c86b510ae076444640f7838603dc0ab822d01521e740e281c300de3c7409887ae82af07140e1806f1e3a20d409887ca81ef1dd419c837f01ee3c6439686e902fe05460e1822d011a054207bc775038a070c0378f1d01ee1f1c41986b9106a08b4046830112f61af425b40f78eea07140e0845100de034c1b9822f0386061424282570d7a08b404690c9096e0e7c26381a902ae1b5437380f70e520b6c78c8f950be2214c25c885910aa05f442844c7838a070422887c90fae3c7c23882290fc10e7e3728727160a0e7a25bc06f09461a0432487a4890b094c27681c109ea070c11680c91e0e08a42a5439f9e321f220c2c7ed0d7243fc3e1806f01a60dcc0e281c103863c64396822d030a023407b894505b6128c7ca424d849a09443fc824d038a070c0378f1d049e210403780d3038a07040e1859b0eea1ea441581d504b633ca126c24d0673215c12987b2849b07140e1806f1e3a0ce4126834b84a61f42126c24d06720ccc3ee4339849a070c65181c119ee034c11784ed09ea06ac78c872d0dd20ce412b87f903ee2e7c6ac43398386094c116808d06960ce43e1434b8386007c00b880100d63002126c24d038a070c0378f1d0f5d09360e281c300de3c741298840841b034c0ea87ec80df0934037820d04a60c02037c24d0f5a1e743e0820d0f660834037824d0f5a070c116808d108a1ebc7b2872d0dd208341cf833982620542126c24d041a212a126c06f06721fbc10680d3045e095c0e1822d014a2114126433990d201bc12981c3045a43240a68339066a3c6439487710c7e0cd435984850cd60d2c334448789da13d42a644858962217a1bfc79d04a61f721a5c1c3045a16c406980a502e6331c6ab87b50696082c575434b803e070400b8d29198e07d40358c3686731f1c05788348603034c11781c3205a08b2126c4ed038213d40e1824d045a03242a68f0680df08340e281c309a60c9c19283010c7604bc09e806f10b61ffc41888890fc60b9419c834b0952121a1a5c74f0e5e36ea19cc0d300de1ffc180883103aa083442d81c503860c9409e87e309a6222418484ed03820fac116834b067a12a41bf8339193212dc73f876520b23a4c649433986fe070c269830909fe13b40e0833919fa12147498ef119f243b467d415382a63b921a5c1c1038633dc6488d2d06733b9428881539cfe3a12037c1c503860c9409e812f0602083403783390696054c3e484c7038a070c1938699064a04f41f581930dfe1f3a263c4d30fb2129c13289b51eb912de0e081c319163b9464a44af806e3f9a0a9c0d3041a07140e18325027a01bc19c8301069607542698341068621542578153045a0dfe269830909da07040e18c9d1a02350c1bf8d3d1dca39fc3788e93135a34da0a9c4d3041a0d0442a84af0686070c331822d090a054c1cf84ab84a6215a242c4d3061213fc0e280290382070c6458cf319fa340c288900919f200e44d4843519f5054e0e1822d09a60c240e0815319320dfc39e8c9486ff006427f84ed09f613d41bf4153803215740e1822d011a134c18484ff038a13b427d81c109ea14440a98d0d1a26402468489ad0de239fc7728d0b06ff102c899415389a6083442a81c503860c9409783270c760c241bf84850e9e1bac0a9437f8b3a29d44d4434b90420d043e243398fda0d043e1406f841a034c037833903aa0d2a037c1c503860c9409e830109a62084414806f0f890ce61068339069707140e18325027a134c3f687f70f8601be037837e8673083418484d3038a070c192813d038233dc09783390f921f6435982e507061cb4392834b0e7a3d721a5c4ab0fa50ce62698339096e12bc43c4339841a134c0e281c3064a08b4046812f06722154359912c86730704694820d09a607140e18325027a08b419c808d025e055c1cf80a9098d0ce6046837f038607141928193064e1a6437287490f2e21341f586fe841b093c1064301838a07040e18327064a1a5c77e42d585aa0b4c347818983120e42106c7c10f42083412884ed09ea1fc40e281c306021fec40b8339068621041a587dc841b076410684ed09fe175c0e287a9023e35923bac1c503821dd2400c1c1038633dc0fa8ca28ff7076410647f183b2152a3f4d1131a351f960fc8c968fbf3cac3f4430183822b545e9420d838a0c042cd820c8fb70bdc187c1c503823caa15fc1011ff10af618782bd057e3aa23eac6bd0b251f463d987af06661e723d2c7a50fb212943e947a5895212cc43c40d38f4a092406947cd9fd22232069c7a5049613b427a854d01a6429c27680171cf2448c5c647bf83821ef64878bc9178d1eee63a8c7103ea) (ReplayFast.packedGroup 6 0x26720c0ca19099a292c4eb86b90c8606ac0c089f7033a1a8482b87270e3a1cec12c82d705b63d04383847114a11d261b3800e8e7b2c942278b228e0f074c163870713d51c56556828f15351c1e0918ad10e0e18942ec400f84b6128c0c78197001d1b9e26786e7094a129c51f46e7899623cc25888fa8bd3132c82784b114a9096e34d825b0d26128c340871484b71b9c1b38714830317a416f825b03020e12383c707176d1ca681a8ad08e2b132c3764707851e2ca237cca2d094a2892376c6ed0962129451746eb8dd6251c25389428ddb28a42538a228dd712a425a8a2e8dd327244e546e789961b9637284b321d11b964a184a512811b8e2cb859916d640ec59046dd88ee3c9a36ac2d905b60bdc13f42118b9218ca0e8c1d1042117461048b5b03ee2afa0c4c6c30312033a2e4c5d10b9200a235fcf8f1f751ace295851b20520ef2357c0170f4119ae324906e8cd317bc319465d838a07043ef4641802e1fca31fc6251f4518ee28c85dc8c1f01745ca45e78d1a1a6412a85928bc709fc6b245d783a63c4c29889ea814302fc01640998132028407b45cb9f1e108c670459d84962bca2bacc6307b6386a280cbf507b634ca27fc4f50a6214bc030802c89fb151c12a84ab029513ee324867c89ab1a7c348863089a703ac3c744c78a66433a00cc0190dd90fbe00c83ee896f006426a44ab8032456224dc01922a1050e00c8142890b00647cc447380323c52214c01922750e7e00c9126870700647bb437f8032357a1bec01921e90dce00c85ca8697006449b4339803242b2196c01916a50c4e00c877a862300647eb4139803204e2187c0191fb109be00c826e861b00647b742e180323c02162c0191f350af600c8faa84cb00647b9423580321e220eac0191e59072600c85e2838f006476e41bf80323afa081c019020503de00c8e6881230064735402d803200b2014c0190a01005e15e801705620094048838b037e00a424d80908053005c04881d5004a0d9c1b180f7004a06b41c582dd04120cbc069822f09fe00a440488190d660e0c3958717058a204c40681010af210d409f81c70ec503de0128091002e0d9c3d8838b03aa07140e081c901ee3274688828f1a9507260e281c110b620cc428825b0b76344a07bc02503aa05d40af8091002e043c0d68367029a082406981c50382099439587130e2e2a8407b8235004a0e2c069822f09fe1984520888310e6068c0e3cb770392095a07bc01701220b74012822b03aa0cbc0e081c3193e31e45ae8d03038e10a200bc02501220e2c16e832f0052005c07b82ff06062084402882701ea1ec41b3881f106218fc2dd84b10e810af601284ff005213b400b8afc84d7166435f42359a1a0a3c64c40f7804a02441c580f7037f0a9c18340f781ee0094048838b01a608bc12b81c1038a03fc16d868f0d3e164c27684f50a9d03de0e080250456075412981bf01ee1f6c13582350f7e31ac28880350aba13fc0e284ed03823e4c57b86590dc61b842eb876f0df23f947ab8d0f051e3522135c11f012103de12981bf03aa07043e68c9a812309ac0ea81c10122323c1708025057a0c3417880f706ae0c3c402430d91821f6c41742bd84d607540e08091191e0b84177830f105d0246135802503aa13fc0e2802909da070400b8091057a0b846828311004a07540e0826b01220af41708d210a2208ac63a8f570dea3adc0e081c31d7a33d2170c02505c20ba417288c106ae2162048c26b004a08ac0ea81c50382070c12981bf061a080463b8d0f19fe351c01a82870a220244750430d838231d4690832d06250af618787aa84d70c340e081c504d60af2196c1c1038a3414647802509fe00a427680170dc21be47ab8311851e2bf469142bd857a1eaa186c025045607540e281c103860c446478d0519ea31d4690803515ee1b743708e7f0df20c32189c1c1191e00d40e18af719e90c4617082e50622094c1278856862300943d483570f650c36571825b1ead0c0673c8b8c83ab0094180838b03aa12ac012830107161ecc0eac1d506020c34012838b01a608bc12b81c1038a13b427a80ff04520b6c347869f22c10c360ea81c1038a03fc16d869f0bc2094c114845106020b74012832f003e13d41df9153148a1adc1c1872b0efa150423d860e83ab034c0ea82bd06190c061878301061b034c0ea87aa8603034c0ea830f057b094c415424d8456009211ac1c1038608ce87c8beb17a908c60fd8ca480df01bc209421184122b5c0fd8aba841b33d40fb8d52832b0654503420b888e13f20eec37d08e504c60988bec8283050419641b785f224b20c2c0bf0421060e03f871482ff037432e417d803208bc0698f4482af0d9c50641518d5e41f2098c1ff1a3d02de198893e80df106425d8404804b00940374077816e1bfa012c1c30f4e0092037c0250f5a1eda012c151026200940e281c300de3c7442087dd066e01da0a8c13110ae07140e1806f1e3a00940988151066621020a8c7dd026300940e281c300de3c74128834a81ef0c3c4104025838a070c0378f1d01ee009440f87c50262208435c882b0d7a08b40468945094612a43408649105104c612787aa804b05f40e281c300de3c7401287c7026205444198251108105460e281c300de3c74069815103aa1faa0a8c0d31e32055c39681830dd20542098c1c50386)) (q (ReplayFast.packedGroup 6 0x1d8421e85c10d520f2453e443d8dc6165c1e48b7e886f10dc21e904d0302239c2f486e6872f024c22f8bb282ef297c0bb88e700da1d1439d8ac682ef297c29f800f00920e5c54a81770e0d0ece28f812307651c1e1f08ac48dcf0f9c53b46a98e3a2d8a34dc71d14f518fe1ec88e68a3f10dc21e445f95523fac5c8443d887a1b9c473443d80da1dd45c0443787ca2cb403683cb14f50fb611b822c8783103457d43b394de0ecc036874516720f2459b43b3801e01244738397153a05dc1f08b36862f165c1ff41bb89e2176a049c3170246024a0cbc4cd099e299c2728a628127024c0078049037605d421b8283076610f40cb80dd123a03d400883c1099a133c1ef878e87832a8c5b183c1072d065e21b81bb032e0fb455c83e50ec510f6049800f009205d41f68283008a05dc07a80dd15362c8c03683968767024c0078049037605d421b9023032e0fb414184cd099e0ecc3a7804501ea03745978b250e7a10f451b44378376024c1f68283001e0124594817501ba247407a8aa9002201141cb83c10e9e2e020ddc11f062d06861ee845e832f024c0078ba10091024e18b811f01260c5c1f68283001e01240cb8a6b0b4a037448e8a5b0c7e0e5a0cbc19703420c5c1f68283001e01241cb81231652428c55441a1832e0fa447341978126147c18b4093862e0fb4141800f0092068456f8b2f01ba06ec48e8aad023e2a440cb843701ea05345e28511012510de008804507820a120cbc1a115be06ec1f68b2f062e0a0c34d819703ea1aa458141bb87da2cbc06e8283001e01241cb891d1559068618b81bb0342048c5ac41a1862e047c21b843d03761c1c0078049034213340c78715169e01b40bb8b51019a113c478471583760f7c539470787da2c7406e8283001e01241cb891d153d06ee21b829703762b1439c831707be047c52f46a9858e1b645738fbc83770a5c18b81bb001e01240bb811f0e5210f438a4437a0462b345d3829716a90c5e0dd86a916960c5c599829715790c5e0dd82830d420fb458d819d086e0b647de8309062d10de0dd800f00921aa40ba83ed16360374383828303a614c45158727049610dc3a28121166e0f24537443783a628ac0d0819d0d26063c0cb86a10c662d0479283c50a362cda18bc1bb044a2c1c1f68b1b0d522d2c06e87070996133421b8b3f0506003c0248745123a2cdc5a3831715391c9e8598eae8e0f06ec1f68b1b0506003c024839701ba247454e467f81ba19fa354c1bb07da2c6c0ce86a10d5227ac0e982d91cc11aa628c81bb07da2c6c2d281c50506003c02486a90d36067434981970d422e847308a8905b20cac4f485dd0bae087400c43ed83760fb4146828b15be2af4091870715a2047c52f806d07a62b1a383c00f0092239c1cb8123152a2b4480483dd15890fb612c872703761c1c1f68abd001e01245d0870707da2b7c39c822b20462b3421e811f0e2b06840c784cf019a23921f6c28f001e01245d0828302ea06ec5a58123176e096408f876304562ab43b8800f00922e8432c8bc507da0ea41ef8b7a87db1444007804907be2dec20383ed172d1c1e1cb800f00922e8412c870704561c5239cc1bb0e511c9e39c872715811ce60dd8b330e72048c5ac800f0092239c1cb8a9f20120f745a7473983762ccc28fc2830c4a2e947d1431788863a72142ca9116f60f245c541bb8506003c02481bb050a0c5c06e851f15be0a4c56081750e72048407a80450e911ce6142800f0092147c56f8293158205d418b80dd05ba0a0c39c451f850a0c5c06e800f009206ec16e8283052a0a4473a8b5f02ea147c39cc19d031e1ce228fc00f009205d409080f5152201141e48b7a862f1dec3c48b2e850b06ec4f582dd0d42067414282d90a62426c28c82d70b4a00a400780490d36065c5d08fad151106ee16e86a1033a074c16c81bb0506003c02486930996408c142877b0f2e18c403687450f320a541488ba7165e2e2c5bd8b5f073203747de85290a2e05d413e8317098a2f142ca8b170cb2147a3ccc2850ef6003c024902305062b3456f8ab9158a0a4c06e8fbd08862b0448e8309062e2a5455a8e9d15b51e5e79882dd0d4206740e982d9050a1a4c31982dd0d4206740e982d9050a1dec141879715be2ae41498fbd0f322b023cdc03d01e91e661a489728f2f0b74141800f009206740c7829505222cbc5af80dd02ea1ce607a803d02590a1616e800f009239845d0873915720a14560478f877629ea1e0c4cd099e0f023c4c29515711dee144828715bd0f0629783c08e9f1d3c54183c916d91dd61e583cf15051c9e3938b5f05162cba3b8c69b032e0e2c279c4f306d11d8e548828f14d51d3e1e983c514ed1d265588a5f0e770f2456246e787ce0f343738a8288bf117c26684cf16da2d8c1f4900f14ed1c1e1cb87068e4f0a3c14b8b1c8e3b0f0c1e78a768a3f157428f470784562a52381c8a7094e228a373d03f17011ae6112824488e31c0c28b8f7b0749096e1788b00801f11c4007825b09461a6c3498f170d01190e12581ea88e3413423845e987c2239a238c6930d36128c33d800f801e17a423890488bd3129426584b309622542238c00f099612d44a641818c463cc2007c00f06ce060425286e704a617a20c0c4cb099e28e4007832f04b6128c0c784a70e923efc1b1835d140a275c50c818105d6) (ReplayFast.packedGroup 6 0x22066cc8cb304063062431c863196632440fd8cc890c7218c10081f31a55038e0718434905f20bc1f283cf1bbd21fe3aa90631e5521e6104887903f207cc52e487d879e333243dcbf103e62f7243cc20914da07d455d48779da6306a3f3cf8f0fcd21d665c8dc50406308a439c1ff03e62fd2438c57b0afa172426a486f8bf611fa436c1d303d6175e10485d68e830f5c006463d8b6e18f43a0486b898e200a434c5931cf63e0a432c6c10b1e186c3c446bf8d7e1142162c32904420b12431cd1503ee3662430c02502f200f4242485f9fa624323b8c32301ca0a020a1c1430ee121766128dcb040632ea3f8c26d0fe10dc642e83711bfa0f3470c485d87ae0f2c542485b87ae3a9242ccd17196a07dc6d3485783f60804649485583e63522429c581220121462148788909f0ddc049456f92e615ba426c025003219f2425c0410a3d2126489890505ce2422422c6950d4e164a421c4a512a1210641e83e707b6369a41fc68f1f4120f660d883b87b2309a41cc7190c61175627284f10ba920de2028491083120d60438143080920ce020837c906320c41ed83e51ab920c660183d7180d20be61783cb186920b624984c4905740a47e84829834200b2413c56906f200a43ee844f213d209652689c08c1f33941028be08adf183c46082f10add208e2d682ae90430f7c1e98b9a903f1bfc67048198fba0b5a40bc7dd1ee120563ee82da902711740bb48118ada00a2289c5130a2e43bc678480f81e60ce23e8c69f0d2218ca2fbc7d118510a161bb8177050a17da2bac57507ca0f5c624480d87ca0f5c60d431d863a124c423480b8caa41aa404d055211e3372402c5a71e150fd61fa86fe8b5f16bc7474803801e0efa400c02301851ffe02d81e88ff71a5c18d82da8cef19c433b47f7801e0eea3f9c6bb0b811fc617b8f7083df175c0f745f78c9e00a22afc55f0bee00a23f7c3e107aa37ec70284411bfd1fae00c84d48fc7038c78546778cee05da3f0c4c90912104a3efc4c707791f762fc85f500511f6e35d822f01a6185c2c480188acf159c0bb46218c2e18840bb47d9889e177a3ebc5ad0cad1f4e3e98c2f078630b23e9c3cf07b637523e8c3db1b511f3e60c83db1b21181e5ff83db1a99181604080c28c0318043038df90c0a37b2303c6030c0e37ba3e6c3d91b211d6671b875918920f1c62a4137999e1f3409b8c048f9b0f1c1e48c088f971f343e58c388f9b1f2c1e78de08f970f341f38c2e8f9336641f38c188f8f044408e80928c0336746cc86011b2905563e2869702a91f162e787c18d7619f23dfc6970d1a18c20b6c16d17ba0f9c66a416d87b20f6c5f2416382da058c04947b781ba1e723dac429038d1ece66483e117b5049e09281130125045608a812701251ec624280928f5f037401640cb8196031404947ad809e42423d5c6bb037e19ea3d4c4ab0f2d024604884628f4f1a8c34a86328f4b17bc78147a188f6230227ec2f709f91e76227827c89fb1e44114852d0a9d007e00e801f0036151427e47998b1e42a23cbc56708091e3e3338572893f12ac24f476b8a1a19843b5914c8f1b153c44984cd06ee088a3c4c37704aa05da045c14307f2022a3bdc6330bd609f23bacc350792377a393c041021a046403d8727016205740284771810e100a3b1c30f01991d561bc80ff01251d3e7fd80e88e9303b4079817c8e7b0f6c769473ba2a6447239cc8b322a62652250c3fb0ca2128421347299e36104a393c6af00f6010418680b08e3b0aac09643a58a2e0e9238ac17d0489016e02d805701251c1e56e822c8dcf41a421946e38a3e057404946db8bde11f431946d7810a024a355c5110395183e4b9895711820b9c4ad400f801e183a263c00f098d1aa6007878c8d4b003c3aa46a1801e21fa05cc00f0171125600784948727003c1c9469b801e249226ec00f09b915de0078576822f003c08b4589801e162226dc00f09b51a4e0078b7c873f003c1cf407b801e01ea2d3c00f0b4d167e007859e8c7f003c8944639801e356a2f4c00f1ddd17060078e568a3f003c82544cf801e3a5a266c00f2079132e0078eea88bf003c31c444f801e3e2221ec00f1f99038e00780e2857b003c15e4051801e0142121c00f048510de00786d68393003c0e443b3801e3b6a0e3c00f038d0e5e0078e8c850b003c36d41cf801e3a2a0d1c00f1d1106860078e8682ef003c3554093801e068a036c4290c650126007860f0779003e007863f001e01b4267905f07860f5c0908b80801f024c0bb800f009206842068407039e0e5c56841cf82ee01b47f98b2c812705dc049806d0d261334350847f1fe604ac31841a182ee3e9c036417780da05dc0908b6c833b094c46d4197882628820c7c4f109d215320bbc46b02ee063a0c0c46f149105de267806d20be0f2c5b1409380da024c26684cf202e05dc5b5819d20be2d8c0c0844f139a28dc0cb8477148506060ce817703022db20cec177033a2cdc47389eb03f61a9434984cf0b2626520cec11f00d9065e00780490996173c73b418f8342239a0bbc71900db05dc266806d0a3e11fc82686230c7e29da036c3b305ba06740c7812d07660b7434986a100da065c577860d0e8a18c2036c177170e01b434d41778a3e10dc1d9817703fe00c416e80930d261334350847f0bfe18c403690230e8a0a1428a81cf0dee))))) (q (q (q (ReplayFast.packedGroup 6 0x2efa38dc78b12fd0d2e12986af0d7a0d2a1accfcb1ff60d62377ca4d13011386769887a84e700e45ec4145828a0c9c139832b005a06440c98060808f1384023824b1f1e379c38d804709c2092c377825114811c6e02384e104963e3c4d447119b4e306c1018cb48ddf1b043868ef70b8221b2358c24b1f1d1386023899709c21ac402388728d6309441258a4089c3011c2708bd3123513862708dc4816301ec05845a384a61abc0df90a48ab3151c15b455784963aba281c51114f23a82280c295219511d650e891a851311d414a828917ad11d660b828717d10bce6b38cb5051e36aa15dc93108ee0cea0f1c21d0051072e5b082ae81a327dc4928c1a814f1dd46eb404784a61abc2c8858f1dda28940c68475008e151c2a285a30e8a15241df81471446004400e86ff035a03d44028283042228e41fd856309861b94309876b07b6385a023c80d08ea09441258a270e8a15d42a4852f1f1e14048368711008e15bc51880d100220efa023c52f0a9e140c14181cb0de21bdc37a8e6f0e363adc1798aeb09b2029c15880d103c6011c1df40a7909243fc57585730aae156435884b5014e1d4c3ae86ef0e5e0aec7b2896a901b11d43a28a3c88eb0634776858f04a2092c12986af101a29042a385450b461d142a483bf1446004400e81ad01ea084451c847511b9290648d8a1d147f03440c0480d8e8a203251ecda307b6308a51cc3bf028e01641f986fe946f44640a34a3586ca08b2513ce5d144d28c62b780f501fe007406e8f6705a51dae6318c5918be3194220876a945f144475e4721994233d40fa8bfe86771c8419d4a03803a280a4f6c2ad18d1195e2b486568baf175c36e43b999c20ee24b7c0450a3d0a4e14989ec85bf25bc4c082df12c128b61f48c3e945706cc3628390932f1c348a3409982e2009404c4913838627fc2e4853888df11bc23a8996831b06340cd812c8b47094c35786c102023b2c2f7865f0db606342d189131fe928a634b85eb1021289e078856e944b062c76c465b8cb622d2511c52f1005287623a825a9433104c4f1841889433cd42504a178a5e152250ac425017e3d9a506c4cd0051219e3888866877341a41dc8fb70a6e0b6243ac58b141921ce4398c6107b2310a439c3e707b63862307c8750c1e08044394a0f97c20f5466d4a0d8182091203fc07f0f2d281e15b8412940b05dc26385fc9407006c0a5805a9403427c36c49ff8aca15a41cb49fd8dce400a2e2c41f084614d22dfc1f51a29135e2e284d70b7d21ce0ff8c608e2321cc38847b797b230ac14787b7181527e687e8cc093e7016c7b345398c3a184c4f9446382be016a230cf611d1e399423084630a7241ea4fbc3df078a30724f9c1c70b3e18ea3f2c0d103d23e3c0f5810916851c463f28be081cb039419542938e2233141498ce693db32e46ca82971b9127ae070827e820b09f4365810493d30cb420f4843896612c4421470b8e16283a49ec331067e280219dc93d13fa0cec50e49cd86d2202c26246319fb618c2247c4190826123c3cb4931939a24c47fb8a189387270c1df480b901608948bb49e793ce440a4a4ca11067a25224f3c3d71af52736805893086970d2c2c9491f898a3c5a329c6531382247c1a089ca93930b2418c8092927324e414b828b1b0524e666c828d1955194e3298a0f068624e2329c33d0ca524f6390893c938b12e482149c39dce131a434c869082505be2ce822c82cb05bc0b2809293771a8c34a862e936b09fc8508692924300b4070c0e1124126ce20784250e6126be2be853c93571a8c34a86369353445475a484f81ca0384427827a934f158c2014631a0660da22b3c6bb0c61158e2b18566934b131420c499b8f2e3e0c2e04995949a270a4bed00f201a161c03b497b8b8207ba4b9c421083e3f240c58199207125a618f9019050125561b2815484df17c4137472989de139c27b87288bf317e47b5495189de139c2a6494f827a245a4a6c6970d1a18ba4a3c94715e5252e5e7917715e5251e8bb9042927710fc72149319262253c19a893a928b0cb421246bf9d1e03a435f47898d821e224a1c5051d791b5607f86d4873f06b41cf49418a2229fa451c5ad11451e560219072894306a43ca42fd8b0612820c4c2fd031124fe205913e8ee316b43b8493784a61aba2ebc1d30bad24b629c81768863039c218492b8bf641c2137d09b04dd0dce01283729023094c357881084b7096c4f682e9142d249e17b8790906f20dc209410385ae426c0814819903207041694383a1360e0a492c3d31b3d248e6d28db1079230923e6c7cd1b311f161b287c49243039404943ef9b220f0c6c940d595b20352108c5450d820fbc10848c3804a0c3a3c5c95d067e264a367c6cf0f160d04199897c8d9f2454461890889d713ac4dd40b7816e1b3a408c1d5102124662398f20922f0214111418188ea11ec0c041b9837212c42598946922712ac487c1d502ed24161e78d9e91e719242afc55f02ed23c623983b291cf1af434048e58b0214d2451c31b04f51b7602d8eae8b731ad42dc8f290db9134e06384d29123167c7d1488f85d60bc4460488d88e63c843118009072d222e3258f2091131a643404887a1d61a02442d0e7144e28c2441cc3507ce37b20fcc88303fe07e4648488397b607cc5f748819102220c66481ff1871220e100820517b5) (q (ReplayFast.packedGroup 6 0x116e427827c885f3f247328874867321d447543158882383a16fc74f2005096e13687f10d2e0c9a102c4e509de13c45e18816812f07fc1028ce8808f2564481833312b500ce04b80330d82011c23e831481af41942b08e0507aa389204bc2df001a035c12d8033008e186412986af0b1e1e24311847d0a8a0ce4114842f15ea116c7de809707b60a2222dc283012d10be2c78413146e107c4c542df81ae096c01980470c32094c357858f0f12188c23e846b04a2151c2a283390d8208a426586a909560b7c2178573065e011c2358175083225fc3768f1e885f00cc12986af008e186435480d704b6163c235825101e2212427042df8996092c2c782530d5e209c26e82de81af096c01980470c32094c357858f0f12092c311847d0a8e151419c86c110f2132c35484ab085e035c15a8147146e116c20e801b0ac62bcc760822d02ca131212dc033008e186412986af0b1e1e24311846b04521e0c115888d04b63f1c4ae80af094113762c782530d5e132c35084ab1aca259c4ab896312b203e44b2425b8066011c235858f04a61abc115888d0c321e2411487830c4611f412885470a8a0ce4360887903f2132c350876b194e12ac39e80af02e6271c374842f18b5035e06b825a867321040198339008e11f412885f7023a18642a285470d82094c357858f0c0e225c2658573095603bc0af817509ba200c20c88db083e02ec4d3460784a6163c0198339008e11f42fb811d0c32151c2a286af01e20d9444b84cb109212ac51884c90dca248a2fbc0470c32151412986af045a163c3c4859d082628dc4b988da8ae7094c357858f0d521e241b443399082094c35780330a8e011c31185450d82181c0b883390bee02bc07882510ae61c6c5984607845600cc02386230a8e1514360822904a61abc19c85f70943188c30c846b04a61abc2c787891f8e1e0c25045f7808e00cc30c822904a61abc43c858f0ae61e243c145738066011c31186190a8e151423582510d8208a412986af0b1e132c3c484ab0d4222da2a9c56f0a4b20fc3c842b98d7a221a130c26105722302171c8b511560b8c45444e192fe264c485898d06823cea019c253006620fc3c8825117a6196c27044ff97a622c2270c0331081126e00e82b487f302043e34339837e19f2161c00f0126020401642738a5e149212dc4e114722c543dc40d78f720a5427081ff1129025e0068a5907b62902019c04708d609442c8858f0a7e2e9406b809704e611fc7d190690ade18fc1a2827b058608941b3803304b625744c885b91215096e7d1887904b61cf43db42c38d063594251882484e7011c23f9069012e09444b680d70506025c5d28253115e096e5f388770f7600dc5139078812f035c5d2804708d609442c8858f0832104c251847f20d2096c7d1856f13c6380c139832f02ea27341a2866b05861bbc87f809712d6260c48489750aa6256a161d06910f221dc397873d0cee116416142738496094c357822d0b3a02241a289471016061418684c484b7011c23f906901ae10642098ba504a2094c35780f104e6126c1b2916d0fc2131424883f107f204740798339116221e4007825a8937011c23f906904a209cc08080d70832104c5d288930b22163c12986af045a022457a811d13c603b407983390936061441b800f1162096e51c825a84e703c414180d7082610641298273044a0d9426283f111622f9c43b87bb0e4200dc4fb427381e6011c08e80d7112e11fc209889304a61abc11680890672061441b800f116221dc1ed842a806717dc303855d04e600ca06bc0470b1e094c35780d708fe13fc04e830d030a236a27fc9dd212e236a06bc22b044e2e94023846b04a202bc05684ff08fe3e8c834856f1ca639b406e8d650dae196434184a30816265406b857317f61dbc37d878b196e1d1c66046d7808e11fc834856f04a61dac3e744ff84a61abc056809f01ee02bc1158227174a224c02385910b1e11fc83480ed101e061424d81cb068a3fec36f449b88fe2e94449851922da149424d852f09fe18340cf88f31fe91b4e04086d6806741e42fb868b00651aae2b986d30d551ee63dc887d17b91ee61e183db17bd18fe1348a1c874303743494315a1d639ec422863f171904ce3dc81328043008418a83a094832a2c52e887b14c928e639e84e105870f0c1614a318a8a0efc00f8a2294530da40b74827845a209c4114a278a22140c750855d0dea181c75b82250ae61f3c32c866322da287661583db1b551e2e57589ad10ed03460688c230f16368a4fbc55d0a0641da3f5c2530d5e15ec2be87ea93531b0412986af0b8e17340ea8592932f42146e986651b99195e1908656930345dc26049318bda28a2492c2530d5e21c48a347758d82094c35787890d2512864b389590942240a084c1090ee922de1158d650f9e1dac05786e91049225e59e800c912b0f0c62b47838c4602341158823055e1e0c2bb48239046072a43dc55d0a0521262a382530d5e1514360861902ee12ac0e389a4901b0a5c6d54723915a1c8c45b478b879236ba3bac0bf21991dae44b90d711391d4e4568895068222da06bcdb91ada35546df80d71b3500ce5e58c7f18f600cc3a940219b4e008460d475d806e2efa3a9c55d177d1cbe43b88790e7a0f0c5ec8c1d162a14bc397427390ee1cf4139472f8a4a0a0c3db427384e6) (ReplayFast.packedGroup 6 0x50c3d78017144222ac2c1873a8137042423e8639024606c4129824f0f5e005c3fb809b01463df4062822b01ee032c42581a10506282c420818f0c461f8c157849309921b944e886d9036e0eb43e946e59efa08a414081490dca1cf42538c45162a2f8a420c955099206e404b47f78c72275a3d7c6390e73094c4c7410984921ce40648123036211fc0808739013618e412987f9018a032c425880f144204241db826313de125c85f473982421eba31cc0a9049218e40908ece8c7304844f8847d049e02a4091846b0362094c76b871f019a28243fb80b3016a284439c8017101e274c1758639031e1d14311861913e61e4470188348c73210431c8bd28e7306c406680b5016628243fb82530e72430c40789111292257a4f8c12101521ebe0d88ed7019a048c05a80b304a6154412787f908fe203c3d788410ade0ee45c647af816a02cc1298551008a0adc3d784e5216a3a9c83089dd0e7112b62568dca93c708040ff8c4693bb40ac5e944938f82124c341491192222662249c4930985276e00a86d493af06c44c64109821245ac0f548358f7220d414a8289050e24161ed8d82906b36d4482828f078635a20cbc835032d275687281f310111fe600b87f881c706c418980e284c7098c75341958ce619b40ca45138a26389a4e8c1c100be00b24c2cf1f12b524464c28f3b122126f64de827c8c73011415b87af09ca3d0431c49cfa16a42a242ec3091511025e04b885c939741a4114847e837713940dd44e189c211a243fc2fb1e561e4434785a910fe0e42453c31f114d15ce2b9828b052e305a4bec7b7056a15220a1d00d12fa13bc27a8142920b241460d4877903a3ccc43b8991051e0f1486549c792e62f4c4af49bda1421e724c6c253131926560f98d348cbb005c32e499382461eda135ca69151e09ac52e42459ec2091443a90b68fef1c7c76787f6931b3b54510493d927a3472126c24d04c925a64c68968932326445ef498d932626f41e9899492d322a44b4898d19c925a64b4828f18260f546c249c1876615424ded08d18d9265666e8e39051e361a4c9c3d107d225a44c8cc11051e315a4c6c28f1b1125a650783e907a22f7a070c09301c225a249ecce903e6350249cc21b01ed07de1048ad303ee2ee2368c6d1059645da385c93d0e15039e073840e90fb177c2b0474f92721d3a3cec87d0f39262e52688b893073dac1028fe2928b00642148588925b07ac29a8ee712591ba607581c8848309043024315862a1ba204bc09718ce08045f1463f8106251219ac95912ce0cd44ad44398c7e10e24bfc2871b212036148880c90a32f0c6b244018a8e21421acc40106b125a6042896884df0be413747af838a1eba3fcc6af04a61fe2428c6c110a10b16162832a8dc7010437145b988ee16e2426c6bb1099210e421900692e7380c6b2496b97a622ca4aec48502f1039613e80e504f5254e06e82788ddf39646d542799c061bbc13c493b9786380c07f869a926713c42fa909e8393074c10481c89247272c4e083351379242e14b8dd089c31a3c2704907842a2f0a253c4a718b5233e6158c1b08863082462c17d04ad22de17882e91189229e0708278817702ec783489ba1b2226c4678333114d220e45b888291e7067c35386fe916f0f8c1f28c3888431bfc2108587077d1d0e02987429157064c0a184208b8b39942e244eb88463e3c27546598cb2396c03048a992a631922f9c5f31de9225e55784f1156522560b4815f00a12236165831b02ed221e050842490fb0ddc13c43f5805a02841fa47f796ee1fda42fc81d1afe0f246c2435b86b6217a1e3c3c7182102de05b83d907b631b2190c321074121de625828f181d21ce1818e52909f2bcc4b94849810201640614659804a1962400c6850a3e200407a47838b4e1e0a413c29d22ed1f3e0bc8f05122d1cbe04e80ab00590cc6198890689d7108420f80bf21c50c660c8831905b5118e0e981e90412118c342428d87be0f4c6be41fd83fa0a5c0facc6d03ea35220fec29703bb080c0fb8bfc81771f3c397828d0ae632340fe8cae816f312c1f38e24812b02ec04a81dd016d02ee0ee84eb0129028605d80a0904b015c212481393e20c1a3f8c00d00120f7c1ee8a868f9f3c1c39785aa8f77076412b47b790e60f941eb83e3188d1e2e0b58161012517de22885f71d1d1e0e778848b10261d1a36fca170a99111622286de8e9f330c6b8828f1bb91bbe2d68fca8647024c19189ea887f10fc377472f85160a5c60b82031b1d10fe21f872e8e8f169c788471b986e37641f08df0862b392438d420b862a082a397c9d119b11c6e70984411c491bbe67589cf19a51ba67288e1f08863912253cc5d18821104625443993ae129c4ea431588721ba422583148dd310e449d8e1c8c7f129425889da888f091412b44458c7e11142238ddc8c7f37bc2258dd68abf06b431f44658af23a3c183443b82021194347855e841724cc1058e210876391a36fcdeb1bea11246ec46d799b2312c0fa8d388d43310c69981f519a1157e34b869f0abd19660bc813b061917de2fb80e88c7f3c145e1460787c2393a2fbcffb0f25039e07390d28b572fa467781fd193d10fe225843f19c515ce5f4828d17ad15862b08573051a16aa2b9cd8b0516339a2b0cdef1ae60a3c66244e18d2e1a7c351855e89bb0034250c3d70011))) (q (q (ReplayFast.packedGroup 6 0xdb4346895304520dac36e4487835a3efa1b5c36b1e9111e642b885888eb1b041bb888b0cda171c2e68615121d115e11d858c889f30ac1478c0a888f15747628ebc8877071457a808912411046138893287f31a3c165879c86670fe42088333084300244684411801223321fcc009113d0de601285cf1231030e7b08fc9018502c6004811d022202c218bc51d0e650c5633284d686271544797803286030c046c783130602363c1f1831486030c0460b874512090c0618b83008687002488b431787ae0c560908d8a86270f9c60b42f9a0a639fc3b28942819f0be4067431185f6095a187c58f110d01ae004806a86033fcc6c142e7a1021a2c37984d91fdd0aee043811485570aac6368c4b07ba3192155c2ab07be181a155ce2507d23872135c26b06860d044ad426b92060cfc4844265860e27bc3c98450849f191c7bc41578066095a055c0270fa9029617090b880c34134586901a804f0d9c013816702ae0294055806120620274057824f01e2050a127c0250c461c9c07b84c6849b089c223416b8d1e26e2013c0270a320186004824c804f055c2a880270012055c1b3903102d608b40128257043208dc11c823b042e10a40e3852f049a06ec72f8061061909360ab8b0d11c105ae0ab8009206200f40048367049a1a0c0b581610bd109360ab8971007a00241b386bb21b608b43a280250c4a171c4ff81af005206b412b852b0bd208e40dd89b311c1077e00488e0837719cc336859f1419055e0ab86bd06ce009405784bf161a232c72d8f950d02146422f81bf045a14bc1258af3084e09320abc6bd21b6094c1b3802502ae093c73981df1f2a04e4340845f086e11cc13582650156059c0ae85e9037509ae0ab824f049609320abc6bd21b60d9c341888b1e42005c0b9864704ca092c0ab4265845a2f3c4c386fe849f05cc25f86bd21b60d9c3368519045a2f3c2c7824b02ae1bfc4798081072e1e320ddc5190a9e3cbc0dd82ab006509361b386831f2a04e422f819d015e2a2411689470829055e35e8253035a055c46d42138a36012a033c067012507de7fa8ef10c8a19ea0edcf91095d06d63df867a836300d480a8a52834f0dfc4a641a39a3a443c49e419f9e16082a0cdc4e909ca2a320cbc399062d06362ae8212829f2a047b241398d22222207dc5b51e52422a071c2a11ce1033607780eb038600b424283f8818f1b9c16f40c5854e209a061ca97104a07c205ac015003a01aa059c04f018502a61ef83c518a5028e25387ef0629026e04d83d107d2315a04dce3907a631b204cc14f1d01022e04583e71781022e71c83cf18d901a62f78b0e80cf115c3f1400d889e195c0bb4009801a002403381210e321372004c00d06ee0de400480f11f7a0dd41298067023e04843d385510ade298458c8b4911820a3c55d406780120294767800d801202940048069001a094c243813900ce133c269800880d3094c0068487036201a4066407d82be068a034c009016602d4186400d801a0324006806900ce00240d8810d01d601f4430815f018e133a006c00901e200240d8808b01de03ac0068ed5214e1d8a045c009014a00240d880cd016602d418680ef09da0c02042cf0f130101f60ba88c30f15012621c8bf6802f1a4434c867c801b02643718dc3118500260248009002e3fcc006809b0941002602481b10136005c004819b033e094c0c680cd098e15443a2851300f9012604d801700120de41ba8049135611d41f18b448093012404d8017001202144dd87190e81021600b809b0012012426e8069075e139472a891b0d46060450d88f3080e13440fb40498136005c02489bb209a1fc2024c017033e06c4066809b031a1a54004869d06ee0de41ba8307123608ac15582bb0ba1005e12480170e8a005c04d82530092019c034818f12a2121c2a8808501da0c44132830f0926133c043842104a6065a042c43b0093026c0d880fb002e06c412991390092028c0624049802e094c0d88ed5019a273c4e080b3091e263200bc249009201a403381b10b06005c7d383af015213b40638829099e021c0428415045a0d9404540178b0609ac024806900ce026c0d88371018e005c3868635049a01dc26782ad010e009441440178092026c06480c706e209ac2c1824f04a6043426787e701c6009400b865d0c820cbc3e187ed0ffa179423c81a705ce3fa483340e381360124071826b00d2019c0d8825310520c4c04386ff036a131420886eb12da076c6e5408b898a022c26445dd85a617e47b84583809210ee03481b1018e147a135c11f0091038e82d84e5201e416c85384ef09e2038c21d424da01e416c85384f1092503ee07d812c8093026c0d88253049a406c02282b7209a02a476b84e509da1c7c024876301da03744b489d2849b026c3db40fb81f603f41268a0880fb17fc006901f02fe0824046887300fa037c03290f304d5131e096871d0c4a06ec75642bb8cfa0aea249c10101c6197a1d6c6350e1e17720e8c63b0cda0e5a0dbc4c7077d050e1a38fa282133ccc41088768197129c0ff843e818b031428f409b824618e404d901b019601a43538253021211f44c78a210e7645cc0e841098aa204240ed8b4482130de41ba896c81970034104837706ea3b3c046822b10f201f428b806512ee29c204dc2490c72026c0348067021211f412980c7022a) (ReplayFast.packedGroup 6 0x191c3378f8c8a733e5429e853889bf1d943b78e7f0df6414c6a98bff09be32822f9cc830be631c223cc9d51a75062e42c847903151f663ec81f30402351a3e3c7c703e6080463b47d999da07ec64e47c798e607ec63745ad8bfa05da104c2090b59179e10485e6824f08240934221841208821bac20906e902c610480b08f87082444a42bb84120aea369c2090da506ee10481ba836f08240db47bb84122722066c209019901f6104807c8f6b082445347b1841225ba3d7c20910950036104800c8f4f082444640e1841203823c9c20912591d1e10487468f0708243c1478d841220021d0c2090741058e10481628587082416145d78412175a3c5c20913851dee1048a0489a308242684775841220123b1c20913d51d5e1048a228e83082450144c78412131a39ec20913fd1c9e10489a682cb08240b2471f841226d22b1c2090ac51c3e104897a8e17082447846f3841221aa33bc2090ced1bbe10488028dd708243e3411584120452373c2090fbd07be10481ee8c43082431046e584121ffa371c2090f69016e104805a801f082400746a984121aa2352c2090d4912561048494872708241c94577841215da08bc209022d136e10484da8d270824349407b841201ea2d3c2090b4d167e104859e8bd308242f4451f8412147a266c2090999132e10484ca857b082415e40518412014221bc209086d0ece10483b2838f08240e3439784120e5a0e7c209039d068610481a082ef08240bb40938412024a36fc23f2201019e10480668dbb082435e864909991b2e1258f6c8d4f015455b46a3974a45b234ec2a51ce112ce42184a9096612d4527462b801222ca1fcc2090da6088a190c03d1ce10c4636f87b6847700f488e419d833a28820e1c20902320af20bfc11b062208940e182090c560a741d983a10c96082414e80dd07f205fc1d086d10019070e188829d0c5608ec08f8227044a03741fc86a303863b543dd4311853a03741fc869d00121a9c11d83110412163c19084ca8d4f0a740048591071e0d1c48382568d3b0a7434e838f060d1a8e104858f0ee908ee104821504760e8234ec5df02fe163c1a34275841206b43d84103802a09d4081469b807e0d0a34ac41d082519961458ec88abf157c73840a7814e19941e983c5185919966ea83df185d19762bf8fc91429196602f8adc8caf082444846418a3625c231fc23f1ecd18ee2bf84cf125d18e689e82b68c5f00241264607854e08b20edc50f03b63af2302ca3313e517e62988a008be70a0c1478e0318f9179e26686368bcb1b047b445d1802e1f522e1cc3518ca198c63145bd898a410c20a45b59c36198c70e45ad8012445c21885e88b53445c1b8458d9cfe1c242c6430b8616054a2c6c5990b85161e203894a8b0b002445f4583807e121a29cc1bf0d01149e2888ea08007000c750445784121b8a0bfc17f0fb1070e2b28456814b070c05244f5836621fa276c0f112750c8e34e832289bb146c41544d984121c9a1fcc69f07f1135e02b85268483015c12041ab835600243ab44d3835a19620a2c0250289134628c85388587070c16143238b5a0c8a102c4f50409133e2978a36898f146448944c18e16248a25dc019226912be1dc8fba894f00940d6895c894301147364403824625a21fec4030c7e0ff21e6c3cd1b660f3c61343cd879a0f9c60e449383f232fa135c26b1312259c19e89148317265466a40778b0e1bfc0c5819300ee23cc01e85e8890f014c0354475807e01aa21ec287060109167b088752242091221dc43b0dde373a21dc43b1b7a110c6d2443b9cb211046d0420f8616083a127c585049d10ce5e1881286f71b0431943759f2a04e40e3420984120dec1ba836c86ef1d140194209908a1d1442284dd0412074c0908745024600ca1b6c00904ad0dae00480b48657265c6ce8d970cc2366a12ac0370b7907460049166810b12ec470406f815e01ba03cc1d1010a01e408780ef00121abc075813d0d3605f4182835104aa0ca42f3825684ab0bfc18280090bbe39842d4862f0d82095a0e8c079021e1a6c07780eb02fa0c141bb80090d5e186c12b8255099501e607780eb010a04f41bb81ad03a2088419584cf00f20d4472d432b865602140788e5d06a20c92195c1ad06ee04f404280eb01de086c110c0090d5e0af41be41d181de03c40758085027a0ddc0d680090d5e05d4195832503a20ca43658e6104fa17cc31a87d104420dac050843d144603f421d8426844303bc07880eb06ee06b400486af02fa088426d837c86d703c40ba832501de06b400486af06b224e421e43598012289404080b283a30ddc34c8ef713ca193c0e84325827a254c192432b81de03ac042813d06ee06b400486af045239743aa805b02fa02843028f6d1dee3f2a10ece610ef5021609e837700121abc23e821d01d603c407787c702fa02841958175010a0d642198f7509821aec7cb8475019a015c11489bc8657087400486af01d604f41bb87c701de02840be901b01e2048c09081ad06a23c140e4822900660cac1b586992142380c194432b8d1a089c195436b86a21e74113836c843b04f41bb81ad00121abc0908111024603ac07880ef0f8e02841a88487097605cc1b59043019a1b4c02b821d045201bc5038745209a13a44e3436b890e12fc077813d06ee1f1c075817d06a203c409181ad1f96)) (q (ReplayFast.packedGroup 6 0x21c46d4437823e04841fb837b0012021c7f9803d00d6013c88b810d225e046405a84db033e23721fbc03d00d6002408c80510a8e1514360861307ee13dc39e8563086e204400f80f100150fde2a286c10d5e08462c787fe810f00f403580090232014474c8ff30a8a1b0435780870422184c25b85630afe20da108c0090422047c04381210a8e1b04357806d0ad608b2108c211001202d401e806b0f8603d2108c009016a3a6408f803d00d60464028808702421abc07882110ad60fdc0a5834d0459021e7f98412805b028401680870dfd19d68b184248b7f002488e45a9801202948b345358a3a169405e44c79ece438c2c944679fba021e043809288a7276435d85cf06ca26e2200c8e1125e236a1fcc7c901c21f3200ac01507250df67c7853508490de6129914285cf14441734337801223aa191c4170abd0b8e1288306849b1c341ce41ff87e627a2070c7191fe60024090811f0c0218d408f874310c622d206cc3230995026602a8336804b06cc1c886911456009404c80e105c6036455b809881b3036476681fe81c3004c3f1409986f207640708ecd030206cc04c80e19456076400485510b5206cc1c8868f049a1a44004810d209a39e42738247045a0fe405a911d0bd20d64070813d055e03d21bcc011007a0114766897c85c7002400d837d223a23aa06cc02f036628ac0ec8009048e15441bc8eed0f0a1b9406c80f317a60b8a06cc1b306f2026609680fd01b20e4434781f903b228ac2a88691004a25f4627809907ea3eda1bcc1b307221a3c0ec8a2b0aa2091c0178009007a09347f19113116507fe0ec818083f304041bc846680b31154552848d08a60164375414383f207fc16e8881080216fc26382870286303232cc3d7186916fe0ff81f905ba22042008c3d052a131e61d8c2d007221ec3e98659180110061d4904d187a0a54200912b1799100661d8f570dea3adc8a68c37080e3fac61841438a62146401285a500520a940a1857b21510cf60fc85bf183109363c284870f21076e34786970d3e3f2c349404d95320932017c02f184601346e281db1d6601aa0edc02f184600fc6d1885b009b00bc611804d1fe6368a026c02f18460cf42c8858f009a00ec1a18ea2809b371c0178c23190200dc02682251972354443d81db050605341e7c6850ff90136116802f184601341e18daf0a5e45cc2a784c70cd10cf602689711d4500be0318c23147a00243578675190200bc85e83cf1b5e1904047833d1b8e092c7c78cb910ce14440bd81cd01aa35442aa8db708022bca33acc230cea0f6c6d14675809a1cca32dc5111b51134628d8f2e889f113c5ec41438a620704268814282cf059c116816982be05a404946278f761d8a18dc17706361a4a2f1c2a11c0510f614a843c8bb70a0c2f144778cb622dc23b45d79f92213a2b3c52d0995107e8b1841e8a73086412b451588fa3c2a23bc8b511ae0b94464407580ea3af20d8c511036103ee23b80fa89db0c3c26442e18c2e175c2e385cd05c112de30985630ffd060e1248182896b12d40b58566896b094c3578918890711cc2bb4479949a256a22bd10d1ba107ee0fd8c9e885b1a341c68328885320240c58201078611e2213c22510e9105e73980450b4a1a7415284bf04cd000e14b85150b2e3e7424187730ef21cfc37d800308590e7e316803286f300243578ecb1dea015474c84b6832b0654416416782ce115a137c1e504dd0dce31380a886cf17c4436420f8aba083a19ec57f0d650cde02784268663094c35783f4851b2074146885e861f3d4c26242c98e0612d425488fa854717342e382e10fe5093e187879683ab07540b58f211116079e493882283ab03b407980f106f20dcc28c81d50fe23e520eac6bd04a6117c0bb86491cf200cc08c8e9902960882023c04703aa242419b897483ab0cf419841c59d7225020b9c3531511055e2d282a30bb5034e2f886a8819b2a2409e8f97019a147427285a5038a037406981af035a13b40778081046a08e415e815681a70374730813d1f2e033428e85190236047c16480ef02460b0c05440cd813a169407885da817b094c35781d4813b0d9c04e40a5845e034c170409d80f2027405e80250b9a08b40d680eb01de029430a84291f2a087c0b08220814b02f40d68009013a08b401386bb004a171c2e685cf075a048408880cd0da602940bb81c70fbe092c0f3896a813b02f401285c70b9a173c35d817302ba3e5409c8027013a0eb437486eb061a016429c40bd8c4a185c35d8eab004a002420b809d015e26a4113872722ce093c3ed8019017a0e7a20bc1ad0012185c087841722ce10dc1fc822c882f01840d680090c2e1aec75580250b8e1734170824b02ee19b4323817902763b0420b88e0873f043c1cf45d78cea19bc0bb427581de09d2121c2430bad2006163886c816f2e8c82d80b68fff14642cf80288abf2a2415285a50d3a157c1aa80790bb106de0db845902ed1336266854e8ffb00f40354067891a019a15dc08305751fde34b832305ad1fc64498ba5004a45b428c8fa313ea06ea0a1c1430bb11f9e00486af02fa085c3f347ef846e1f3a3f6c3b3112502a60548de68fcf03dc04940a98fce0f7405447e78fce0f4c1e88c468fcf28b470045eb801e0eea1bdc18f0bd60dea3f1c03b1065195e1a7884c8287050c35e86568fbf) (ReplayFast.packedGroup 6 0x13dc13b82228137094c357861b0f11026600583ce812322cc8a188b0810b18d43814081839609ea03ec28310a101e64e2841280e7037400580f480c307d42d5404989aa451a007c00904a22382005c00f0012002c12880af11c1003e004804900160d741288e5b010a03c403c804900160d74116898709ee2f0c0d680090d5e03ac0c98081057a26fc7d2825103ae15a427780ef02fa066481c80a11092003c7788061035e0e4416a82211aca2f4c347846b12ae25944b3895912c211a407c896280c30024357812305f60e3c04885ac8093002c12380f100c206440b380090d5e03bc0308485027e04ec0b0807901e2002c00784f51f7a0d7412889bf044e431448b8f8709de139c27b81d71f4a3b84039811f071e134c024877b04c20edc15b80b680e7359421c81a304c2255c6e7830105663512030c00b06ba073c3758024801f002c1ae807901d603bc07881ad0dd208b4123800f129e0184111400f89de07ac17d82f50d1e0e42005c1ad01e203bc0758079001601cc007819302fa08d410286e4801f01f4039800b0dd2003c03c80f1035a0024357824b0e66026411287cf1cbe13bc27b812d03d62f0c12e40998dd203c40d68167045a03fc231407d801603ac07780f10012231412b823702ce043408884e309ca0adc1884073821e002c374800f01d603bc07881ad00e639e427284e7046a01f43f7816680e7002c374800f0832002c13a810f0dd206b40048073012601f409f868d080101ce0058275023e048c07580ef035a064c0be86050151002e04d8009035a03bc039815f0bd2002c07580f10d5e0334019901b1eaa2f4c45880a101320cc2066c09b00e605c4007807901d603bc07880090d5e048c03e80a1033a10648268e791eaa3f0c274883f0865026e004800b0671026607e816680e7002c07580ef035a0024357822d02ba1cbc05780fd012602840ce400b8016002412588e100e6413407581ad01de002c3f3800f02ba1062039c00b001203bc075800f035a1f9c0ae815f027e092c10c807901e21a0c03980990e621054470409980123f2488b86411cf213a45e188b3009302ec0244073835a03ac077800b0fce057c007815d027e01e4078814d0832144c341868d09821bb46638c851a5237cc6f18dd900e606c412a8fa903e611141a1812307dd002e1128227035a003c03c80ef01e200243e781790a7204fc005811f0ad2239c2b284e71cf21fb420c86ed09821c6a005c0f1035a003c3e780090a7215a4473800b00f213dc5e1856509ce03bc2538af31aca026c04c88bc81370adc01940618fce1b4c07f86e4801f05d40b080f101d6247407781ad00121abc11687e7001e016c372830d01fe1b4a007c00901e203ac48e8175035a0584077822d0fce095c03c86af013615ec10f8569061a0af40078061019a18847d240cd824613dc5e1822d0012095c25180cd027a072421680ba83930724132899e83930afc237413d82461e841468fc2819b048c16e856108f210b4442406180121abc07580ef02c206b40ba80f1123a08b404d821f01ee024c05082bd00f213dc5e187e704ae128c1ac8f2b006611ac1bb806104ce2f4c7e380cc8137002407880eb123a05d40d6816101de08b43f38257094601e4357898709b6073c3aa86eb006601848268fc70136219c066c3351309026e7e387a10c6a0dec1bf407980121abc07580ef027a07240e780a106a201e43748241045901e603c80f100120d1c1928257019a17640e483070d5e03ac077813d039e0284087811f02460d440d682c30bd60604216809b110a0982216c7450a910b0e7dd82c30bed0d1e00486af01d603bc09e81c9039e028412888ea83930c941a8813d00f203ac07780f1035a002435781c904a20e443478cb1085a0c3415e805b070609f41a3896a864b0d4409e80eb01de03c40d6817d126a1dfc3aa864f08b507261a880eb01e20c940e4822c864b01e4078800904ae03342ec813d01d606b4357821b061a0af4007805b06ee2f4c130808a83930c940e4873c85b317d416c473d81d603c479581db0f2109d67b0810101d603bc00486af00be338405082748bcf3c8c22f44378d7610da223c43d14ad0cc62bf833086ab17b42f340cd86aa0332081c02302050c6e0c9831a837b06f42234733823e260a269ce5f09a505161a681448bbb21f4149459f8d5e203a0ddc519037506d635d81b4896303fc2ee409b813622a2252c28312e502c602080b080fb046c03e431b830e1ed2168c79d05a20c6a22bc3f109d507ee22b8733040207ea19cc33904ad0e761ce847d07750fee00484a5033a128c35788e10afe12c432486bd1f660fec8aa859f22e200a436e87d48963238c25888dc8df340347b08032894b129412986f8894b237c25288dc8e67215467747039346094c45a40cd9e1e094c066888a8dff092c3f245fd952617f2359d12b006503260648e9921a917d679585f517851a365e7822c8ad73e1c116428d8aca15a41d9410982120a3414790ca886f17344a243f78d5e02d474c81c285fb1a1406e83210eee225c0964087865e3e7c04a4051807a047c090811900d601441fb837b086e03c4043806b00a608a40e582af029244141164087886e0d34004803d222e047c09083f706f602d4086912f023210dc78585470d5e1b040368e9901e201ac028814b05fa)))) (q (q (q (ReplayFast.packedGroup 6 0x2894004852b0099024e0e08041209a0024357815f0a3216442c780931126153c18986a3099a14bc26c80b51d3206ec36e824f081d024e005904d00121abc30983970f122a240e48ab7021a0464027801f012507260af8033049617e20e0c0090d5e057c0b18519038214bc2a7861d0392289482681d70b1e00cc25b881e83af14644b881c0839314bc028854c8383072482680090d5e057c28c87990626187430981c10a62012c142824b151217e20eac009047507060e081c9801202d428c87990d5e00f444381290012014447541c18012057c0b18519144a4134019867511d502962e380a5038d057e31285510032002435786250a3217544ef815f0a95067e33985d882c7188c094c55100321a8a07bd04d01ee306a083c85d181504061138bfe81ef0f5c1e1802f04e6307206dc5170cb5034e0cf80df041503262f886d8804f0064109802680ab04740d040278a6200642a886bb004e002474c81df15923dac77482ff0cd6104c36d85071335009e00c85510d76009c7b08e651f1e017c0f685cb02161c3c325805506ca206c2a8405592a2154434180c902b6197c4f08706804f00642a886bb12a214c40e0854902b6186401380db002200740698017109a0154443864b0e3e17e2069c0db003a00642a480270aa218640ad818f06a6034c13f85f91f9200644e940db80321524013815b031e3d9c7e4805506a6274c069cbc31069015600c854902b60322013c15b0aa2009c3e283650c96192415780dd00aa3d9c064c55100af092406d40558036015c0a586ea80331af402a85310032092c7c78f6b01922e94797851b0a92034c1b2816b09f63bc430640d380aa14c400c858f0d7a092c7b58f8f01923cbc28d85490db23d9c083801d068a009c34980d305ae3c8c0f2816a81a70b340bb81290c921d02064c05504961b6412986af01a5006612986af00323c242bd81f481572b2402840839ece02dc00d848e80ab020c09180550106048435940838b1e032402a81590d7a03dc0bb86490156020c5d2889300aa0f042a4852f02023a7c88d41019de23bd207bc0c900aa08ac0b540c981560154041889304a61abc0af852f22561522055c0550d7a020c44982530d5e3a647f9803b223a03dc28c815f0376133436e8797081e02ac06440f7956e013c1298e990d5e00ec07b86bd045602d427d86831116058c0a583f68107015404185470f31020e12986af08e61af40fa822b0cf9015612986af0b1e075c04181c903ce01542a3854508e601441bf87ab006608942b68407075101562c781c903ce020c12986af03ae1af4449810109ca146c019820903aa084410f8e670c9205dc33d80b500aa1e6a10fc15d208e082a108c0830202163c12986af03ae07240f388930a36082401980b51d321af421a87750c9205dc33d845d20a210020eac0830202146c0ea420984a600cc74c86bd0cd6104c11d84048203163c0e481e70106094c35e84cd0a9e19c4297820908323fcc0808251213a1a5c3c88a250ade228c212802f117a0f2c1f289908203020c2c781c903ce1af426682090c96192434b858f0d7a2c3408042098a9e14bc35e84cd0c92224c2c782530d5e075c1fe840083cf1af428c81f50cde13320e4c2530d5e163c0eb81c90a3207d44498f0903ce1b7429783fd1e1214bc129840083eb094c3578473072d079e28c858f04a61abc35e8893099a06ec20c864b03cd072635e867d111607240f3816f0825079e7aa8013049615aa080c89304a61abc23f810103ce146c0478f55002a13820f3c2530066104c74c80b5091e052c24a915b022a14bc8a041c9810607241d481d5824200ca0e4c88b0106094c357858f03ae0ea401980b50bb6075445d408381060ea40e481e702d61af427d81230106163c12986af0e16224c0eb811f1de215242978ef5223627ec4be41e7824607242c782530d5e1c2c35e838b03ce19dc33884cd0a3607d425e811f054e1a1457685fb12f907d62c780830392048c1c581e70b1e094c357870b0d7a19c4266851b0cee14b41c5889303ae047c1538ef10a92119408d911b16761d5a0f3c2530d5e1c2c35e85e71e4605e415388128393020c2c782530d5e1c2c44981d70d7a14643ff86dd0a5e0ff42c7889304a61abc3ff852f0a32107c0ce40838e8a047c20c841304a6163c357870b0972020c0e481e703ea12fc128824b068a16741168365060e24ac34282b483eb163c12986af0e1611fc22c845f0cee05ba0f3c58f04a61abc385854908fe09441a285d7146a0992041c893080a1cc400d80831d323f4408b85488033006478441e590de19da071c34f1115015674c859f021a00f408c80e300aa082416985fc83af13c427b84e90dc62e920e4c6790fe106c67918632835f002447a41ad84ae0e2c116417d85fe10bc0e84179853a0e820bac00b0941025604a80e082e31f74006881482cf1ac407a41618e7222ba0afc5910421036e00587c10c961aec27d81df02d6063c4f2815f046e08f4116809f0dd6036c0a5415f83ce214445f415d8012237209fc7f70b8104f679786d90d82104405e85c0827707a402b837c825b403477686ee825704ac1e38c1482570f241f08d8681fb0d3427940f98022006c0f2838281eb0dc40908b8c81df2e341b880090256439401d8ac908520242066c29d00e502de7c7865c8153) (ReplayFast.packedGroup 6 0x2405943238012262a189c7f9086d0c463fc8886861b1fe41fa42fb80121daa050c7f901410be6004878c85eb002439142ed801222e2173c00908ed0b9600488b085af00243a942d58ff227a2169c7f90e150b260048e9885871fe443842bf8ff21ea215ec7f910c90ae63fc849e85671fe43c442b18ff21722147c009127d0a363fc84aa850b1fe41bf42818ff20cb213fc00911d109f63fc82bc838f1fe40e341bf8ff206fa13dc009115900a63fc802884eb002446a427380122402133c0091139099600488a484c3002444c425d801223f212bc00911fd095600488d684a7002446c4213801223da0ebc00911f107160028031040603ba0bdc17b0009065e66082031ba1009e026802682532f4c02681291856084c5f44129a1fa04a20a1c009223a01240ce40c9807a0d0a01cc0390cc2112c0e24007819217e2002cbdb000e30b40028c1902461962002c00504a6050c0038c2d000a0a5423884490896110c3e98c35186e016461940078e8a001600281231105001660c88810062001487b8c3b044e2f34173860304b9001687b8c3b209a30042ae8c3d000a075c57540058062142c60080070aba15c43b28c3d032e14846178709110209547328ed1179a0ac46068257000a21ea0cbc031032e220c3e5875b1865001e018850b0aba15c43b386cd0ede1bec7838bef15d62dcc2918007037a150c2d9825da09a30f212bcc3d05060a3c60682c70336002c7de8e931ff630dc34184b283af0a0c070828f03ae303212acf8f229e08bc17c8c0084a7013461e424f8d823d7c77b824b06cd056634282051d5d01be00c815900de00741a5891c80df056435e806f081a39ec87586e701e901be35e806e84930bac176870282b30564115804d057108e60958d811afa0f54607407f881e01fc20c41f9836611f42f781f883c3048401241cd896613145fb418383c200c20bdc3e7006103be3a2803101c20f9c5ed408d88aa2a9424686ea8063023401840d5847208543b1408d81c20922032c00901dd00c6018862b03063322018d0f7199237dc28890eb187200c4032808d049637dc0048227190e03546f2859d0b0e43444058df111ce0b22046cdf7199230e46ac855d03060732032cdf721d630e4664824b04a2019464382271ab21574018887b039a0a0c4408f070f021b044004065849601941298f0680cb023403240858c020212032ccc91bee1444643806502f63562032c065046e093c07082539f1e1f2a032ccc91bee1444695824f01c2019461c424f9bb60f6c61c82498242279a0e2c1c50ea1060e87b804503063e046fc4183987200c478388811bee09247c7914f1da208bc6ac8d771df20a3c643800b0a4e060c378874d1bc9092607087ca84831f54026834484771204843422384a611da0e1c6bd0cd5039e74d819c816b00ec1bc40ab80761a9c39d406f9cf60672024c25304a2234c458806f0d820124055805104521b6c82f85450a8e02bc11585a311de02d417280e7068224a2073c22b01ce34940f98cc281cf08ac1eb83c30242377a05ac32b081613148ba889b07dd01be111825304a2234c45888ed05e2224c5d2821704a63a64037905f016a24dc09081c3152610c484180e68447094c12888d3116223b4178883f042e048408c81f881df00ec88b80ee82af14740ab422180121abc2bf9041084a02fc40741b58cba15420d1cf61077e14dc3c841a18d62098a0bed04d055d041613e8105093502ee3a280ba8187073c0d0814a8177030c0e881a3209a047c1818221001223ac45f88b302fa08dc05d41a381860024112817d11d503ae34d81d11f920cda061c0451eaa08847a080eb1cf23e04272863508fa135410f800911d6030c0d188b281d7087c73c8e551f0213940da84d50c6a11f41118337223e0fc407584b28447395400488eb00121abc0508e63001612ca110c21f0012011400580dd044639c434e901b056e1d1411084e9100e1efc0da8515096612641f888ea8443002c0228e710446087c00482b70e8a201c09082208447037400580450899088604b88b2843f1d1411091470442087c18180090016406c15b81750d0a23ac20384e50af20e6a09dcfc9027508863a2821f209a048c326410d8012002c08d878c8047008c009810c843f087c3a2904d0c69087e3a2847d043e0adc80d904d09ca101c26a911e843f002435788eb0d8217948a3883f009214d42bd88391f02147440b8011216213fa10bc18108fe00ba0b2c67702ca1312109c1f317f908461fd8f1e84130bcc1ef844e83db13240dc8bf680cf27bc03384348197032c21d41e7808a0c8a0f2c51b0a9d078e15080450cfd075e02280728393186c1c588650d520da20e0c4d70a3d06b600481ac815302a40f1827e819f0b5c40c80cf1f2a277a0ddc59914ea16347c240cd808203320d8c6c1013639ea04ac369012905ae04c8009023e00f403580530b3607040d8855106ca095c88b80b5002e05ac38a8927055e085414084e9056e03d20d8c1c10132046401e811f00160484004863513ca1aec1aa81df12a206c425c865703750706004803d222e026482685cf0aa203d20d8c6bb036106ee05a85e91d32052a094cbd113f1043610b87148127158c209404d8382002428c80410126012c094810d00d61e64027804c821b1464049804b025207042a6816302be)) (q (ReplayFast.packedGroup 6 0x6f440681bb0b2e359c0638da080e301c4090804d03be1064209802f00ea0db400590e109123ac43648a3a80eb0cdc0648fc880e332d46d4804d044e08ac6d58d4d1b2215743b48701045e07841b6405985060c8417940398002000c01c8059066e1b7c56480ef01fe077c20c845701ea1d2c8a7878702ca08b202cc18b0c5500e600581670316058417280911cf600ec35e8eb0800700040908002806f01ac3d683368007000401783e30d363fcc1e58db28003000c11280008007000c5e5822b0001000e01b8c1b0e8a2f6401a8037183630a45ff855d184e250c281868b0eca137c14181311cfe08bc0ba8f8f1dfe308460e8309073214841ff859504be2f0c605400180e230ac01b8c1b1852016460f855b00723094002866717b20a5c3b48003203a1d9461080011d0605d411d820680e300dc60d803900b2461461480f7184e141460f8c25000a199c1138bff0616041c0a94059800a00e46128037183630a4022805908122f2c03a8c270a0a1e3c3b786fb00e230ac2af8c0b0cca2f62038cc29007230943c780710edd01d601b8745183501c637d914b17b1016601b901b183500e601c803718360164002821f13d9016601b8c1b0072147402283b1183e105c6059009179630a45ec828b1fd500e601b8c1b0f2a00dc60d804500722f646148bcb1fd63ee460f4039850601cc144403798520e8c01c803700b230945ec8075089602ac58a4039874600e202cc05900e22f641d287351d6e089c5178bfe80e301641d1807080b30e8c03a83d90b6211246138059119d00e641e80f71856306c01c8c25017a233c2248059805e016421540bd817a2f6201ccbd90072040205ecb15052e08ac0024071806e306c5ec80710fea2c5409480ab852e08940024037983600dc03acc2b01ee20ea01bcbcb17fe306c01b85b10156233c5ec807100ea00cc117836d045a0d244fe828910f502ae5ff8c1b179615743ae4075a0a63b7c3828e7f0e6e1d941d285bb128101c65e58c1b17b201c45ff8037229e089400280ab1d7601d2055c76f0df60dbc03ac0d10042058c6154071806e143c0388ebd00ea21ec3b2814d050639fc829818d0d0a08bc184815903d102961438238813b04b429785370c6d01fe80d803280af13cc194402786ca008e03b8023004e12d40aa81d900ae0db2013c303004701dc00b802300fe01dc3e0802303b20db401381230f7d009e03b862d00ad008e03b86bb09f61f043238645002e002c4f2894d034e07440138023014a1e5c04e40a59f921a1477885790569027609d81d080ff0d3c3ea4077809a0b440fa85cf013a1aec03b811b05fe029409c868100fe192c32481d1004602ac06080c28157173c04e807703ea046c30b82ff014a01fc09c86bb0d0219240fb85790b9a0cb429e86850775029618282d105c20db203bc1f50d7602ac340835f013a173c34280ab0d7607d434081731e8207bc03b82d1017a0294512870d0d720db2052c2d10c2a029205ec6bb01560b442f6858906d902ae03b85cf013a0b442e6866f0c9606fc77b8205023a01fc5e9862a80ff1a140f483ed047a1eba03bc2a302c602f43ea82a3017a1a94324871903ea01dc03f8a2080ef0a8c05e86a50c92173430a81c70e3207d435d807705761c9c0558418817b17342e38281017a0cda151c2a305f20a8c2e385cd017a16a2151c04d023e1f542e683af007a07d42e785c70b9a0eb415184190b7e2882151c1f504563e520fac5c70b9a07d415142f9809a1c32151c66d0cf207641b682a3062608640e042d18b8e17340fac0bd03ea1f52052c0a506d9065634c819481b31ecc06c41b18afe06c20fcc30503f1067e30f819e81ef057c07b41ff89ce07fa15fc25120e9087606e821c8563048c6b241958d2e065214dc29b0c4d0a26144844e80071104001427f86f62e920ffc4f703fd09a63ca83170d05096e74d834706aa0ce413f863d001109361aa83470b6e002211ac1d908fd083611f82d0841310f41048446839700bc6d383df184d0706217833683730934158413b88460cda077ce65027503660778cc2814b173405240b9841a3282058c00b008201140798eb1037213242ec82690ca637d202fc5e10995016e1258082803f04843a28123022204740198531003e13ac32e80b701821be402f8e65017217ec753832501b1007e02d801f02421d1409180330a62047408880b101da03cc11a88930dd6067409ec41308ce20da058c1210e8a048c01985310016019e342855680b7002c128806f0162027c020801f02421d1409180330a6204740b1813d01da0c944e8823500b6197411582af00ce0c7c12d864280cf2e940b1847f06aa0b94004833905e20cac03381ca827b002c02081210e8a048c019811d0a62070200fc1210e8a048c0198531023a044400586190c5211f42a38f610cba067415f80ad049618147b382f9003e04f215fc4130ac6119c15f883704850d9e35e8f69098d02963fc80a481531fe405441c98ff20722004c00911dd05c63fc817086bb00244624091801202421acc00908010d5600488ec86a3002446341ff8ff207fa016c7f9005901b63fc806c85c31fe4170434f8ff2120a151c7f905450d363fc872e868f002445e43458012228219cc00911a50cd63fc84ba8663002444d432d8ff20dd2192c7f9101d069e3fc81a68167) (ReplayFast.packedGroup 6 0x14601680490826092c1168af3000e00e4128805100af002c758405186aa0ce400490430da2417201cc00705c600b4024805100ba018c164800b00ae0944172856f049608b401c8fe30746218c20984190e521d7c17d405d80ba014400382e300c203bc47282e50b261f5444086c500120cfc19c406180ba014400382e317a60b942bf8e7b0faa1b142b7800107f20f9c65e85d9121501761a38057800e0b8c0288e7b0d8a15bc2bf87d500160bec1fc4051800e0b8c5d2804d094a0d1c2bf80ef03aa0dda003c251000d00d61b980d6802b00d45094007800e451c00a800706060b0a00ec5ab03ba018200ac01505ca0ce41a382eb0b021a6400386c1003a0144004833f00ba0c24005805700ca0b241b58853045202cc86081151f85019617285810d320124032822500da1ef463582330aba3bfc77d8e7f0eca28bc7f28be480db160434c8ce110020f32032c88110023c1a02ec051000e00541728339068e002419f806b0b0200b4024822d0b3a42e420982c90389014634f80070fd601dc0918b0e803b064400a857b005a01240c3813d068e0ce4172857d0d32001c10f8415066a1cc4004800b092e052419f8631012a0712003c58f002a001c00e805100da15142a3805107660a34169802d00ca0d8c48f40518092014402e803280db007400a809b07660b4c032806b80160da2032c02d0092123c209808900c9007600a801d000e0ce40358303002a15142a3801d000e0ce403583b3051a00b4024806d2086281a036c01506720074003806b009208b400581c880d70134172804900a2151c36080c300da09fc319812917ce15542f8850d0ae21db4370806b068e0bac25285f3000208941d5872080d70b94024805101862f9c09488670d8201343198547005a114c00486610cc6124c1128931080e13e2003c0070c5a012402885590065001e2a386c1000e092c81484c6800f15142a38577051a1864159862d069e01ac3eb824b000d01ae30c86c1005a0124049405d8d82092c060401d8a8e151400a86c11fa2051c00e85ef02ee0a341c98ce1028e012402885450f4a13741cf40158d8215fc73d85450a8e01ac1d9828d00ba005403a806b00ba1b0473d85450a8e15fc1d9828d05a60af43608f55002215e43c5407580d615fc03a405d8afe01ac02e8075826a109202ec57f0d8200b473d804908260fcc14285a700d60af42a2854707660a342ce84190c3645042bc82b500ba0594032406b80d61b040168e7b009a151c334806d07e618ea035c6c1003e39ea01dc407125d005600a8f54805b00ec091811f005a406c3db402d80d6007c2c8858f007600b403a825106b2133c3c1846480eb00648be806b875200b40ce915703260d6429785cb00d6007c01d85910b1e057c024815d0416169c22e8ef109963cfc15c865102f2261c2a384510c0e0b8a035c01f0b22163c01d815f005a18ec50f8747041500ee016803b09d6067201dc06b00fd00b6035802d007601d4358803b0cba067201dd01b005a01ac05e402d833a15fc0169147033a00b4035857f015609440b090eb0faa00ec171800b0ca607140f6857f0d620b1c212819309e500ee016819d0afe1f540b0806b00160bdc07781ec806b00ec01a8e3481570674016806b0afe1f540b080f50d62002c0f6402d833a15fc0248251001600b40d882d3060628a2016c3a90b2206745d2889304a2057c2bf801f0236043c05580b5030a057410580df092a00b42fd80f3060d02d6069815c815706740358b3b039e10742a44075875200ca037c573000901ae01e806b009e0d0c0734065845a0126024811f00e9012605a80ab06aa01bc004819d00ea018c128833900b2000c1d1806500920d1c115905c80cb01d403180b50156094402c80030746019205ac0b500ea02ac0ce8303124a3fcc0268048816b026403a40ab816a01d2032c04d00c901d6055801f00ea092c7c780c70a9101d61288074818f44ac0554075845602ac037800b00ea0cc489580d080eb01d4055800b00de031c17d82bd105e023c06840c7815601d40af912b018e15d4068866301b20f6c1eb85c281b316d41f28c4a818f02ac03a912b05ee0c0c141906d0aea031c068c00507ca0f6c6eb40c780ea02ac0af8513174a1aac06386fd1359031e35086d707ca089c418855d0376177c60740ab84a201bc00580c705ae02aa063c0c704560342063c06f00ea09440058331065e031c8758227053a0c9a068c0d9019300141018030818f002c128806f05f602ae115817a80eb01d436080ab0bca164c73d84d50afa0b945e984c703d6002c008869d1e81030e360824b049e030636c85f1009a18ca03ac0c11efa102404f80ab107e010c03a825100b213ac1c182e680b30d5402c82e4818302ac05ec167006502ae89580330d62007c2a4407580ea010c7aa83cd00ea010c000824b045601bc7c790eb17a602ac3ca8f7d1f0218e40578409065612644ce891513420f9c25640ab84963e3c5e98091923600ba03ac24b00ea00cc00f802f0fca060203ac0330d620082038c88f05d90166178833880770fa41e88c50806b319c1e98e4a800700040018039001600ec63f8da9196a01346d58059006a3d5c43d86f51a9a3adc1128ebb1b2100ee0388cb501b636a401d83431b3e0e541258f6d1a2e0134113822b0a5236ac6a68d910aba))) (q (q (ReplayFast.packedGroup 6 0x17ec2578ef508ae03a200ac007002a094435e8e7b00b10056005801b003a001c00a8251005a03d401d805880370054004800d000e00b40858ea720d217ec00d89ef01d2122c246822100b21b140d98242803700243589068802f0024834802d002e0ee43a5830e802f0024834858300921f844f74015801a0054343800906d6092c258826d00a2160c41f86d4802b002400b801b06b600540d09068802b001c00a801d80123d84292401588fe005200dc01700360b9200bc0170966006c003825100b1006e0168fb51cf5005e04b800980120a9c006400984a2002c00b800d0012006c1a5833101c205ea00dc745002d0026024800d045a00b4005800902be0a7c1a590eb22ee0ca40c38191032616f40af801b04a2002c00b800d05ba15fc07784250d361c7423581cd05e9002600b80090afe007401f85be803b00b400f8f4b003603bc00680e3000e0944005801705ba1d140e6891b05e9002601680490496007c20a800d01c608b410d8251000e006c00581ab002e0b7419c82e506aa00248218061136e052432a82590e56007438b803906c207140e983410582098200fc00d01c6002c26280c50019005e128800b002d00760598126802f06ac00e800d05ba001c01680490832104c2518017003e0fc400482e506aa0ce435a854107121cac3be8151068a0d0423d8f1e803f003400e802d0092104c4d2801780920d9400b824102dd007600682a900160a7c0af8049001a00b4209834b1d62018200dc2f7001b0074003802d0092007c17182cd001a134402d84ca801b092c00f82510016007400382e3058e0b74006832f1f1e43ac00d86bd06d213cc40581930966096a00dc00d003e094400e8f8f0016001c17182c7098e39ec008801b00a600a4003801f068e0b8c00e82c71f02100a014c02d0092106443484b91399007e1288029003e092c00e8f8f006601740038e7b00b20f32019c24b003a3e3c35e86910d1e017400680070b220f34019856f020601aa019c3cd01ea0164022831080530074019824b0016019400e87e50052001c0c0860e80cb00742988066805300740038029005e01743588c4f0a6213440da8f091e6614044af405d803a00ce2c186cb02cd00a600386ff133d0076003801d005200cc02e8bd3107e09443c8856f00ca00bc4cf81751de9019600e802900ba0944003883f0f2215bc5e982e50afe1f54235805f80160bd202ec01d06ee00a602e8ff300520944006832f000e00b4024891b0832128c78f827a80bb001c128801d0aa600a400e80070242024202bc06300060e8c028c02d00921062014c02904a2001c0288071111e0bbc12a4051803a0484017402980c6007401483d7000500a6128801d000e223c2b7906908d90076128801d000e0b8c00580ff001a00b4024801906d21fec0148051082610641f583f1094615fc006801906d206ac29f800705c60b74197859109961e9c2f080fd025e0174460805705d901760d5853f00ba099c12a860b04a501761c0872d0e4a015c1398f5d03ad015e23d906680a3001c171800d01fe007400583690ff600e62b381e48053001c171800d01fe007400583690ff606ac29f82dd065e0ce41aa824d0d6e0e14395877d00be182200ec00b0072264c014800705c603fc006883f05b6078c003800d05c603fc41f82db02ae43ac128824b00720b740168049082a45541b48319003a0fc420e81170d7e12cc0e681811c9a1c0c3448478803b0b94126801c8053094400382e301fe00e4006802d00a2101c41f822505b626bc0ab90eb001a001c016915501160da40a08277049a15fc18881ff074e00a2028c051001a00b402481e3082901461288007107e204a01cc049005a0b24125800d000e0b8c005836b022620fc16d8039016615fc3ea80bf08ea3ac201cc251024a00b414d87bb024e16941b481c3029500360168049001a00e42bf8e7b0faa1b1400582fb00a203847584051801a00e42bf87d51cf61b1400582fb02f500e600690eb107e014401c802d009203fc16d822d00ae1f542e888e70a6a01e202bc25100160b941a3800706aa0144006800905f616dc2ec90f080a30034016804900a201742e88057083210540308e7b0d8a019400582fa80cb160c0bd40618092018202bc05d00a200b402b840709d60d1c6b280450496043202bc02d0092104c02b80618496251c1164057801a00b402485d100ad017600680070bb243ac01680490d7a0d9c4738011003612e47c0886880a300348758039000e00b4163805100ba0d541a382e519c20bbc2ec88e70972098c10b405d800e15fc3ea85d880a31ac402e800d068e39ec36285d100a1017600685d100720b1c00386b104a201441aa833920ba0022028c0dd000e15fc0588310801b0144358802d0092001c028808f0a5e3c2420c84a3082616442c78039045a09441258af30482017401982dd0da2002c17d8005001a0b2c06883e505620c8a006c00d10250176016800700a214bc2c7808f0092104c125822d15e609048a08419001613b482d4051800e01440f2852d0afa146c2688ba50072017422f89db1cf101761288591009a001c02881e50afa146c2688ff3174a224c01c805d06aa0d1c1728339001216dc19f87a280bb00b402482d5084a0fc40cc8171045901460038ba5005a012400c8f510b1e16440288057068d) (ReplayFast.packedGroup 6 0xdc0988881012e26b473286f7001e035c3b085ff0629014e13682710026007406e804b048e09640018053001e17c428a847d01f2068c0514053850600a4029800b00fe24344bc814f1339014e58a8036809f11ac0b1807080970064009808c808701ec116401380260e2c1128021002600b617f800e80270a840098349048e016c7de40138542004c73085e3000e09fc0214013803200a400182a1000e03741978259002608f410682cf0d5a05a417e81a5070e1cac389802d00aa001c01480590c6a16c414c82eb002900b60148059049200b410b83530b5d004e00c82250026013401987d10265004e00180128087016400182ab052a000403983e9039500e60cd804a806f000c0474025823e00da004c11f00120062001c0150072000c08f8025006f0dac164803d02420464027827c804b009408f8043006e0062012c0430032047c01c800b00d6014c043802510c500de0078009807a04843a480530686002401b81b880a30c0c007404380860a0c04c404f859200ec026803300a220dc3e885be808702440464003809e010c0488043009e00e403185830e8a0e8c1c58003040207cc14a828703f6079c6874043809e1d141d1803900c600a42c18019044a08bc02180750005010e16e82eb0f8e1f6476f8042809f0234027807580ea003a027c0390052018c1d1800305e20064116821501c2002c035806d067500e6115808d00322b2455b804f00ba162c01c408d83b2003a03fc2f701fe01fc3418f231f9d01fe2e98a89055a033a039c007005d01c602c80070525005e0388017001d01c600c807100e600ac0194073800e01c4026807300661f440ea803880e7006402d805900e201343a281b31d9a3bb400786c301060874379883480e301c402f8007001e00640d980150d8607e477b886d00e5010e05c8043040207cc67f40738fd201b40c583c507ba027469d8db303e6337202fc05f003101c600c805b00bf00ac007405b800e1e14258800b06410156019800b0e8a00e401d805506be2a647584055806600ec01c8a25004e3d041148745009a08ac78b87d1082612742308424804f0894010c07100310076005801d0032001c0078027099213147a68038803b003c0fc8234802300e45e983f10b89001e00e805f0242048c003828f00e616c42e581290029001e01d801100161a14003805f004214cc29d852f00aa1a541ce405588fe0ed401c40118246002c00e846b0dd6004426484c321c2052421083330421004608e800b0f5e1bac3428111000e017c00883bd09de04f2008c11d00161ebc003805f0836007402f808d0dd6002c08e851f0d0a0154008819f032a06da02ac31d00fe13148bc838d036d004608e800b0f5e1bac28f80550222048c02c822d05620c7c18d805b1786081411b84e900210076005811d000e017c01d80390832103c20e87ae800f024c02f82b709ca406c003841522820072049c12300be406c20385cb0e8a0484009cbd3002900460088013015207c2045c227069a09e40ed80f880ff0d4c25c884680bf017c03cc06d001d01ce115804100e6022202fc05f01ea04740888123001614c400784d70c521a142d0863f027d017e090812300b2017c00f804d1069017e07a803300ae08a4701405b85b23ef2012c4270071008634a9060803f01e4010401d801604743d8401b846e2f4a007c00b003e003c00c8029002a0bc423d8a4d00b600e401d84a91e9a006a007c01d00b2003c005801f00fe016c2dc8066803b003c005801f00fe166c02d81a9003a03ec033400f803e0b7400a82ef00b2003c1ab8024801f007c00a82ef00b203cc07682dd036611fc02f800f13963a9c15083910d2200e4050808b1f1e109202fc01f05d2017a048c35700b1023e4f187108117162c7e483b7061902261578d6500b1014e02987fc81073bdc02689e480ff150400a4079814a1842021cc8b046202e2003cf7d08121034021803900f208ac0038015225613ac1b0801c80f308ac134403784321e7a003c007006d01d600380ea80e3001c0e0406d800e02ea035c00702d5019e00381ae80cb001c0d64061800e0d7202fc00706a10176003862e80b7001c1324059800e1612025c0070095015e003818e80a3001c4a84049800e2662022c007227100fe003815a8077001c0ef4039800e0cda019c0070aa100b600386c68053001c13a401f800e097200ec00704ad006e00382128033001c1b64017800e074200ac0070c550036145830080130c0c31a400780160944125800d002e00540048007005a012423f89cb0bf6134404184ca801b005c00d801500120034003802d009200bc02c8019016e13f428d8eb080370024003846b049628fa00bc0150b1e0134004800d04961b6400b8ff3007a050a00bc01500120dda00ac01b00c600540048251003a000c1d1824b0012006c00582c9002e0034003802d0092085c41f834b08263ac43f084c5092202cc08a8ef48037092c00a80090036277400a800917a6399407a401b802a005c25180071236094400d8a4d04f5007600382e6802f005c00a801b800e094411140178012015c0068251000e00541a580171236017a00bcbd31cca0f3200ac009002a006c4e580170d62015c1e640178012001c00a82170036002c4e5802d0d62098c25c80170799006e00a8009000e00b410b8ea720d2)) (q (ReplayFast.packedGroup 5 0x3607980588007047c0018283000e011a000c0010075001602280588007014402c40018026000c002822b044e027c056800d011216c4026904d0002005444080370252003c011801b00322a9c0c486c300221e4a00dc283135a1bc473f8013000608bc1378e6502561d6410781368003000402c400d80a20014115801b000e016400680130006012c0038059001a00b200dc0af0456003c011800703b209ac00188830e8a0342002c0130006010400f8021011208b402680050036017a002c003002605f44d88283011201342848ea10de239bc11680f1001e008c0158019045e0fb410a86cf000a00c401483e11a49008600f822506ae004c0078f410041007e020805900f2007c000c0010072001c1ef802e803f01e402c8041003e01340038034803f003c02c80130006007c02181b3071a07e4003809c8087000c02c8013003e003c1128019048a11f40058043083100363a28053209a0032020c00f06060104009800300b201e400380490097057c3a7806f07be1582024c007005901061128041008a015c019803f02be1d1403280590092091450c85788093004c0018108808301040018047801e01b43db4043801e010c00989cc808701dc034404180a2001a01cc039051625fa01cc0131ae20a446b34001800600141488000806b004c0018208805f004c0178291050e35ca016c0030f6d003600982970019004e03c80128053060c0024013805200d4019802d0052010c01c80290026012c01683ed046e01640268003009e020c020827f01ca01f477682c48087004c016802900b2010c0bf80cd0459010e001833d052e04a201ac0290066004c011802903b200b40258035001609ac17f862d0006015c08280a6806b01640268003009e020c776827f1f8201f2016c02900660c0c00980290096000c01a8eed005a00a4009804b01e600cc114826f07da027c01d4035802600a4026804b00061d24079811d02221bac0198057006a11f40408771042a09142bb823f028900d60198229046e010c137402d80660134041827f1a9e0202014c04700b200a402580130006091c01680491da21e0402982970069014e00180c8809300a4023804b005a016400980031e0e07f42d280dd0016014a016c04b048e011c014801300060124005802d060e008c13590ba805b00b4014405382360354729822c8093048c014404780a200a60258013048e012406e800700522a2410a822d0116394a014c0590052000c31a82490002011c4408297032d011e042800b1dda011c574826a80930a940248635001d01260298013003a012c0018049002a006c16f80ca8093007414180490006) (ReplayFast.packedGroup 3 0x4003801506d6000401e800b1cf900060018011001a003c0368023000204842438009009a00943e8806100b90006002804d001e01b400880570026005428a801d0002019a00ac00f00da0062009c011001e008c0068061000a01340368003044a004c7a0801b08fa005c00a401b8fa215247328020800b01e400d4003823e000c01982ff000a013402b803f0e8a009c2ee801f00de0f7c3a74027800600cc17f82bf004d00260048058800f0a0c00340238056016200bc245002d008635c80168003000421f401f8506380a00dc00102d90066000906c802b00043dc401385420162008c0ed00b1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26917 : (runProg 6 (evenMask 217) (s26917,get4 s26917 0) p26917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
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
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h40 h48 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u39 := (R u48 (R u40 (R u36 Z2035 36) 40) 48)
  have u38 := (R u48 (R u40 (R u36 Z2041 36) 40) 48)
  have u56 := (R u48 (R u40 (R u36 Z2047 36) 40) 48)
  have u8 := (R u48 (R u40 (R u36 Z2048 36) 40) 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26917 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4358 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z985,(R Z5679 u38 38),Z985,Z985⟩,⟨Z1920,Z6782,Z1920,Z1920⟩,⟨Z3085,Z7738,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z232 65),(R Z4684 u56 56),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1287,Z6010,Z1287,Z1287⟩,⟨Z2295,Z6977,Z2295,Z2295⟩,(R Z3227 u118 118)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4903 u8 8),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1432 76),Z6290,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2540 113),(R Z7305 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3517⟩,⟨⟨(R u15 Z731 15),(R (R Z5261 u84 84) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),Z6584,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z2841 127),Z7594,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4426,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1063,(R (R (R Z5793 u38 38) u39 39) u56 56),Z1063,Z1063⟩,⟨(R Z2025 u104 104),Z6823,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3110,Z7765,Z3110,Z3110⟩⟩,⟨⟨Z284,(R (R Z4761 u8 8) u106 106),Z284,Z284⟩,⟨(R u74 Z1320 74),Z6062,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2347,(R Z7190 u82 82),Z2347,Z2347⟩,(R u127 Z3258 127)⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R Z5108 u106 106),(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨Z1491,Z6412,Z1491,Z1491⟩,⟨(R u49 Z2597 49),(R Z7341 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3595⟩,⟨⟨(R u79 Z755 79),(R Z5306 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6664,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2943 113),Z7646,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z3982 u8 8) u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4502 u56 56),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1167,(R (R Z5825 u39 39) u56 56),Z1167,Z1167⟩,⟨Z2142,Z6842,Z2142,Z2142⟩,⟨(R u63 Z3137 63),Z7834,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4824 u8 8),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1363,(R Z6192 u82 82),Z1363,Z1363⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7237 u82 82),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5158 u38 38) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,Z6474,Z1516,Z1516⟩,⟨(R u36 Z2667 36),Z7392,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5533 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,Z6706,Z1817,Z1817⟩,⟨Z2989,Z7677,Z2989,Z2989⟩,(R Z4046 u8 8)⟩⟩,⟨⟨⟨Z139,(R (R Z4596 u38 38) u106 106),Z139,Z139⟩,⟨Z1247,Z5966,Z1247,Z1247⟩,⟨Z2236,Z6875,Z2236,Z2236⟩,Z3194⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4873 u8 8) u38 38) u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,Z6234,Z1396,Z1396⟩,⟨(R u49 Z2522 49),(R Z7279 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3378⟩,⟨⟨(R u74 Z704 74),(R (R Z5228 u84 84) u106 106),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1542,Z6534,Z1542,Z1542⟩,⟨(R u49 Z2719 49),Z7458,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3774⟩,⟨⟨Z940,(R Z5589 u38 38),Z940,Z940⟩,⟨(R u36 Z1834 36),(R Z6759 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z3018,Z7702,Z3018,Z3018⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4378,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1037,Z5707,Z1037,Z1037⟩,⟨Z1957,Z6790,Z1957,Z1957⟩,⟨Z3093,Z7743,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z239 65),Z4706,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1292,Z6020,Z1292,Z1292⟩,⟨Z2326,Z6996,Z2326,Z2326⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z556 79),(R Z5062 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,Z6308,Z1447,Z1447⟩,⟨(R u49 Z2544 49),Z7322,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3553⟩,⟨⟨(R u79 Z743 79),(R Z5267 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1631 u24 24),(R Z6596 u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2850 127),Z7624,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4450,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1110 86),(R (R Z5801 u38 38) u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2083,(R Z6827 u118 118),Z2083,Z2083⟩,⟨Z3114,Z7770,Z3114,Z3114⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4770 u8 8) u84 84),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1327,Z6084,Z1327,Z1327⟩,⟨(R u48 Z2352 48),(R Z7216 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u76 Z610 76),(R Z5119 u39 39),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1496,Z6432,Z1496,Z1496⟩,⟨(R u49 Z2610 49),Z7349,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3615⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5419,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6674,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2953 113),(R Z7650 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4512,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5841 u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2150,(R Z6846 u118 118),Z2150,Z2150⟩,⟨(R u127 Z3153 127),Z7841,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4836 u8 8),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1370,(R Z6204 u82 82),Z1370,Z1370⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7245 u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3317⟩,⟨⟨(R u79 Z660 79),(R (R Z5169 u39 39) u56 56),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1528 86),Z6490,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2694 u100 100),Z7396,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3733⟩,⟨⟨(R Z885 u22 22),(R Z5554 u38 38),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u36 Z1822 36),Z6715,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2995,Z7681,Z2995,Z2995⟩,Z4146⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4618 u38 38),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1259,Z5978,Z1259,Z1259⟩,⟨Z2241,Z6880,Z2241,Z2241⟩,Z3200⟩,⟨⟨(R u65 Z452 65),(R (R Z4878 u8 8) u39 39),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,Z6250,Z1403,Z1403⟩,⟨(R u113 Z2527 113),(R Z7287 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3456⟩,⟨⟨(R u74 Z709 74),(R Z5235 u84 84),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1549,Z6546,Z1549,Z1549⟩,⟨(R u113 Z2744 113),Z7569,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3813⟩,⟨⟨(R Z964 u84 84),Z5597,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z1838 36),(R Z6763 u82 82),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z3037 63),Z7722,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4202 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4396 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R (R Z5729 u39 39) u56 56),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1972 u104 104),Z6809,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3097,Z7755,Z3097,Z3097⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z4728 u56 56),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1299,Z6028,Z1299,Z1299⟩,⟨Z2330,(R Z7177 u82 82),Z2330,Z2330⟩,(R u127 Z3250 127)⟩,⟨⟨(R u76 (R u74 Z595 74) 76),(R (R Z5070 u56 56) u84 84),(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨Z1467,Z6330,Z1467,Z1467⟩,⟨(R u49 Z2548 49),(R Z7330 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3563⟩,⟨⟨(R u79 Z747 79),(R (R Z5283 u38 38) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1655,Z6612,Z1655,Z1655⟩,⟨(R u88 Z2903 88),Z7633,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4466,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1141,(R (R Z5814 u38 38) u56 56),Z1141,Z1141⟩,⟨(R Z2131 u106 106),Z6831,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3119,Z7788,Z3119,Z3119⟩⟩,⟨⟨Z295,(R (R (R Z4776 u8 8) u39 39) u84 84),Z295,Z295⟩,⟨Z1341,(R Z6172 u82 82),Z1341,Z1341⟩,⟨(R u48 Z2360 48),(R Z7226 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u15 Z621 15),(R Z5131 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1501,Z6450,Z1501,Z1501⟩,⟨(R u113 Z2624 113),Z7353,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3620⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5509,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1763 u106 106),(R Z6682 u118 118),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2965,Z7656,Z2965,Z2965⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4526 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5852 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2212 u47 47),Z6852,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3164 127),Z7850,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4850 u8 8) u38 38),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1382,(R Z6216 u82 82),Z1382,Z1382⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z7252 u82 82),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3322⟩,⟨⟨(R Z692 u10 10),Z5186,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u86 Z1534 86),Z6500,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7429,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3756⟩,⟨⟨(R Z889 u22 22),(R Z5561 u39 39),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u36 Z1826 36),Z6728,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z3006,Z7686,Z3006,Z3006⟩,(R Z4160 u39 39)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4644 u39 39),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1265,Z5986,Z1265,Z1265⟩,⟨(R u48 Z2248 48),(R Z6905 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3213⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R (R Z4883 u8 8) u106 106),(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨Z1412,Z6264,Z1412,Z1412⟩,⟨(R u113 Z2531 113),(R (R Z7292 u82 82) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3488⟩,⟨⟨(R u74 Z714 74),(R (R Z5244 u56 56) u84 84),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6558,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7578,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3823⟩,⟨⟨Z969,(R Z5623 u38 38),Z969,Z969⟩,⟨Z1899,Z6769,Z1899,Z1899⟩,⟨(R u127 Z3051 127),Z7727,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4224 u39 39) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4418,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1053 86),(R Z5737 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6818,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3105,Z7760,Z3105,Z3105⟩⟩,⟨⟨Z275,(R Z4755 u8 8),Z275,Z275⟩,⟨(R Z1311 u10 10),Z6040,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2342,(R Z7184 u82 82),Z2342,Z2342⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z5102,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1479,Z6402,Z1479,Z1479⟩,⟨(R u113 Z2569 113),Z7334,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3578⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5295 u56 56) u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6654,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2921 49),Z7640,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3903⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4482 u39 39),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1158 88),(R (R Z5818 u39 39) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2137,Z6836,Z2137,Z2137⟩,⟨Z3123,Z7795,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z340 79),(R Z4815 u8 8),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1349,(R Z6184 u82 82),Z1349,Z1349⟩,⟨Z2382,(R Z7233 u82 82),Z2382,Z2382⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z645 79),(R Z5139 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,Z6460,Z1507,Z1507⟩,⟨(R u113 Z2635 113),Z7361,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5520,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u100 100),Z6690,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2981,(R Z7665 u118 118),Z2981,Z2981⟩,(R (R Z4024 u8 8) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4546,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,Z5954,Z1235,Z1235⟩,⟨Z2223,Z6869,Z2223,Z2223⟩,Z3177⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4858 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1392,(R (R Z6226 u82 82) u118 118),Z1392,Z1392⟩,⟨(R u49 Z2514 49),(R Z7256 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3328⟩,⟨⟨(R Z696 u10 10),(R Z5223 u84 84),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1538,Z6516,Z1538,Z1538⟩,⟨(R u49 Z2705 49),Z7441,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3762⟩,⟨⟨Z924,Z5576,Z924,Z924⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z6752 u82 82),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R Z3014 u106 106),Z7693,(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4654 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1282,Z5994,Z1282,Z1282⟩,⟨(R u36 Z2256 36),Z6931,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3222⟩,⟨⟨(R u15 Z531 15),(R Z4896 u8 8),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1424,Z6280,Z1424,Z1424⟩,⟨(R u113 Z2535 113),Z7297,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3495⟩,⟨⟨Z721,(R (R Z5251 u84 84) u106 106),Z721,Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6566,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2824 63),(R Z7586 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3849⟩,⟨⟨Z978,(R Z5654 u38 38),Z978,Z978⟩,⟨Z1906,Z6776,Z1906,Z1906⟩,⟨(R u127 Z3062 127),Z7731,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4242 u56 56) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4360 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,(R Z5688 u106 106),Z986,Z986⟩,⟨Z1922,Z6783,Z1922,Z1922⟩,⟨Z3086,(R Z7739 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z233 65),Z4690,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1288,Z6012,Z1288,Z1288⟩,⟨Z2300,Z6981,Z2300,Z2300⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z550 79),(R Z5059 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1436 76),Z6292,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2541,Z7306,Z2541,Z2541⟩,Z3521⟩,⟨⟨(R u15 Z732 15),(R Z5263 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),Z6588,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2846 127),Z7596,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4436 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,(R (R Z5797 u38 38) u106 106),Z1075,Z1075⟩,⟨(R Z2027 u104 104),Z6824,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3111,(R Z7766 u118 118),Z3111,Z3111⟩⟩,⟨⟨(R u86 Z285 86),(R Z4763 u8 8),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1321,Z6064,Z1321,Z1321⟩,⟨Z2348,(R Z7191 u82 82),Z2348,Z2348⟩,(R u127 Z3259 127)⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z5114,(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨Z1492,Z6416,Z1492,Z1492⟩,⟨(R u49 Z2598 49),Z7342,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3602⟩,⟨⟨(R u79 Z757 79),(R (R Z5310 u56 56) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1712,(R Z6668 u118 118),Z1712,Z1712⟩,⟨(R u113 Z2946 113),Z7647,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z3984 u8 8) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4504 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1174,(R Z5826 u39 39),Z1174,Z1174⟩,⟨Z2144,Z6843,Z2144,Z2144⟩,⟨(R u63 Z3140 63),Z7836,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z349,(R Z4825 u8 8),Z349,Z349⟩,⟨Z1364,(R Z6194 u82 82),Z1364,Z1364⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7238 u82 82),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z657 79),(R Z5160 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1519,Z6476,Z1519,Z1519⟩,⟨(R Z2669 u56 56),(R Z7393 u118 118),(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3718⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5535 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6708,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2990,Z7678,Z2990,Z2990⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4600 u38 38),Z141,Z141⟩,⟨Z1254,Z5968,Z1254,Z1254⟩,⟨Z2237,(R Z6876 u118 118),Z2237,Z2237⟩,Z3195⟩,⟨⟨(R u65 Z447 65),(R (R Z4875 u8 8) u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,Z6242,Z1398,Z1398⟩,⟨(R u49 Z2524 49),(R Z7282 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3380⟩,⟨⟨Z706,(R Z5229 u84 84),Z706,Z706⟩,⟨(R u86 Z1543 86),Z6536,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2738 113),Z7485,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3794⟩,⟨⟨Z941,(R Z5591 u106 106),Z941,Z941⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z6760 u82 82),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u63 Z3024 63),Z7708,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4388 u38 38),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1038,(R (R Z5722 u38 38) u56 56),Z1038,Z1038⟩,⟨Z1959,Z6806,Z1959,Z1959⟩,⟨Z3094,Z7744,Z3094,Z3094⟩⟩,⟨⟨Z244,Z4708,Z244,Z244⟩,⟨Z1293,(R Z6022 u118 118),Z1293,Z1293⟩,⟨Z2327,(R Z7173 u82 82),Z2327,Z2327⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z5064 u38 38) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1452,Z6310,Z1452,Z1452⟩,⟨(R u49 Z2545 49),Z7324,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3557⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5277 u38 38) u39 39) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u88 Z1643 88),Z6600,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u127 Z2852 127),Z7626,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4458 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5804 u38 38) u56 56),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2084,Z6828,Z2084,Z2084⟩,⟨Z3115,Z7775,Z3115,Z3115⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4771 u8 8) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u74 Z1330 74),Z6088,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2354,(R Z7217 u82 82),Z2354,Z2354⟩,(R u127 Z3263 127)⟩,⟨⟨(R u76 Z611 76),(R Z5120 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1497,Z6436,Z1497,Z1497⟩,⟨(R u113 Z2621 113),Z7350,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3616⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5430,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6676,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2955 113),Z7651,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4518 u38 38),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5842 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2153,Z6847,Z2153,Z2153⟩,⟨(R u127 Z3154 127),Z7843,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4838 u8 8),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1371,(R Z6210 u82 82),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7247 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3318⟩,⟨⟨Z669,(R Z5172 u106 106),Z669,Z669⟩,⟨Z1529,Z6492,Z1529,Z1529⟩,⟨(R Z2695 u84 84),(R Z7397 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3735⟩,⟨⟨(R Z886 u22 22),(R Z5558 u38 38),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6719,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨Z2998,Z7682,Z2998,Z2998⟩,(R Z4154 u38 38)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4624 u39 39) u106 106),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1260,Z5980,Z1260,Z1260⟩,⟨Z2242,(R Z6881 u118 118),Z2242,Z2242⟩,Z3201⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R (R (R Z4880 u8 8) u39 39) u56 56),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1405,Z6254,Z1405,Z1405⟩,⟨(R u113 Z2528 113),(R Z7289 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3458⟩,⟨⟨(R u74 Z710 74),(R Z5236 u84 84),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1553,Z6548,Z1553,Z1553⟩,⟨(R u113 Z2745 113),Z7573,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3814⟩,⟨⟨(R Z965 u84 84),(R Z5599 u38 38),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1871,Z6764,Z1871,Z1871⟩,⟨(R u127 Z3045 127),Z7723,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4206 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4398,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),(R Z5732 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6813,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3099,Z7756,Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4732,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1301,(R Z6034 u82 82),Z1301,Z1301⟩,⟨Z2331,(R Z7178 u82 82),Z2331,Z2331⟩,(R u127 Z3251 127)⟩,⟨⟨(R u76 Z599 76),(R Z5071 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1470,Z6336,Z1470,Z1470⟩,⟨(R u49 Z2549 49),Z7331,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3566⟩,⟨⟨(R u79 Z748 79),(R (R Z5284 u38 38) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6616,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2906 u104 104) u118 118),Z7634,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4470,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,(R (R Z5815 u38 38) u56 56),Z1142,Z1142⟩,⟨(R Z2133 u106 106),Z6833,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3120,Z7790,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4781 u8 8) u56 56) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,(R Z6174 u82 82),Z1343,Z1343⟩,⟨(R u48 Z2361 48),(R Z7227 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z622 15),(R Z5135 u56 56),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,Z6452,Z1503,Z1503⟩,⟨(R u113 Z2632 113),Z7357,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3632⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5510,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1765,(R Z6684 u118 118),Z1765,Z1765⟩,⟨Z2969,Z7657,Z2969,Z2969⟩,(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4530,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5856,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2214 u47 47),Z6853,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z423 1),(R (R Z4851 u8 8) u39 39),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1388,(R Z6218 u82 82),Z1388,Z1388⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z7253 u82 82),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3324⟩,⟨⟨(R Z693 u10 10),(R Z5191 u56 56),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u86 Z1535 86),Z6504,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2699 u84 84) u100 100),Z7431,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3758⟩,⟨⟨Z917,(R (R Z5563 u39 39) u56 56),Z917,Z917⟩,⟨(R u36 Z1827 36),(R Z6748 u82 82),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z3009,(R Z7687 u118 118),Z3009,Z3009⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4646 u39 39),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1267,Z5988,Z1267,Z1267⟩,⟨(R u36 Z2250 36),(R Z6914 u82 82),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3215⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R (R Z4884 u8 8) u106 106),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨(R Z1415 u12 12),Z6270,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u113 Z2532 113),Z7294,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3489⟩,⟨⟨(R u74 Z715 74),(R Z5245 u84 84),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6560,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7583,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3842⟩,⟨⟨Z972,(R Z5633 u106 106),Z972,Z972⟩,⟨Z1900,Z6770,Z1900,Z1900⟩,⟨(R u127 Z3056 127),(R Z7728 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4226 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4419,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1057 86),Z5741,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2015,Z6819,Z2015,Z2015⟩,⟨Z3106,(R Z7761 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u86 Z276 86),(R Z4756 u8 8),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1315,Z6052,Z1315,Z1315⟩,⟨Z2343,(R Z7185 u82 82),Z2343,Z2343⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z5103,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1480,Z6404,Z1480,Z1480⟩,⟨(R u113 Z2570 113),Z7338,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3585⟩,⟨⟨(R u79 Z752 79),(R (R Z5296 u84 84) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6656,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2927 49),(R Z7641 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z3907 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4484 u39 39),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z5820 u39 39) u56 56) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2138,(R Z6837 u118 118),Z2138,Z2138⟩,⟨Z3124,Z7804,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4817 u8 8) u38 38),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1350,(R Z6186 u82 82),Z1350,Z1350⟩,⟨Z2383,(R Z7234 u82 82),Z2383,Z2383⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z646 79),(R Z5141 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,Z6464,Z1510,Z1510⟩,⟨(R u113 Z2636 113),Z7367,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5521,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),(R Z6696 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2984,Z7673,Z2984,Z2984⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4550,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1236,Z5956,Z1236,Z1236⟩,⟨Z2224,Z6870,Z2224,Z2224⟩,Z3182⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R (R Z4868 u8 8) u38 38) u39 39),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1393,(R (R Z6228 u82 82) u118 118),Z1393,Z1393⟩,⟨(R u49 Z2515 49),(R Z7260 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3352⟩,⟨⟨(R Z697 u10 10),(R Z5224 u84 84),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1539,Z6522,Z1539,Z1539⟩,⟨(R u49 Z2706 49),Z7444,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3763⟩,⟨⟨Z934,Z5580,Z934,Z934⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z6753 u82 82),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R Z3015 u106 106),Z7694,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4664 u56 56) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1283,Z5996,Z1283,Z1283⟩,⟨(R u48 (R u36 Z2259 36) 48),Z6934,(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4897 u8 8),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1426 76),Z6282,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2536 113),Z7301,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3496⟩,⟨⟨(R u15 Z726 15),(R Z5256 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6568,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2834 127),Z7587,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3854⟩,⟨⟨Z979,(R Z5656 u106 106),Z979,Z979⟩,⟨Z1911,(R Z6777 u118 118),Z1911,Z1911⟩,⟨(R u127 Z3063 127),Z7735,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4244 u56 56) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4370,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z990,(R Z5692 u106 106),Z990,Z990⟩,⟨Z1923,Z6784,Z1923,Z1923⟩,⟨Z3087,Z7740,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z237 65),Z4692,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1289,Z6016,Z1289,Z1289⟩,⟨(R Z2318 u47 47),Z6988,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z551 79),(R Z5060 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u76 Z1439 76),Z6300,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2542 49),Z7320,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3524⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z5265 u56 56) u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1629,Z6590,Z1629,Z1629⟩,⟨(R u127 Z2847 127),Z7600,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4440 u39 39),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z5799 u38 38) u56 56) u106 106),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2028 u104 104),Z6825,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3112,Z7767,Z3112,Z3112⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4765 u8 8) u56 56),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u74 Z1324 74),Z6068,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R u48 Z2349 48),(R Z7199 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u76 Z608 76),Z5115,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1494,Z6428,Z1494,Z1494⟩,⟨(R u49 Z2608 49),Z7343,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3613⟩,⟨⟨Z758,(R Z5312 u84 84),Z758,Z758⟩,⟨(R Z1737 u38 38),Z6670,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2947 113),Z7648,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4510,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1181,(R (R Z5835 u39 39) u56 56),Z1181,Z1181⟩,⟨Z2147,Z6844,Z2147,Z2147⟩,⟨(R u127 Z3151 127),Z7837,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4827 u8 8),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1366,(R Z6196 u82 82),Z1366,Z1366⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7243 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z5162 u38 38) u56 56),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1522 u22 22),Z6482,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2678,Z7394,Z2678,Z2678⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5541,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1820 36),(R Z6712 u118 118),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2991,Z7679,Z2991,Z2991⟩,Z4138⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4604 u38 38),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1256,Z5970,Z1256,Z1256⟩,⟨Z2238,Z6877,Z2238,Z2238⟩,Z3196⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4876 u8 8) u39 39) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1399,Z6246,Z1399,Z1399⟩,⟨(R u113 Z2525 113),(R Z7284 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3451⟩,⟨⟨Z707,(R Z5230 u84 84),Z707,Z707⟩,⟨(R u86 Z1544 86),Z6538,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2739 113),Z7567,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3810⟩,⟨⟨Z960,(R Z5595 u56 56),Z960,Z960⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z6761 u82 82),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u63 Z3025 63),Z7709,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4390 u39 39),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1044 u22 22),(R Z5723 u38 38),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1968,Z6807,Z1968,Z1968⟩,⟨Z3095,Z7747,Z3095,Z3095⟩⟩,⟨⟨Z247,(R Z4722 u56 56),Z247,Z247⟩,⟨Z1295,(R Z6024 u118 118),Z1295,Z1295⟩,⟨Z2328,(R Z7175 u82 82),Z2328,Z2328⟩,(R u127 Z3248 127)⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R Z5066 u84 84) u106 106),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1464,Z6312,Z1464,Z1464⟩,⟨(R u49 Z2546 49),Z7328,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3559⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5278 u38 38) u84 84) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u88 Z1647 88),Z6608,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2855,Z7629,Z2855,Z2855⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4460 u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z5808 u38 38) u56 56),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2108,Z6829,Z2108,Z2108⟩,⟨Z3117,Z7782,Z3117,Z3117⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4773 u8 8) u84 84),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u74 Z1333 74),Z6100,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2355,(R Z7222 u82 82),Z2355,Z2355⟩,Z3264⟩,⟨⟨(R u76 Z616 76),Z5125,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1499,(R Z6444 u118 118),Z1499,Z1499⟩,⟨(R u113 Z2622 113),(R Z7351 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3618⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5447 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1761 u100 100),Z6678,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2956 113),Z7654,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4522 u39 39),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1218 88),(R Z5845 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2162 u10 10),Z6850,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u127 Z3162 127),Z7845,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4840 u8 8) u38 38),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1376,(R Z6212 u82 82),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7248 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3320⟩,⟨⟨Z671,(R Z5173 u106 106),Z671,Z671⟩,⟨(R u86 Z1531 86),Z6494,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7424,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3739⟩,⟨⟨(R Z887 u22 22),(R (R Z5559 u39 39) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6720,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨Z3002,(R Z7683 u118 118),Z3002,Z3002⟩,(R Z4156 u38 38)⟩⟩,⟨⟨⟨Z194,(R Z4632 u39 39),Z194,Z194⟩,⟨Z1262,Z5982,Z1262,Z1262⟩,⟨(R u36 Z2244 36),Z6882,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3209⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R (R Z4881 u8 8) u39 39),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1407,Z6260,Z1407,Z1407⟩,⟨(R u113 Z2529 113),(R (R Z7290 u82 82) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3460⟩,⟨⟨Z712,(R (R Z5238 u38 38) u84 84),Z712,Z712⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6552,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2750 u118 118),(R Z7576 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3816⟩,⟨⟨(R Z966 u84 84),(R Z5601 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6767,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u127 Z3049 127),Z7724,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4210 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4400,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1051 86),(R Z5733 u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6815,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3100,Z7758,Z3100,Z3100⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4751 u8 8) u84 84),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1303,(R Z6036 u82 82),Z1303,Z1303⟩,⟨Z2338,(R Z7180 u82 82),Z2338,Z2338⟩,(R u127 Z3252 127)⟩,⟨⟨(R u76 Z600 76),(R Z5072 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1471,(R Z6344 u118 118),Z1471,Z1471⟩,⟨(R u49 Z2550 49),Z7332,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3572⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5289 u39 39) u56 56) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6624 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2912,Z7638,Z2912,Z2912⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4478 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1154 u24 24),(R Z5816 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2134 u106 106),Z6834,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3121,Z7791,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4782 u8 8) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1344,(R Z6176 u82 82),Z1344,Z1344⟩,⟨(R u48 Z2364 48),(R Z7228 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u15 Z630 15),Z5136,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1504,Z6454,Z1504,Z1504⟩,⟨(R u113 Z2633 113),Z7359,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3635⟩,⟨⟨(R u79 Z792 79),(R Z5512 u38 38),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1808,Z6686,Z1808,Z1808⟩,⟨Z2977,Z7659,Z2977,Z2977⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4534,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1228 88),(R Z5867 u56 56),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2217,(R Z6854 u118 118),Z2217,Z2217⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z4856 u8 8) u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1389,(R Z6220 u82 82),Z1389,Z1389⟩,⟨(R u49 Z2510 49),(R Z7254 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3325⟩,⟨⟨(R Z694 u10 10),Z5192,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1536,Z6512,Z1536,Z1536⟩,⟨Z2700,(R Z7432 u118 118),Z2700,Z2700⟩,Z3759⟩,⟨⟨Z922,(R Z5567 u106 106),Z922,Z922⟩,⟨(R u36 Z1828 36),(R Z6749 u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z3012 u106 106),Z7688,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4648 u39 39),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1273,Z5990,Z1273,Z1273⟩,⟨(R u48 (R u36 Z2253 36) 48),Z6920,(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,Z3216⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R (R (R Z4886 u8 8) u56 56) u106 106),(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨Z1416,Z6274,Z1416,Z1416⟩,⟨(R u113 Z2533 113),Z7295,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3491⟩,⟨⟨(R u74 Z716 74),(R Z5247 u84 84),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6562 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7584,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3845⟩,⟨⟨Z973,(R Z5636 u106 106),Z973,Z973⟩,⟨Z1901,Z6774,Z1901,Z1901⟩,⟨(R u127 Z3057 127),Z7729,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4228 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4420,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1058 86),Z5752,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2016,Z6820,Z2016,Z2016⟩,⟨Z3108,Z7762,Z3108,Z3108⟩⟩,⟨⟨(R u86 Z281 86),(R Z4757 u8 8),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u74 Z1317 74),Z6056,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2344,(R (R Z7186 u82 82) u118 118),Z2344,Z2344⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z5104,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨Z1483,Z6408,Z1483,Z1483⟩,⟨(R u113 Z2575 113),Z7339,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨(R u79 Z753 79),(R (R Z5297 u84 84) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6660,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2932 49),Z7642,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4494,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u88 Z1161 88),(R (R Z5821 u39 39) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2139,Z6838,Z2139,Z2139⟩,⟨(R u63 Z3127 63),Z7814,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4818 u8 8) u39 39),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1355,(R Z6188 u82 82),Z1355,Z1355⟩,⟨Z2384,(R Z7235 u82 82),Z2384,Z2384⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z647 79),Z5146,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,Z6470,Z1512,Z1512⟩,⟨Z2645,(R Z7375 u118 118),Z2645,Z2645⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5523 u38 38),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),Z6700,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2987,Z7674,Z2987,Z2987⟩,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4592 u38 38) u39 39),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1241,(R Z5962 u82 82),Z1241,Z1241⟩,⟨Z2229,Z6873,Z2229,Z2229⟩,Z3188⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R (R Z4869 u8 8) u38 38) u106 106),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1394,(R Z6230 u82 82),Z1394,Z1394⟩,⟨(R u49 Z2518 49),(R Z7262 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3372⟩,⟨⟨(R u74 Z702 74),(R (R Z5226 u38 38) u84 84),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u86 Z1540 86),(R Z6528 u118 118),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2707 49),Z7448,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3764⟩,⟨⟨Z935,(R Z5584 u56 56),Z935,Z935⟩,⟨(R u36 Z1832 36),(R Z6754 u82 82),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z3016 u106 106),Z7696,(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4178 u56 56)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4668 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1285,Z6000,Z1285,Z1285⟩,⟨(R u76 Z2278 76),Z6959,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4901 u8 8) u56 56),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1427,(R Z6286 u118 118),Z1427,Z1427⟩,⟨(R u113 Z2537 113),Z7303,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3498⟩,⟨⟨(R u15 Z727 15),(R Z5257 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1606,Z6572,Z1606,Z1606⟩,⟨(R u127 Z2837 127),Z7588,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3860⟩,⟨⟨Z980,Z5661,Z980,Z980⟩,⟨Z1918,Z6778,Z1918,Z1918⟩,⟨Z3068,Z7736,Z3068,Z3068⟩,(R Z4246 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4371,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R Z5706 u56 56),Z1023,Z1023⟩,⟨Z1955,Z6788,Z1955,Z1955⟩,⟨Z3091,Z7742,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z238 65),(R Z4700 u56 56),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1290,Z6018,Z1290,Z1290⟩,⟨(R Z2319 u47 47),Z6989,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z555 79),(R Z5061 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1442 u84 84),Z6304,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2543 49),Z7321,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3536⟩,⟨⟨(R u79 Z742 79),(R Z5266 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),Z6592,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2849 127),Z7602,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4442 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5800 u38 38) u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2029,Z6826,Z2029,Z2029⟩,⟨Z3113,(R Z7768 u118 118),Z3113,Z3113⟩⟩,⟨⟨Z288,(R Z4767 u8 8),Z288,Z288⟩,⟨(R u74 Z1326 74),Z6082,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u48 Z2351 48),(R Z7215 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u76 Z609 76),(R Z5118 u38 38),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1495,Z6430,Z1495,Z1495⟩,⟨(R u49 Z2609 49),Z7345,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3614⟩,⟨⟨(R u15 Z761 15),Z5418,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1757,Z6672,Z1757,Z1757⟩,⟨(R u113 Z2952 113),Z7649,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z88,Z4511,Z88,Z88⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5838 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2148,Z6845,Z2148,Z2148⟩,⟨(R u127 Z3152 127),Z7839,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4835 u8 8) u56 56),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1369,(R Z6200 u82 82),Z1369,Z1369⟩,⟨(R Z2399 u106 106),(R Z7244 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z659 79),(R Z5164 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1525 u22 22),(R Z6488 u118 118),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2684,(R Z7395 u118 118),Z2684,Z2684⟩,Z3722⟩,⟨⟨Z878,(R (R Z5552 u38 38) u106 106),Z878,Z878⟩,⟨(R u36 Z1821 36),(R Z6714 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2992,(R Z7680 u118 118),Z2992,Z2992⟩,Z4142⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4610 u38 38) u56 56),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1257,Z5972,Z1257,Z1257⟩,⟨Z2240,Z6878,Z2240,Z2240⟩,Z3197⟩,⟨⟨(R u65 Z450 65),(R (R Z4877 u8 8) u39 39),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,Z6248,Z1401,Z1401⟩,⟨(R u113 Z2526 113),(R Z7286 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3452⟩,⟨⟨(R u74 Z708 74),(R Z5234 u84 84),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u86 Z1546 86),Z6540,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2743 113),Z7568,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3811⟩,⟨⟨Z962,Z5596,Z962,Z962⟩,⟨(R u40 (R u36 Z1837 36) 40),(R (R Z6762 u82 82) u118 118),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u63 Z3031 63),Z7711,(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4199 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4392 u39 39),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1045 u22 22),(R Z5724 u38 38),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6808,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3096,Z7754,Z3096,Z3096⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z4724 u56 56),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1297,Z6026,Z1297,Z1297⟩,⟨Z2329,(R Z7176 u82 82),Z2329,Z2329⟩,(R u127 Z3249 127)⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z5068 u84 84),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1465,Z6320,Z1465,Z1465⟩,⟨(R u49 Z2547 49),Z7329,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3561⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5282 u38 38) u56 56) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u88 Z1650 88),Z6610,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u88 Z2892 88),Z7631,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4462,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R Z5810 u38 38),Z1129,Z1129⟩,⟨(R Z2130 u106 106),Z6830,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3118,Z7787,Z3118,Z3118⟩⟩,⟨⟨(R u86 Z293 86),(R (R (R Z4775 u8 8) u38 38) u84 84),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1336 u82 82),(R Z6170 u82 82),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2358,(R Z7224 u82 82),Z2358,Z2358⟩,(R u63 Z3265 63)⟩,⟨⟨Z618,Z5127,Z618,Z618⟩,⟨Z1500,Z6448,Z1500,Z1500⟩,⟨(R u113 Z2623 113),Z7352,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3619⟩,⟨⟨(R u79 Z787 79),Z5453,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6680,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2958 113),Z7655,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4524 u39 39),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5846 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2191,Z6851,Z2191,Z2191⟩,⟨(R u127 Z3163 127),Z7847,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,(R Z4848 u8 8),Z406,Z406⟩,⟨Z1381,(R Z6214 u82 82),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7251 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3321⟩,⟨⟨Z685,(R Z5177 u106 106),Z685,Z685⟩,⟨Z1533,Z6496,Z1533,Z1533⟩,⟨(R (R Z2697 u84 84) u100 100),Z7426,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3741⟩,⟨⟨Z888,(R Z5560 u39 39),Z888,Z888⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6721,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z3004,Z7684,Z3004,Z3004⟩,(R Z4158 u39 39)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4640 u39 39) u56 56),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1264,Z5984,Z1264,Z1264⟩,⟨(R u48 (R u36 Z2247 36) 48),(R Z6901 u82 82),(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,Z3210⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R (R Z4882 u8 8) u39 39),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1409,Z6262,Z1409,Z1409⟩,⟨(R u113 Z2530 113),(R Z7291 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3465⟩,⟨⟨Z713,(R (R Z5240 u84 84) u106 106),Z713,Z713⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6556,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2775 u22 22) u56 56),Z7577,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3817⟩,⟨⟨(R Z967 u84 84),Z5606,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1896 u38 38),Z6768,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3050 127),Z7726,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4218 u38 38) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4410 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1052 86),(R Z5736 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z1975 u118 118),Z6817,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3101,Z7759,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),(R Z4754 u8 8),(R (R (R Z273 u8 8) u22 22) u38 38),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨Z1306,Z6038,Z1306,Z1306⟩,⟨Z2339,(R Z7183 u82 82),Z2339,Z2339⟩,(R u127 Z3253 127)⟩,⟨⟨(R u76 Z601 76),(R Z5095 u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1478,Z6348,Z1478,Z1478⟩,⟨(R u49 Z2551 49),Z7333,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3575⟩,⟨⟨(R u79 Z750 79),(R (R Z5292 u84 84) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6628,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2920 49),Z7639,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4480 u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1156 88),(R (R Z5817 u39 39) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,Z6835,Z2135,Z2135⟩,⟨Z3122,(R Z7794 u118 118),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4783 u8 8) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1345,(R Z6182 u82 82),Z1345,Z1345⟩,⟨Z2367,(R Z7232 u82 82),Z2367,Z2367⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z634 15),Z5137,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,Z6456,Z1506,Z1506⟩,⟨(R u113 Z2634 113),(R Z7360 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3639⟩,⟨⟨Z811,(R Z5514 u106 106),Z811,Z811⟩,⟨Z1809,Z6688,Z1809,Z1809⟩,⟨Z2978,Z7662,Z2978,Z2978⟩,(R (R Z4014 u8 8) u38 38)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4542 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5938,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2219,Z6855,Z2219,Z2219⟩,Z3175⟩,⟨⟨(R u1 Z426 1),(R Z4857 u8 8),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,(R Z6222 u82 82),Z1390,Z1390⟩,⟨(R u49 Z2511 49),(R (R Z7255 u82 82) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3326⟩,⟨⟨Z695,(R Z5222 u84 84),Z695,Z695⟩,⟨(R u86 Z1537 86),Z6514,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u49 Z2701 49),Z7440,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3760⟩,⟨⟨Z923,(R Z5571 u106 106),Z923,Z923⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z6751 u82 82),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨Z3013,Z7692,Z3013,Z3013⟩,Z4166⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4652 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1274,Z5992,Z1274,Z1274⟩,⟨(R u48 Z2254 48),Z6929,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3219⟩,⟨⟨Z512,(R (R Z4895 u8 8) u56 56),Z512,Z512⟩,⟨(R u76 Z1423 76),Z6278,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2534 113),Z7296,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3493⟩,⟨⟨Z717,(R (R Z5249 u38 38) u84 84),Z717,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6564 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7585,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3847⟩,⟨⟨Z974,(R Z5637 u106 106),Z974,Z974⟩,⟨Z1905,Z6775,Z1905,Z1905⟩,⟨(R u127 Z3061 127),(R Z7730 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4234 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4422,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1059 86),(R (R (R Z5789 u38 38) u39 39) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2024 u104 104),Z6821,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3109,Z7763,Z3109,Z3109⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z4759 u8 8) u38 38),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1318,Z6060,Z1318,Z1318⟩,⟨Z2345,(R Z7187 u82 82),Z2345,Z2345⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R Z5106 u38 38),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1490,Z6410,Z1490,Z1490⟩,⟨(R (R Z2593 u82 82) u118 118),Z7340,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3591⟩,⟨⟨(R u79 Z754 79),(R Z5301 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6662,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2940 113),Z7643,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4496,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1162 88),(R (R Z5822 u39 39) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2141,Z6839,Z2141,Z2141⟩,⟨(R u63 Z3128 63),Z7833,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4823 u8 8) u56 56),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1356,(R Z6190 u82 82),Z1356,Z1356⟩,⟨Z2394,(R (R Z7236 u82 82) u118 118),Z2394,Z2394⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z648 79),Z5147,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1513,Z6472,Z1513,Z1513⟩,⟨Z2647,Z7389,Z2647,Z2647⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5531,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),(R Z6702 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2988,(R Z7676 u118 118),Z2988,Z2988⟩,(R (R Z4040 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4594 u38 38) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1242,(R Z5964 u82 82),Z1242,Z1242⟩,⟨Z2230,Z6874,Z2230,Z2230⟩,Z3190⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4871 u8 8) u38 38),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1395,(R Z6232 u82 82),Z1395,Z1395⟩,⟨(R u49 Z2521 49),(R Z7264 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3375⟩,⟨⟨(R u74 Z703 74),(R (R Z5227 u39 39) u84 84),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u86 Z1541 86),Z6532,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2718 49),Z7450,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3765⟩,⟨⟨Z936,Z5587,Z936,Z936⟩,⟨(R u36 Z1833 36),(R Z6755 u82 82),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z3017 u106 106),Z7700,(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4180 u56 56)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4672 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1286,Z6006,Z1286,Z1286⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6972,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,Z3226⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4902 u8 8) u56 56),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1430 76),(R Z6288 u118 118),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2538 113),Z7304,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3506⟩,⟨⟨(R u15 Z728 15),(R (R Z5259 u38 38) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1619,Z6580,Z1619,Z1619⟩,⟨(R u127 Z2840 127),Z7592,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3861⟩,⟨⟨Z984,Z5662,Z984,Z984⟩,⟨Z1919,Z6781,Z1919,Z1919⟩,⟨Z3071,Z7737,Z3071,Z3071⟩,(R Z4250 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26917 ok26917)
